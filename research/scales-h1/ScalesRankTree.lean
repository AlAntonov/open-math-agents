import ScalesReadBranches

/-! A trace byte selects an empty domain, an empty bipartite graph, or an exhaustive branch. -/
namespace ScalesSearch.Domains

def disjointRows (g : Graph) (d : Masks) (u v : Vertex) :=
  allBits (fun i => Nat.beq (Nat.land (g u i v) (d v)) 0) 64 (d u)

theorem cannot_disjoin {g d x} (cl : Clique g x) (alive : Live d x) {u v : Vertex}
    (ne : u≠v) (yes : disjointRows g d u v = true) : False := by
  have z := Nat.eq_of_beq_eq_true (allBits_sound yes (alive u))
  have bit : ((g u (x u) v) &&& d v).testBit (x v) = true := by
    simp [Nat.testBit_and,cl u v ne,alive v]
  change (g u (x u) v) &&& d v = 0 at z
  simp [z] at bit

def byte (t : Nat) := Nat.land t 127
def nextByte (t : Nat) := Nat.shiftRight t 7

def readTree (g : Graph) (depth : Nat) : Masks → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Masks → Nat → Option Nat) (fun _ _ => none)
    (fun _ go d t =>
      let n := byte t
      let tail := nextByte t
      bif Nat.blt n 8 then
        (bif Nat.beq (d (Fin.ofNat 8 n)) 0 then some tail else none)
      else bif Nat.blt n 72 then
        let u := Fin.ofNat 8 ((n-8)/8)
        let v := Fin.ofNat 8 (n-8)
        (bif !(Nat.beq u.val v.val) && disjointRows g d u v then some tail else none)
      else
        let u := Fin.ofNat 8 (n-72)
        readBranches (fun i tape => go (restrict g d u i) tape) 512 (d u) tail) depth

theorem tree_refutes {g x} (cl : Clique g x) (depth : Nat) {d tape rest}
    (alive : Live d x) (proof : readTree g depth d tape = some rest) : False := by
  induction depth generalizing d tape rest with
  | zero => simp [readTree] at proof
  | succ n ih =>
    by_cases leaf : Nat.blt (byte tape) 8 = true
    · let v := Fin.ofNat 8 (byte tape)
      have hit := alive v
      have nz : Nat.beq (d v) 0 = false := Bool.eq_false_iff.mpr (fun e => by rw [Nat.eq_of_beq_eq_true e] at hit; simp at hit)
      have impossible : (none : Option Nat) = some rest := by
        simpa only [readTree,leaf,cond_true,show Nat.beq (d (Fin.ofNat 8 (byte tape))) 0 = false from nz,cond_false] using proof
      cases impossible
    · have notLeaf := Bool.eq_false_iff.mpr leaf
      by_cases pair : Nat.blt (byte tape) 72 = true
      · let u := Fin.ofNat 8 ((byte tape-8)/8)
        let v := Fin.ofNat 8 (byte tape-8)
        by_cases good : (!(Nat.beq u.val v.val) && disjointRows g d u v) = true
        · simp only [Bool.and_eq_true,Bool.not_eq_true'] at good
          exact cannot_disjoin cl alive (fun e => by have bad := good.1; rw [e,Nat.beq_refl] at bad; contradiction) good.2
        · change (bif _ then _ else bif _ then (bif !(Nat.beq u.val v.val) && disjointRows g d u v then _ else _) else _) = _ at proof
          simp [notLeaf,pair,Bool.eq_false_iff.mpr good] at proof
      · let u := Fin.ofNat 8 (byte tape-72)
        have h : readBranches (fun i t => readTree g n (restrict g d u i) t) 512 (d u) (nextByte tape) = some rest := by
          simpa only [readTree,notLeaf,Bool.eq_false_iff.mpr pair,cond_false] using proof
        obtain ⟨before,after,child⟩ := readBranches_proves h (alive u)
        exact ih (restrict_live cl alive u) child

#print axioms tree_refutes
end ScalesSearch.Domains
