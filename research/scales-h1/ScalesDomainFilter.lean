import Mathlib.Data.Nat.Bitwise

namespace ScalesSearch.Domains

abbrev Vertex := Fin 8
abbrev Masks := Vertex → Nat
abbrev Graph := Vertex → Nat → Vertex → Nat
abbrev Tuple := Vertex → Nat
def Live (d : Masks) (x : Tuple) := ∀ v, (d v).testBit (x v) = true
def Clique (g : Graph) (x : Tuple) := ∀ u v, u ≠ v → (g u (x u) v).testBit (x v) = true

def restrict (g : Graph) (d : Masks) (u : Vertex) (i : Nat) : Masks := fun v =>
  if v=u then d v &&& 2^i else d v &&& g u i v

theorem restrict_live {g d x} (hc : Clique g x) (hd : Live d x) (u : Vertex) :
    Live (restrict g d u (x u)) x := by
  intro v
  by_cases hv : v=u
  · subst v
    simp [restrict,hd u,Nat.testBit_and]
  · simp [restrict,hv,Nat.testBit_and,hd v,hc u v (Ne.symm hv)]

/-- Collect the neighbors of the possible values at a vertex. When the
operation budget ends early, the old destination domain keeps every candidate. -/
def neighbors (fallback : Nat) (f : Nat → Nat) (budget : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun mask => bif Nat.beq mask 0 then 0 else fallback)
    (fun _ go mask => bif Nat.beq mask 0 then 0 else
      let j := Nat.log2 mask
      Nat.lor (f j) (go (Nat.xor mask (Nat.shiftLeft 1 j)))) budget

theorem neighbors_keep (fallback : Nat) (f : Nat → Nat) (budget mask i j : Nat)
    (old : fallback.testBit j = true) (inMask : mask.testBit i = true)
    (edge : (f i).testBit j = true) : (neighbors fallback f budget mask).testBit j = true := by
  induction budget generalizing mask with
  | zero =>
    have h : Nat.beq mask 0 = false := Bool.eq_false_iff.mpr (fun e => by
      rw [Nat.eq_of_beq_eq_true e] at inMask; simp at inMask)
    simpa [neighbors,h] using old
  | succ budget ih =>
    have h : Nat.beq mask 0 = false := Bool.eq_false_iff.mpr (fun e => by
      rw [Nat.eq_of_beq_eq_true e] at inMask; simp at inMask)
    change ((bif Nat.beq mask 0 then 0 else
      f mask.log2 ||| neighbors fallback f budget (mask ^^^ (1 <<< mask.log2))).testBit j) = true
    simp only [h,cond_false,Nat.testBit_or,Bool.or_eq_true]
    by_cases eq : mask.log2=i
    · exact Or.inl (eq.symm ▸ edge)
    · apply Or.inr
      apply ih
      simp [Nat.testBit_xor,Nat.testBit_shiftLeft,inMask,eq,
        show (1 : Nat) <<< mask.log2 = 2 ^ mask.log2 by simp [Nat.shiftLeft_eq],Nat.testBit_two_pow]

def revise (g : Graph) (d : Masks) (u v : Vertex) (budget : Nat) : Masks :=
  fun w => if w = v then
      d v &&& neighbors (d v) (fun i => g u i v) budget (d u)
    else d w

theorem revise_live {g d x} (hc : Clique g x) (hd : Live d x) {u v : Vertex} (ne : u ≠ v)
    (budget : Nat) : Live (revise g d u v budget) x := by
  intro w
  by_cases eq : w=v
  · subst w
    simp [revise,Nat.testBit_and,hd v,neighbors_keep (d v) (fun i => g u i v)
      budget (d u) (x u) (x v) (hd v) (hd u) (hc u v ne)]
  · simpa [revise,eq] using hd w

#print axioms revise_live
end ScalesSearch.Domains
