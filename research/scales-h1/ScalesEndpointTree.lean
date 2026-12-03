import ScalesRankTree
import ScalesEndpointData

namespace ScalesSearch.Orbit
open Fast Move Domains

def endpoint (l v : Nat) := field 13 endpoints[l]! v
def sameEndpoint (d : Masks) (l : Nat) := Nat.blt l 16 &&
  allNat 8 (fun v => Nat.beq (d (Fin.ofNat 8 v)) (Nat.shiftLeft 1 (endpoint l v)))

theorem identifies {d x} (alive : Live d x) {l : Nat} (yes : sameEndpoint d l = true) :
    ∃ s : Fin 16, ∀ v, x v = endpoint s.val v.val := by
  simp only [sameEndpoint,Bool.and_eq_true] at yes
  refine ⟨⟨l,Nat.blt_eq.mp yes.1⟩,?_⟩
  intro v
  have h := Nat.eq_of_beq_eq_true (allNat_read yes.2 v.isLt)
  have a := alive v
  have same : Fin.ofNat 8 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  rw [same] at h
  rw [h] at a
  change ((1 : Nat) <<< endpoint l v.val).testBit (x v) = true at a
  simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm] using a

def endTree (g : Graph) (depth : Nat) : Masks → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Masks → Nat → Option Nat) (fun _ _ => none)
    (fun _ go d tape =>
      let n := byte tape
      let tail := nextByte tape
      bif Nat.blt n 8 then
        (bif Nat.beq (d (Fin.ofNat 8 n)) 0 then some tail else none)
      else bif Nat.blt n 80 then
        let u := Fin.ofNat 8 (n-72)
        readBranches (fun i t => go (restrict g d u i) t) 16 (d u) tail
      else (bif sameEndpoint d (n-80) then some tail else none)) depth

theorem endTree_covers {g x} (cl : Clique g x) (depth : Nat) {d tape rest}
    (live : Live d x) (checked : endTree g depth d tape = some rest) :
    ∃ k : Fin 16, ∀ v, x v = endpoint k.val v.val := by
  induction depth generalizing d tape rest with
  | zero => simp [endTree] at checked
  | succ n ih =>
    by_cases empty : Nat.blt (byte tape) 8 = true
    · let v := Fin.ofNat 8 (byte tape)
      have bit := live v
      have nz : Nat.beq (d v) 0 = false := Bool.eq_false_iff.mpr (fun e => by rw [Nat.eq_of_beq_eq_true e] at bit; simp at bit)
      have impossible : (none : Option Nat)=some rest := by
        simpa only [endTree,empty,cond_true,show Nat.beq (d (Fin.ofNat 8 (byte tape))) 0 = false from nz,cond_false] using checked
      cases impossible
    · have low := Bool.eq_false_iff.mpr empty
      by_cases branch : Nat.blt (byte tape) 80 = true
      · let v := Fin.ofNat 8 (byte tape-72)
        have success : readBranches (fun i t => endTree g n (restrict g d v i) t) 16 (d v) (nextByte tape) = some rest := by
          simpa only [endTree,low,cond_false,branch,cond_true] using checked
        obtain ⟨before,after,child⟩ := readBranches_proves success (live v)
        exact ih (restrict_live cl live v) child
      · by_cases same : sameEndpoint d (byte tape-80) = true
        · exact identifies live same
        · simp only [endTree,low,Bool.eq_false_iff.mpr branch,Bool.eq_false_iff.mpr same,cond_false,reduceCtorEq] at checked

def finalDomain (v : Vertex) := bif Nat.beq (sourceOf v.val) 0 then
    Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 (domainSize v.val))) 1
  else glue (domainSize v.val) (fun _ => finalRanks)

#print axioms endTree_covers
end ScalesSearch.Orbit
