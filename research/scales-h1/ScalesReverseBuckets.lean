import ScalesDisjointProof
import ScalesReverseTests
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

/-! Verify that every set bit in an acceleration table names a pencil through its position. -/

namespace ScalesSearch.Fast


theorem reverse_spec (v : Fin 8) (k j : Nat) (hit : (rawBucket v.val k).testBit j = true) :
    j < 422 ∧ (shapeAt (expandId v.val j)).testBit k = true := by
  have small : k < 84 := by
    by_contra bad
    have cmp : Nat.blt k 84 = false := Bool.eq_false_iff.mpr (fun h => bad (Nat.blt_eq.mp h))
    simp [rawBucket,cmp] at hit
  have all (u : Fin 8) (t : Fin 84) : verifyReverse u.val t.val = true := by
    fin_cases u
    · exact reverse0 t
    · exact reverse1 t
    · exact reverse2 t
    · exact reverse3 t
    · exact reverse4 t
    · exact reverse5 t
    · exact reverse6 t
    · exact reverse7 t
  have pair := all v ⟨k,small⟩
  simp only [verifyReverse,Bool.and_eq_true] at pair
  refine ⟨?_,Domains.allBits_sound pair.2 hit⟩
  have bound : rawBucket v.val k < 2^422 := by
    simpa [Nat.shiftLeft_eq] using Nat.blt_eq.mp pair.1
  by_contra bad
  have lo := Nat.ge_two_pow_of_testBit hit
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 422 ≤ j by omega)
  omega

theorem bucket_sound (v : Fin 8) : BucketSound v.val := fun k j hit => (reverse_spec v k j hit).2

theorem full_admits (v : Fin 8) (left : Nat) :
    Admits v.val left (Nat.sub (Nat.shiftLeft 1 422) 1) := by
  intro k j raw _
  have bound := (reverse_spec v k j raw).1
  change ((1 <<< 422)-1).testBit j = true
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,bound]

theorem residual_admits (v : Fin 8) (left : Nat) (within : left &&& rootMask v.val = left) :
    Admits v.val left (initialAvailable v.val left) := by
  let root := rootMask v.val
  have sub : (root ^^^ left) &&& root = root ^^^ left := by
    apply Nat.eq_of_testBit_eq
    intro k
    have w := congrArg (fun a : Nat => a.testBit k) within
    change (left &&& root).testBit k = left.testBit k at w
    simp only [Nat.testBit_and,Nat.testBit_xor] at w ⊢
    cases hl : left.testBit k <;> cases hr : root.testBit k <;> simp_all
  have h := admits_remove (bucket_sound v) (full_admits v root) sub
  have recover : root ^^^ (root ^^^ left) = left := by simp
  rw [recover] at h
  exact h

#print axioms residual_admits
end ScalesSearch.Fast
