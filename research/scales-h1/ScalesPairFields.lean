import ScalesMaskFields
import ScalesPairBlocks

namespace ScalesSearch.Orbit
open Fast

def upperPair (r u v : Nat) := bif Nat.blt u v then shared r u v else 0
def pairFields (r u : Nat) := maskFields (upperPair r u) (count r) 80 0

structure PairRow where
  owner : Nat
  source : Nat
  bits : Nat
  valid : bits = pairFields owner source

def cell (rows : Nat → Nat → PairRow) (r u v : Nat) : Nat :=
  bif Nat.blt u 80 && Nat.blt v 80 then field (count r) (rows r u).bits v else 0

theorem cell_hit {r : Fin 2} (rows : Nat → Nat → PairRow)
    (addresses : ∀ u : Fin 80, (rows r.val u.val).owner = r.val ∧ (rows r.val u.val).source = u.val)
    {i u v : Nat} (bi : i<count r.val) (hit : (cell rows r.val u v).testBit i = true) :
    (shared r.val u v).testBit i = true := by
  by_cases bounds : (Nat.blt u 80 && Nat.blt v 80) = true
  · have both : Nat.blt u 80 = true ∧ Nat.blt v 80 = true := by simpa only [Bool.and_eq_true] using bounds
    have hv := Nat.blt_eq.mp both.2
    have info := addresses ⟨u,Nat.blt_eq.mp both.1⟩
    have data := (rows r.val u).valid
    rw [info.1,info.2] at data
    simp only [cell,bounds,cond_true,data,pairFields,field_bit hv bi,Nat.zero_add] at hit
    by_cases order : Nat.blt u v = true
    · simpa only [upperPair,order,cond_true] using hit
    · simp [upperPair,Bool.eq_false_iff.mpr order] at hit
  · simp [cell,Bool.eq_false_iff.mpr bounds] at hit
end ScalesSearch.Orbit
