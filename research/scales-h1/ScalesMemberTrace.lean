import ScalesOrbitViews
import ScalesMoveRead
import Mathlib.Tactic.FinCases

/-! Each stored vertical incidence points back to a particular entry of a seven-pencil choice. -/
namespace ScalesSearch.Orbit
open Fast Move

def pick (c : Choice) (k : Nat) : Nat := bif Nat.blt k 3 then field 7 c.doubles k
  else Nat.add c.base (field 9 c.privateIds (Nat.sub k 3))

theorem pick_mem (c : Choice) (k : Fin 7) : pick c k.val ∈ c.ids := by
  have sz : k.val < c.ids.length := k.isLt
  have eq : pick c k.val = c.ids[k.val]'sz := by fin_cases k <;> rfl
  rw [eq]
  exact List.getElem_mem sz

def witnessed (r pencil n data : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ next w =>
    let i := Nat.land w 2047
    let j := Nat.land (Nat.shiftRight w 11) 7
    let tail := next (Nat.shiftRight w 14)
    bif Nat.blt j 7 && Nat.beq (pick (rep r i) j) pencil then Nat.lor (Nat.shiftLeft 1 i) tail else tail) n data

theorem witnessed_mem {r p i n data : Nat} (hit : (witnessed r p n data).testBit i = true) :
    p ∈ (rep r i).ids := by
  induction n generalizing data with
  | zero => simp [witnessed] at hit
  | succ n ih =>
    let a := Nat.land data 2047
    let j := Nat.land (Nat.shiftRight data 11) 7
    let tail := witnessed r p n (Nat.shiftRight data 14)
    change (bif Nat.blt j 7 && Nat.beq (pick (rep r a) j) p then ((1 <<< a) ||| tail) else tail).testBit i = true at hit
    by_cases check : (Nat.blt j 7 && Nat.beq (pick (rep r a) j) p) = true
    · simp only [check,cond_true,Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with newly|prev
      · have same : a=i := by simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow] using newly
        have ij : Nat.blt j 7 = true ∧ Nat.beq (pick (rep r a) j) p = true := by simpa only [Bool.and_eq_true] using check
        rw [← same,← Nat.eq_of_beq_eq_true ij.2]
        exact pick_mem _ ⟨j,Nat.blt_eq.mp ij.1⟩
      · exact ih prev
    · exact ih (by simpa only [Bool.eq_false_iff.mpr check,cond_false] using hit)
end ScalesSearch.Orbit
