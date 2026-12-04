import ScalesIncidenceBits
import ScalesReverseBuckets

namespace ScalesSearch.Orbit
open Fast Move

theorem row_correct (r : Fin 2) : ValidRows r.val := by
  intro k j yes
  by_cases low : k<72
  · have raw : (rawBucket r.val k).testBit j = true := by
      simpa only [lineRow,Nat.blt_eq.mpr low,cond_true] using yes
    rw [rows_lower _ _ low]
    exact (reverse_spec (⟨r.val,by omega⟩ : Fin 8) k j raw).2
  · have no : Nat.blt k 72 = false := Bool.eq_false_iff.mpr (fun h => low (Nat.blt_eq.mp h))
    by_cases upper : k<80
    · let u : Fin 8 := ⟨k-72,by omega⟩
      have raw : (heavyRow r.val u.val).testBit j = true := by
        change (heavyRow r.val (Nat.sub k 72)).testBit j = true
        simpa only [lineRow,no,cond_false,Nat.blt_eq.mpr upper,cond_true] using yes
      have checked : ∀ (s : Fin 2) (v : Fin 8), Domains.allBits
          (fun a => Nat.blt (expandId s.val a) 2806 &&
            (heavyWords[kindAt (expandId s.val a)]!).testBit v.val) 422 (heavyRow s.val v.val) = true := by
        set_option maxRecDepth 150000 in decide +kernel
      have info := Domains.allBits_sound (checked r u) raw
      simp only [Bool.and_eq_true] at info
      rw [show k=72+u.val by dsimp [u]; omega,rows_upper (Nat.blt_eq.mp info.1)]
      exact info.2
    · have no80 : Nat.blt k 80 = false := Bool.eq_false_iff.mpr (fun h => upper (Nat.blt_eq.mp h))
      simp [lineRow,no,no80] at yes
#print axioms row_correct
end ScalesSearch.Orbit
