import ScalesMoveCover
import ScalesOrbitViews

/-! Recover the secant and heavy parts of the eighty incidence bits separately. -/
namespace ScalesSearch.Move
open Fast Orbit

theorem mask_width {i : Nat} (bi : i<2806) : maskAt i >>> 72 = 0 := by
  have h : allNat 2806 (fun j => Nat.beq (maskAt j >>> 72) 0) = true := by
    set_option maxRecDepth 150000 in decide +kernel
  exact Nat.eq_of_beq_eq_true (allNat_read h bi)

theorem mask_upper {i : Nat} (bi : i<2806) (k : Nat) : (maskAt i).testBit (72+k) = false := by
  have eq := congrArg (fun n : Nat => n.testBit k) (mask_width bi)
  simpa only [Nat.testBit_shiftRight,Nat.zero_testBit,Nat.add_comm k] using eq

theorem rows_lower (i k : Nat) (small : k<72) :
    (rowsOf i).testBit k = (shapeAt i).testBit k := by
  have away : Nat.testBit (1 <<< (72+kindAt i)) k = false := by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,show 72+kindAt i ≠ k by omega]
  unfold shapeAt rowsOf
  cases h : Nat.blt i 70 <;> simp [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.not_le.mpr small,away]

theorem rows_upper {i : Nat} (b : i<2806) (k : Nat) :
    (rowsOf i).testBit (72+k) = (heavyWords[kindAt i]!).testBit k := by
  simp [rowsOf,Nat.testBit_or,mask_upper b,Nat.testBit_shiftLeft]

def rowPos (g k : Nat) : Nat :=
  bif Nat.blt k 72 then position g k else
    bif Nat.blt k 80 then Nat.add 72 (heavy g (Nat.sub k 72)) else k

theorem rowPos_inv (g : Generator) (k : Nat) : rowPos g.val (rowPos g.val k) = k := by
  by_cases small : k<80
  · exact (by decide +kernel : ∀ (t : Generator) (j : Fin 80),
        rowPos t.val (rowPos t.val j.val) = j.val) g ⟨k,small⟩
  · have h : Nat.blt k 80 = false := Bool.eq_false_iff.mpr (fun e => small (Nat.blt_eq.mp e))
    have a : Nat.blt k 72 = false := Bool.eq_false_iff.mpr (fun e => small (by have := Nat.blt_eq.mp e; omega))
    simp [rowPos,h,a]

private theorem kind_bound {i : Nat} (b : i<2806) : kindAt i<20 := by
  have h : allNat 2806 (fun j => Nat.blt (kindAt j) 20) = true := by
    set_option maxRecDepth 150000 in decide +kernel
  exact Nat.blt_eq.mp (allNat_read h b)

theorem row_image (g : Generator) {i : Nat} (bi : i<2806) (k : Nat) :
    (rowsOf (index g.val i)).testBit (rowPos g.val k) = (rowsOf i).testBit k := by
  have h := index_spec g bi
  by_cases low : k<72
  · have b := (by decide +kernel : ∀ (t : Generator) (s : Fin 72), position t.val s.val < 72) g ⟨k,low⟩
    rw [show rowPos g.val k = position g.val k by simp [rowPos,Nat.blt_eq.mpr low],rows_lower _ _ b,
        rows_lower _ _ low,← h.2.2.2]
    exact push_read (Function.LeftInverse.injective (slot_inv g)) _ _
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt low)
    have above : Nat.blt (72+j) 72 = false := Bool.eq_false_iff.mpr (fun e => low (Nat.blt_eq.mp e))
    by_cases small : j<8
    · have hp : rowPos g.val (72+j) = 72+heavy g.val j := by
        simp [rowPos,above,Nat.blt_eq.mpr (by omega : 72+j<80)]
      rw [hp,rows_upper h.1,rows_upper bi,h.2.2.1]
      exact (by decide +kernel : ∀ (t : Generator) (q : Fin 20) (v : Fin 8),
        (heavyWords[kind t.val q.val]!).testBit (heavy t.val v.val) =
        (heavyWords[q.val]!).testBit v.val) g ⟨_,kind_bound bi⟩ ⟨j,small⟩
    · have hp : rowPos g.val (72+j) = 72+j := by
        have high : Nat.blt (72+j) 80 = false := Bool.eq_false_iff.mpr (fun e => small (by have := Nat.blt_eq.mp e; omega))
        simp [rowPos,above,high]
      rw [hp,rows_upper h.1,rows_upper bi]
      have none (q : Nat) (b : q<20) : (heavyWords[q]!).testBit j = false := by
        have zero := (by decide +kernel : ∀ x : Fin 20, heavyWords[x.val]! >>> 8 = 0) ⟨q,b⟩
        have read := congrArg (fun n : Nat => n.testBit (j-8)) zero
        simpa only [Nat.testBit_shiftRight,Nat.zero_testBit,show 8+(j-8) = j by omega,
          show j-8+8 = j by omega] using read
      rw [none _ (kind_bound h.1),none _ (kind_bound bi)]

#print axioms row_image
end ScalesSearch.Move
