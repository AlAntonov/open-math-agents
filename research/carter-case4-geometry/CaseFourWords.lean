import CaseFourSyntax

namespace CaseFour.CNF

private theorem low_bits {A} (N : NormalForm A) (r : Row) (j : Col) (h : j.val < 28) :
    N.bit r (old j) = A (N.labels.frame.row r) (N.labels.frame.col j) := by
  change A _ (N.labels.col (shuffle N.perm (old j))) = _
  rw [shuffle_low _ _ h,N.labels.inside]

private theorem word_low : lexCells.toList.all (fun rc => decide ((Fin.ofNat 60 rc.2).val < 28)) = true := by decide

private theorem map_low : ∀ g : Sym, ∀ j : Fin 28,
    (colMap g ⟨j.val,by omega⟩).val < 28 := by decide

theorem actual_words {A} (N : NormalForm A) (g : Sym) :
    ((compared g).map fun p => N.bit p.1.1 p.1.2) = N.labels.frame.word ∧
    ((compared g).map fun p => N.bit p.2.1 p.2.2) =
      (N.labels.frame.renamed g (all_preserve g)).word := by
  constructor <;> simp only [compared,Frame.word,List.map_map] <;> apply List.map_congr_left
  all_goals
    rintro ⟨i,j⟩ h
    have hj : (Fin.ofNat 60 j).val < 28 := of_decide_eq_true (List.all_eq_true.mp word_low _ h)
  · exact low_bits N _ _ hj
  · exact low_bits N _ _ (map_low g ⟨_,hj⟩)

end CaseFour.CNF
