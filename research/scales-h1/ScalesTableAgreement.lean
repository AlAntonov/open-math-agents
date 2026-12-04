import ScalesFastTables
import ScalesPencilTable

namespace ScalesSearch

theorem Exact.enumerate_congr (a b : Exact.Table) (n target : Nat)
    (eq : ∀ i, i<n → a i = b i) :
    Exact.enumerate a n target = Exact.enumerate b n target := by
  induction n generalizing target with
  | zero => rfl
  | succ n ih =>
    have lower := fun i (hi : i<n) => eq i (Nat.lt.step hi)
    simp only [Exact.enumerate,eq n (Nat.lt_succ_self _),ih _ lower]

theorem fast_matchingRows : ∀ i : Site, Fast.rows i.val = matchingTable i.val := by decide +kernel

theorem fast_mask : ∀ k : Kind, Fast.masks[k.val]! = uncovered (exteriorPoint k 0) := by decide +kernel

theorem fast_pencils (k : Kind) : Fast.pencils k.val = matchings (uncovered (exteriorPoint k 0)) := by
  unfold Fast.pencils matchings
  rw [fast_mask]
  exact Exact.enumerate_congr _ _ 16 _ (fun i h => fast_matchingRows ⟨i,h⟩)

#print axioms fast_pencils
end ScalesSearch
