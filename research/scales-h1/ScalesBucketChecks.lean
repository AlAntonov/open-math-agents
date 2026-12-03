import ScalesBucketProof

/-! Check all source indices for the eight heavy-line bucket tables. -/

namespace ScalesSearch.Fast

def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun i prev => p i && prev) n

theorem of_allBelow {p n} (h : allBelow n p = true) {i} (lt : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (p n && allBelow n p) = true at h
    have both : p n = true ∧ allBelow n p = true := by simpa only [Bool.and_eq_true] using h
    by_cases e : i=n
    · simpa [e] using both.1
    · exact ih both.2 (by omega)

set_option maxHeartbeats 0
set_option maxRecDepth 150000

theorem check0 : allBelow 2806 (bucketCheck 0) = true := by decide +kernel
theorem check1 : allBelow 2806 (bucketCheck 1) = true := by decide +kernel
theorem check2 : allBelow 2806 (bucketCheck 2) = true := by decide +kernel
theorem check3 : allBelow 2806 (bucketCheck 3) = true := by decide +kernel
theorem check4 : allBelow 2806 (bucketCheck 4) = true := by decide +kernel
theorem check5 : allBelow 2806 (bucketCheck 5) = true := by decide +kernel
theorem check6 : allBelow 2806 (bucketCheck 6) = true := by decide +kernel
theorem check7 : allBelow 2806 (bucketCheck 7) = true := by decide +kernel

theorem all_buckets (v : Fin 8) (i : Fin 2806) : bucketCheck v.val i.val = true := by
  apply of_allBelow _ i.isLt
  fin_cases v
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7

theorem all_line_options (v : Fin 8) :
    lineOptions v ⊆ Exact.pivotSearch (numericBucket v.val) 84 (rootMask v.val) :=
  pivot_options all_buckets v

#print axioms all_line_options
end ScalesSearch.Fast
