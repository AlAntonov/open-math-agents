import ScalesIncidenceBits

/-! The generators permute all eighty incidence rows of a pencil. -/
namespace ScalesSearch.Move
open Fast Orbit

theorem rows_push (g : Generator) {i : Nat} (bound : i<2806) :
    push (rowPos g.val) (rowsOf i) = rowsOf (index g.val i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  let j := rowPos g.val k
  have inv : rowPos g.val j = k := rowPos_inv g k
  have h := (push_read (Function.LeftInverse.injective (rowPos_inv g)) (rowsOf i) j).trans
    (row_image g bound j).symm
  rwa [inv] at h

theorem mayShare_push {f : Nat → Nat} (inv : Function.Involutive f) {a b : Nat} (ok : MayShare a b) :
    MayShare (push f a) (push f b) := by
  rcases ok with eq|uniq
  · exact Or.inl (congrArg (push f) eq)
  · right
    intro u v au bu av bv
    have read (w k : Nat) : (push f w).testBit k = w.testBit (f k) := by
      simpa only [inv k] using push_read inv.injective w (f k)
    rw [read] at au bu av bv
    exact inv.injective (uniq (f u) (f v) au bu av bv)

theorem rows_compatible (g : Generator) {i j : Nat} (bi : i<2806) (bj : j<2806)
    (ok : MayShare (rowsOf i) (rowsOf j)) : MayShare (rowsOf (index g.val i)) (rowsOf (index g.val j)) := by
  rw [← rows_push g bi,← rows_push g bj]
  exact mayShare_push (rowPos_inv g) ok

#print axioms rows_compatible
end ScalesSearch.Move
