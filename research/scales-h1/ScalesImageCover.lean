import ScalesEnumerate

namespace ScalesSearch.Exact
open Finset

theorem image_cover {α : Type} {s : Finset α} {f : α → Nat} {shape : Nat → Nat} {left : Nat}
    (nonzero : ∀ z ∈ s, shape (f z) ≠ 0)
    (positions : ∀ k, (∃ z ∈ s, (shape (f z)).testBit k = true) ↔ left.testBit k = true)
    (unique : ∀ k z, z ∈ s → ∀ w, w ∈ s →
      (shape (f z)).testBit k = true → (shape (f w)).testBit k = true → z = w) :
    Covers shape left (s.image f) := by
  constructor
  · rintro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact nonzero z hz
  · rintro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases h : (shape (f z)).testBit k with
    | false => rfl
    | true => simp [(positions k).mp ⟨z,hz,h⟩]
  · intro k hk
    obtain ⟨z,hz,yes⟩ := (positions k).mpr hk
    refine ⟨f z,⟨mem_image_of_mem _ hz,yes⟩,?_⟩
    rintro j ⟨hj,h⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact congrArg f (unique k w hw z hz h yes)

end ScalesSearch.Exact
