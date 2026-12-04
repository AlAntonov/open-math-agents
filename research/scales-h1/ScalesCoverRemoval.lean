import ScalesEnumerate

/-! Removing specified members of an exact cover gives a cover of the residual mask. -/
namespace ScalesSearch.Exact
open Finset

def afterTiles (shape : Nat → Nat) (left : Nat) (xs : List Nat) :=
  xs.foldl (fun n i => Nat.xor n (shape i)) left

theorem Covers.removeList {shape left tiles} (c : Covers shape left tiles) (xs : List Nat)
    (unique : xs.Nodup) (included : ∀ i ∈ xs, i ∈ tiles) :
    ∃ rest ⊆ tiles, Covers shape (afterTiles shape left xs) rest ∧
      rest.card+xs.length = tiles.card ∧
      code tiles = xs.foldr (fun i n => 2^i+n) 0 + code rest := by
  induction xs generalizing left tiles with
  | nil => exact ⟨tiles,Subset.rfl,c,by simp,by simp⟩
  | cons i xs ih =>
    have hi := included i List.mem_cons_self
    have inc (j) (hj : j ∈ xs) : j ∈ tiles.erase i :=
      mem_erase.mpr ⟨fun h => unique.notMem (h ▸ hj),included j (List.mem_cons_of_mem _ hj)⟩
    obtain ⟨rest,sub,cover,card,sum⟩ := ih (c.erase hi) unique.of_cons inc
    refine ⟨rest,sub.trans (erase_subset _ _),cover,?_,?_⟩
    · rw [card_erase_of_mem hi] at card
      have positive := card_pos.mpr ⟨i,hi⟩
      simp only [List.length_cons]
      omega
    · have erase : code (tiles.erase i) + 2^i = code tiles := sum_erase_add _ _ hi
      rw [← erase,sum]
      simp only [List.foldr_cons]
      omega

#print axioms Covers.removeList
end ScalesSearch.Exact
