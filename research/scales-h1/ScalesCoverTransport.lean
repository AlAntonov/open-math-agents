import ScalesEnumerate

/-! Transport exact covers under a permutation of the positions and a relabeling of their tiles. -/

namespace ScalesSearch.Exact
open Finset

theorem Covers.transport {shape shape' : Nat → Nat} {left right : Nat} {chosen : Finset Nat}
    (h : Covers shape left chosen) (rename position : Nat → Nat)
    (onto : Function.Surjective position)
    (tile : ∀ i ∈ chosen, ∀ k, (shape' (rename i)).testBit (position k) = (shape i).testBit k)
    (target : ∀ k, right.testBit (position k) = left.testBit k) :
    Covers shape' right (chosen.image rename) := by
  refine ⟨?_,?_,?_⟩
  · intro j member
    obtain ⟨i,hi,rfl⟩ := mem_image.mp member
    have yes := (tile i hi (shape i).log2).trans (Nat.testBit_log2 (h.nonempty i hi))
    intro z
    simp [z] at yes
  · intro j member
    obtain ⟨i,hi,rfl⟩ := mem_image.mp member
    apply Nat.eq_of_testBit_eq
    intro p
    obtain ⟨k,rfl⟩ := onto p
    rw [Nat.testBit_and,tile i hi,target]
    have eq := congrArg (fun a : Nat => a.testBit k) (h.inside i hi)
    simpa only [Nat.testBit_and] using eq
  · intro p on
    obtain ⟨k,rfl⟩ := onto p
    obtain ⟨i,⟨hi,yes⟩,uniq⟩ := h.position k ((target k).symm.trans on)
    refine ⟨rename i,⟨mem_image.mpr ⟨i,hi,rfl⟩,(tile i hi k).trans yes⟩,?_⟩
    rintro j ⟨hj,hit⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact congrArg rename (uniq u ⟨hu,(tile u hu k).symm.trans hit⟩)

#print axioms Covers.transport
end ScalesSearch.Exact
