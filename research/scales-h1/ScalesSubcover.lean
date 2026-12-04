import ScalesCoverPrefix

/-! The first pivot choices form an actual subset of any given exact cover. -/
namespace ScalesSearch.Exact
open Finset

theorem Covers.front_subcover {shape left chosen} (c : Covers shape left chosen)
    (rows : Table) (n : Nat)
    (listed : ∀ i ∈ chosen, ∀ k, (shape i).testBit k = true → (i,shape i) ∈ rows k) :
    ∃ picks ⊆ chosen, ∃ rem, (code picks,rem) ∈ frontier rows n left ∧
      Covers shape rem (chosen \ picks) := by
  induction n generalizing left chosen with
  | zero =>
    refine ⟨∅,empty_subset _,left,?_,by simpa using c⟩
    simp [frontier,code]
  | succ n ih =>
    by_cases z : left = 0
    · subst left
      refine ⟨∅,empty_subset _,0,?_,by simpa using c⟩
      simp [frontier,code]
    have top := Nat.testBit_log2 z
    obtain ⟨j,⟨hj,on⟩,_⟩ := c.position left.log2 top
    obtain ⟨ps,sub,rem,mem,rest⟩ := ih (c.erase hj)
      (fun i hi => listed i (mem_erase.mp hi).2)
    have away : j ∉ ps := fun h => (mem_erase.mp (sub h)).1 rfl
    have nz : Nat.beq left 0 = false := Bool.eq_false_iff.mpr (fun h => z (Nat.eq_of_beq_eq_true h))
    refine ⟨insert j ps,insert_subset hj (sub.trans (erase_subset _ _)),rem,?_,?_⟩
    · simp only [frontier,nz,cond_false]
      apply List.mem_flatMap.mpr
      refine ⟨(j,shape j),listed j hj _ on,?_⟩
      have fits : Nat.land (shape j) left = shape j := c.inside j hj
      simp only [fits,Nat.beq_refl,cond_true]
      apply List.mem_map.mpr
      refine ⟨(code ps,rem),mem,?_⟩
      simp [code,away,Nat.shiftLeft_eq]
    · have eq : chosen \ insert j ps = chosen.erase j \ ps := by
        ext i
        simp only [mem_sdiff,mem_insert,mem_erase]
        tauto
      rwa [eq]

#print axioms Covers.front_subcover
end ScalesSearch.Exact
