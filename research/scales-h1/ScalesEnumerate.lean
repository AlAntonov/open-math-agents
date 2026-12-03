import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise

namespace ScalesSearch.Exact
open Finset

abbrev Table := Nat → List (Nat × Nat)
def code (chosen : Finset Nat) : Nat := ∑ i ∈ chosen, 2^i

/-- Visit uncovered positions from high to low. A table entry names a tile
and gives the subset of positions that this tile covers. -/
def enumerate (rows : Table) : Nat → Nat → List Nat
  | 0, left => if left = 0 then [0] else []
  | n+1, left =>
    if left = 0 then [0] else if left.testBit n then
      (rows n).flatMap fun (i, shape) =>
        if Nat.beq (shape &&& left) shape then
          (enumerate rows n (left ^^^ shape)).map (fun rest => 2^i + rest)
        else []
    else enumerate rows n left

structure Covers (shape : Nat → Nat) (left : Nat) (chosen : Finset Nat) : Prop where
  nonempty : ∀ i ∈ chosen, shape i ≠ 0
  inside : ∀ i ∈ chosen, shape i &&& left = shape i
  position : ∀ k, left.testBit k = true → ∃! i, i ∈ chosen ∧ (shape i).testBit k = true

private theorem bit_inside {s t : Nat} (eq : s &&& t = s) {k : Nat}
    (h : s.testBit k = true) : t.testBit k = true := by
  have e := congrArg (fun n : Nat => n.testBit k) eq
  simpa [Nat.testBit_and,h] using e

theorem Covers.erase {shape left chosen} (h : Covers shape left chosen) {i : Nat} (hi : i ∈ chosen) :
    Covers shape (left ^^^ shape i) (chosen.erase i) := by
  refine ⟨fun j hj => h.nonempty j (mem_erase.mp hj).2, ?_, ?_⟩
  · intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_xor]
    cases e : (shape j).testBit k with
    | false => rfl
    | true =>
      have hl := bit_inside (h.inside j hj) e
      have off : (shape i).testBit k = false := Bool.eq_false_iff.mpr (fun yes =>
        ne ((h.position k hl).unique ⟨hj,e⟩ ⟨hi,yes⟩))
      simp [hl,off]
  · intro k hk
    rw [Nat.testBit_xor] at hk
    have off : (shape i).testBit k = false := Bool.eq_false_iff.mpr (by
      intro yes
      have hl := bit_inside (h.inside i hi) yes
      simp [yes,hl] at hk)
    have hl : left.testBit k = true := by simpa [off] using hk
    obtain ⟨j,⟨hj,yes⟩,uniq⟩ := h.position k hl
    refine ⟨j,⟨mem_erase.mpr ⟨?_,hj⟩,yes⟩,fun u hu => uniq u ⟨(mem_erase.mp hu.1).2,hu.2⟩⟩
    rintro rfl
    simp [off] at yes

theorem Covers.zero {shape chosen} (h : Covers shape 0 chosen) : chosen = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact h.nonempty i hi (by simpa using (h.inside i hi).symm)

/-- Completeness only requires that every admissible tile through a position
is listed there. Additional entries are harmless for an exclusion proof. -/
theorem complete (rows : Table) (shape : Nat → Nat) (n left : Nat) (chosen : Finset Nat)
    (ok : Covers shape left chosen)
    (bounded : ∀ k, n ≤ k → left.testBit k = false)
    (listed : ∀ i ∈ chosen, ∀ k, (shape i).testBit k = true → (i,shape i) ∈ rows k) :
    code chosen ∈ enumerate rows n left := by
  induction n generalizing left chosen with
  | zero =>
    have eq : left = 0 := Nat.eq_of_testBit_eq (fun k => by simp [bounded k (by omega)])
    subst left
    rw [ok.zero]
    simp [enumerate,code]
  | succ n ih =>
    by_cases empty : left = 0
    · subst left
      rw [ok.zero]
      simp [enumerate,code]
    rw [enumerate,if_neg empty]
    cases hn : left.testBit n with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      exact ih left chosen ok (fun k hk => by
        rcases Nat.eq_or_lt_of_le hk with h|h
        · simpa [← h] using hn
        · exact bounded k h) listed
    | true =>
      simp only [if_true]
      obtain ⟨i,⟨hi,yes⟩,_⟩ := ok.position n hn
      refine List.mem_flatMap.mpr ⟨(i,shape i),listed i hi n yes,?_⟩
      simp only [ok.inside i hi,Nat.beq_refl,if_true]
      have smaller : ∀ k, n ≤ k → (left ^^^ shape i).testBit k = false := by
        intro k hk
        rw [Nat.testBit_xor]
        rcases Nat.eq_or_lt_of_le hk with rfl|large
        · simp [yes,hn]
        · have hl := bounded k large
          have off : (shape i).testBit k = false := Bool.eq_false_iff.mpr (fun h =>
            Bool.noConfusion (hl.symm.trans (bit_inside (ok.inside i hi) h)))
          simp [hl,off]
      have tail := ih (left ^^^ shape i) (chosen.erase i) (ok.erase hi) smaller
        (fun j hj => listed j (mem_erase.mp hj).2)
      exact List.mem_map.mpr ⟨_,tail,by
        unfold code
        rw [Nat.add_comm]
        exact sum_erase_add _ _ hi⟩

#print axioms complete
end ScalesSearch.Exact
