import FormalConjectures.ErdosProblems.«142»

/-! Transfer bounds for progression-free subsets of an interval to a finite cyclic group. -/

namespace CyclicInterval117

/-- Nonzero common differences are tested in the cyclic group itself. -/
def Avoids {m : ℕ} (k : ℕ) (E : Finset (ZMod m)) : Prop :=
  ¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E

/-- Cut the cycle at a missing residue. The remaining representatives lie in [1,m-1]. -/
theorem cut_at_gap {k m N : ℕ} [NeZero m] (hk : 2 ≤ k)
    (E : Finset (ZMod m)) (free : Avoids k E) {z : ZMod m} (gap : z ∉ E)
    (hN : m - 1 ≤ N) : E.card ≤ Erdos142.r k N := by
  classical
  let f (x : ZMod m) := (x - z).val
  let S := E.image f
  have inj : Function.Injective f := by
    intro x y h
    simpa only [sub_add_cancel] using
      congrArg (fun w : ZMod m => w + z) ((ZMod.val_injective m) h)
  have interval : S ⊆ Finset.Icc 1 (m - 1) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have hpos : (x - z).val ≠ 0 := by
      intro h
      have hzero : x - z = 0 := (ZMod.val_injective m) (by simpa using h)
      exact gap ((sub_eq_zero.mp hzero) ▸ hx)
    have hlt := ZMod.val_lt (x - z)
    exact Finset.mem_Icc.mpr (by dsimp [f]; omega)
  have apfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rintro T hT ⟨a, d, hcard, hterms⟩
    have term (i : ℕ) (hi : i < k) : a + i * d ∈ S := by
      apply hT
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    by_cases hd : d = 0
    · have hsingle : T ⊆ {a} := by
        rw [hterms]
        rintro _ ⟨i, _, rfl⟩
        simp [hd]
      simpa [← hcard] using Set.encard_mono hsingle
    · have ha := Finset.mem_Icc.mp (interval (by simpa using term 0 (by omega)))
      have had := Finset.mem_Icc.mp (interval (by simpa using term 1 (by omega)))
      have hm := NeZero.pos m
      have hdm : d < m := by omega
      have hmod : (d : ZMod m) ≠ 0 := by
        intro he
        have := congrArg ZMod.val he
        simp [ZMod.val_cast_of_lt hdm, hd] at this
      apply False.elim
      apply free
      refine ⟨z + (a : ZMod m), (d : ZMod m), hmod, ?_⟩
      intro i hi
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (term i hi)
      have hev := congrArg (fun n : ℕ => (n : ZMod m)) he
      change ((x - z).val : ZMod m) = ((a + i * d : ℕ) : ZMod m) at hev
      simp only [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] at hev
      have hxe : z + (a : ZMod m) + (i : ZMod m) * d = x := by
        rw [add_assoc, ← hev]
        abel
      exact hxe ▸ hx
  rw [← Finset.card_image_of_injective E inj]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, interval.trans (Finset.Icc_subset_Icc_right hN), apfree, rfl⟩
  refine ⟨N, ?_⟩
  rintro n ⟨U, hU, _, rfl⟩
  simpa using Finset.card_le_card hU

/-- A whole nontrivial cycle contains the progression with start 0 and difference 1. -/
theorem cyclic_le {k m N : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (E : Finset (ZMod m)) (free : Avoids k E) (hN : m - 1 ≤ N) :
    E.card ≤ Erdos142.r k N := by
  classical
  let : Fact (1 < m) := ⟨hm⟩
  let : NeZero m := ⟨by omega⟩
  by_cases gap : ∃ z, z ∉ E
  · obtain ⟨z, hz⟩ := gap
    exact cut_at_gap hk E free hz hN
  · push Not at gap
    exact (free ⟨0, 1, one_ne_zero, fun i _ => gap _⟩).elim

/-- The general statement of the cyclic-to-interval step on Left to Solve. -/
theorem cyclic_to_interval (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (E : Finset (ZMod m)) (free : Avoids k E) : E.card ≤ Erdos142.r k m := by
  by_cases hm' : 2 ≤ m
  · exact cyclic_le hk hm' E free (by omega)
  · obtain rfl : m = 1 := by omega
    classical
    have small : E.card ≤ 1 := by simpa using E.card_le_univ
    apply small.trans
    unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨{1}, by simp, ?_, by simp⟩
    · refine ⟨1, ?_⟩
      rintro n ⟨U, hU, _, rfl⟩
      simpa using Finset.card_le_card hU
    · rintro T hT ⟨a, d, hc, _⟩
      rw [← hc]
      simpa using Set.encard_mono hT

theorem cyclic118 (h117 : Erdos142.r 5 117 = 68)
    (E : Finset (ZMod 118)) (free : Avoids 5 E) : E.card ≤ 68 := by
  rw [← h117]
  exact cyclic_le (by decide : 2 ≤ 5) (by decide : 2 ≤ 118) E free (by decide)

end CyclicInterval117

#print axioms CyclicInterval117.cyclic_to_interval
#print axioms CyclicInterval117.cyclic118
