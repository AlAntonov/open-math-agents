import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

namespace CaseFour.Columns

/-- A block consists of columns with one marked pivot row each. Distinct
columns mark distinct rows, so the columns can be numbered by increasing row. -/
theorem sort_block {k n : Nat} (mark : Fin k → Fin n) (hinj : Function.Injective mark) :
    ∃ σ : Equiv.Perm (Fin k), StrictMono (mark ∘ σ) := by
  classical
  let marked := Finset.univ.image mark
  have size : marked.card = k := by
    simp [marked, Finset.card_image_of_injective _ hinj]
  let e : Fin k ≃ ↥marked := Equiv.ofBijective
    (fun i => ⟨mark i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq => hinj (congrArg Subtype.val eq), by
      rintro ⟨v, hv⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨i, Subtype.ext hi⟩⟩
  let sorted := marked.orderIsoOfFin size
  refine ⟨sorted.toEquiv.trans e.symm, ?_⟩
  have key (i : Fin k) : mark (e.symm (sorted i)) = (sorted i).val :=
    congrArg Subtype.val (e.apply_symm_apply (sorted i))
  intro i j hij
  change mark (e.symm (sorted i)) < mark (e.symm (sorted j))
  rw [key, key]
  exact sorted.strictMono hij

private theorem lower {k n} (f : Fin k → Fin n) (hf : StrictMono f) (i : Fin k) :
    i.val ≤ (f i).val := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < k := by omega
    have step := hf (show (⟨i, hi'⟩ : Fin k) < ⟨i+1, hi⟩ by exact Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hi') step)

/-- Corner unit clauses and the binary inversion clauses used by the encoder. -/
theorem sorted_constraints {k n} (f : Fin k → Fin n) (hf : StrictMono f) :
    (∀ i, i.val ≤ (f i).val ∧ (f i).val + k ≤ n + i.val) ∧
    (∀ i j, i < j → ∀ x y, f i = x → f j = y → ¬ y < x) := by
  constructor
  · intro i
    refine ⟨lower f hf i, ?_⟩
    have revMono : StrictMono (fun j : Fin k => (f j.rev).rev) := fun _ _ h =>
      Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr h))
    have h := lower _ revMono i.rev
    simp only [Fin.rev_rev, Fin.val_rev] at h
    have := i.isLt
    have := (f i).isLt
    omega
  · rintro i j hij _ _ rfl rfl
    exact not_lt_of_gt (hf hij)

end CaseFour.Columns
