import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3

/-!
The triangular increment of Theorem 2.1 and the iteration in section 10
of *Quasipolynomial Bounds for Arithmetic Progressions*. The exact Erdős
142 step follows from local increments on long roots. Producing the fresh
positive return on an arbitrary such root is the remaining premise.
-/

namespace Erdos142.FiniteHorizon

open Real

/-- At a fixed spatial point, the integer slots of a narrow triangular
cell are uniquely determined. Split each vector block into scalar slots. -/
lemma cell_slots_unique {d : ℕ} (center : Fin d → (Fin d → ℤ) → ℝ)
    (prior : ∀ i b b', (∀ j < i, b j = b' j) → center i b = center i b')
    {width : Fin d → ℝ} (narrow : ∀ i, 2 * width i < 1)
    {b b' : Fin d → ℤ}
    (hb : ∀ i, |(b i : ℝ) - center i b| ≤ width i)
    (hb' : ∀ i, |(b' i : ℝ) - center i b'| ≤ width i) : b = b' := by
  have agree (n : ℕ) : ∀ i : Fin d, i.val < n → b i = b' i := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      have same := prior i b b' (fun j hj => ih j
        (lt_of_lt_of_le (show j.val < i.val from hj) (by omega)))
      obtain ⟨hl, hu⟩ := abs_le.mp (hb i)
      obtain ⟨hl', hu'⟩ := abs_le.mp (hb' i)
      rw [← same] at hl' hu'
      have left : (b i : ℝ) < (b' i : ℝ) + 1 := by linarith [narrow i]
      have right : (b' i : ℝ) < (b i : ℝ) + 1 := by linarith [narrow i]
      have h1 : b i < b' i + 1 := by exact_mod_cast left
      have h2 : b' i < b i + 1 := by exact_mod_cast right
      omega
  exact funext (fun i => agree d i i.isLt)

/-- The strict certificate after pulling an integer-affine slice back to
the original interval. Multiplying by its length cancels both averages. -/
def DensityCertificate (S inner outer : Finset ℕ) (a : ℝ) : Prop :=
  inner ⊆ outer ∧ a * (outer.card : ℝ) < ((S ∩ inner).card : ℝ)

lemma certificate_below_one {S inner outer : Finset ℕ} {a : ℝ}
    (cert : DensityCertificate S inner outer a) : a < 1 := by
  obtain ⟨hsub, hmass⟩ := cert
  have h : ((S ∩ inner).card : ℝ) ≤ outer.card := by
    exact_mod_cast Finset.card_le_card ((Finset.inter_subset_right).trans hsub)
  by_contra! ha
  have h' := mul_le_mul_of_nonneg_right ha (show 0 ≤ (outer.card : ℝ) by positivity)
  linarith

lemma interval_initial {S : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (hS : S ⊆ Finset.Icc 1 N) (hcard : 0 < S.card) :
    DensityCertificate S (Finset.Icc 1 N) (Finset.Icc 1 N) (((S.card : ℝ) / N) / 2) := by
  refine ⟨fun _ hx => hx, ?_⟩
  rw [Finset.inter_eq_left.mpr hS]
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have hz : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast hcard
  field_simp
  linarith

open MeasureTheory

/-- The averaging step in root compression. Strict sites have coverage at
least v while enlarged sites have coverage at most w. Some common center
retains the discounted certificate even for an arbitrarily small surplus. -/
lemma select_compressed_cell {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    {S inner outer : Finset ℕ} {a v w : ℝ} (old : DensityCertificate S inner outer a)
    (ha : 0 ≤ a) (hv : 0 < v) (hw : 0 < w) (U V : Z → Finset ℕ)
    (nested : ∀ z, U z ⊆ V z) (inside : ∀ z, V z ⊆ outer)
    (li : ∀ x ∈ S ∩ inner, Integrable (fun z => if x ∈ U z then (1:ℝ) else 0) μ)
    (ui : ∀ x ∈ outer, Integrable (fun z => if x ∈ V z then (1:ℝ) else 0) μ)
    (lc : ∀ x ∈ S ∩ inner, v ≤ ∫ z, (if x ∈ U z then (1:ℝ) else 0) ∂μ)
    (uc : ∀ x ∈ outer, (∫ z, (if x ∈ V z then (1:ℝ) else 0) ∂μ) ≤ w) :
    ∃ z, DensityCertificate S (U z) (V z) (a * v / w) := by
  classical
  let A := S ∩ inner
  let lo (x : ℕ) (z : Z) : ℝ := if x ∈ U z then 1 else 0
  let hi (x : ℕ) (z : Z) : ℝ := if x ∈ V z then 1 else 0
  let q := a * v / w
  have hq : 0 ≤ q := div_nonneg (mul_nonneg ha hv.le) hw.le
  by_contra! bad
  have pt (z : Z) : ∑ x ∈ A, lo x z ≤ q * ∑ x ∈ outer, hi x z := by
    have lcount : ∑ x ∈ A, lo x z = ((A ∩ U z).card : ℝ) := by
      simp [lo]
    have ucount : ∑ x ∈ outer, hi x z = ((V z).card : ℝ) := by
      rw [show (∑ x ∈ outer, hi x z) = ((outer ∩ V z).card : ℝ) by
        simp [hi], Finset.inter_eq_right.mpr (inside z)]
    rw [lcount, ucount]
    have hsub : A ∩ U z ⊆ S ∩ U z := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
        (Finset.mem_inter.mp hx).2⟩
    apply le_trans (show ((A ∩ U z).card : ℝ) ≤ (S ∩ U z).card by exact_mod_cast Finset.card_le_card hsub)
    exact le_of_not_gt (fun h => bad z ⟨nested z, h⟩)
  have hli : ∀ x ∈ A, Integrable (lo x) μ := li
  have hui : ∀ x ∈ outer, Integrable (hi x) μ := ui
  have hmid := integral_mono (integrable_finsetSum A hli)
    ((integrable_finsetSum outer hui).const_mul q) pt
  rw [integral_finsetSum A hli, integral_const_mul, integral_finsetSum outer hui] at hmid
  have lower : (A.card : ℝ) * v ≤ ∑ x ∈ A, ∫ z, lo x z ∂μ := by
    simpa using (Finset.sum_le_sum lc)
  have upper : (∑ x ∈ outer, ∫ z, hi x z ∂μ) ≤ (outer.card : ℝ) * w := by
    simpa using (Finset.sum_le_sum uc)
  have clash := lower.trans (hmid.trans (mul_le_mul_of_nonneg_left upper hq))
  have heq : q * ((outer.card : ℝ) * w) = (a * (outer.card : ℝ)) * v := by
    dsimp [q]
    field_simp
  rw [heq] at clash
  exact (not_le_of_gt (mul_lt_mul_of_pos_right old.2 hv)) clash

/-- Section 10. Index levels from the highest weight downwards. An increment
at a level can charge the bounds of earlier levels, but only additively
charge the current level. The degree bound is independent of the horizon. -/
lemma triangular_budget (levels degree roundsPower : ℕ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ (B : ℝ) (T : ℕ) (x : ℕ → ℕ → ℝ),
      2 ≤ B → (T : ℝ) ≤ B ^ roundsPower →
      (∀ i < levels, x 0 i ≤ B) →
      (∀ i < levels, ∀ t < T, ∀ M : ℝ, B ≤ M →
        (∀ j < i, x t j ≤ M) → x (t+1) i ≤ x t i + M ^ degree) →
      ∀ i < levels, ∀ t ≤ T, x t i ≤ B ^ e := by
  induction levels with
  | zero => exact ⟨1, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨e, he, envelope⟩ := ih
    let m := max e (roundsPower + e * degree)
    refine ⟨m + 1, by omega, ?_⟩
    intro B T x hB hT initial step
    have hB1 : 1 ≤ B := by linarith
    have older := envelope B T x hB hT
      (fun i hi => initial i (by omega)) (fun i hi => step i (by omega))
    have lePow (a b : ℕ) (h : a ≤ b) : B ^ a ≤ B ^ b :=
      pow_le_pow_right₀ hB1 h
    have hBe : B ≤ B ^ e := by simpa using lePow 1 e he
    have accumulate (t : ℕ) (ht : t ≤ T) :
        x t n ≤ B + (t : ℝ) * (B ^ e) ^ degree := by
      induction t with
      | zero => simpa using initial n (by omega)
      | succ t ih =>
        have hs := step n (by omega) t (by omega) (B ^ e) hBe
          (fun j hj => older j hj t (by omega))
        have hp := ih (by omega)
        push_cast
        linarith
    intro i hi t ht
    have hem : e ≤ m := le_max_left _ _
    by_cases hil : i < n
    · exact (older i hil t ht).trans (lePow e (m+1) (by omega))
    have hin : i = n := by omega
    subst i
    have htm : (t : ℝ) ≤ B ^ roundsPower :=
      (show (t : ℝ) ≤ T by exact_mod_cast ht).trans hT
    have hcost : (t : ℝ) * (B ^ e) ^ degree ≤ B ^ m := calc
      _ ≤ B ^ roundsPower * (B ^ e) ^ degree :=
        mul_le_mul_of_nonneg_right htm (by positivity)
      _ = B ^ (roundsPower + e * degree) := by rw [pow_add, pow_mul]
      _ ≤ B ^ m := lePow _ _ (le_max_right _ _)
    have hBm : B ≤ B ^ m := hBe.trans (lePow _ _ hem)
    calc
      x t n ≤ B + (t : ℝ) * (B ^ e) ^ degree := accumulate t ht
      _ ≤ B ^ m * 2 := by linarith
      _ ≤ B ^ m * B := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = B ^ (m + 1) := (pow_succ _ _).symm

/-- Logarithmic slice losses add across rounds. One extra triangular level
holds their partial sums. The same exponent works for every horizon whose
length satisfies the prescribed polynomial bound. -/
lemma root_cost_budget (levels degree roundsPower : ℕ) :
    ∃ e : ℕ, ∀ (B : ℝ) (T : ℕ) (x : ℕ → ℕ → ℝ) (loss : ℕ → ℝ),
      2 ≤ B → (T : ℝ) ≤ B ^ roundsPower →
      (∀ i < levels, x 0 i ≤ B) →
      (∀ i < levels, ∀ t < T, ∀ M : ℝ, B ≤ M →
        (∀ j < i, x t j ≤ M) → x (t+1) i ≤ x t i + M ^ degree) →
      (∀ t < T, ∀ M : ℝ, B ≤ M → (∀ j < levels, x t j ≤ M) →
        loss t ≤ M ^ degree) →
      ∑ t ∈ Finset.range T, loss t ≤ B ^ e := by
  obtain ⟨e, _, bound⟩ := triangular_budget (levels+1) degree roundsPower
  refine ⟨e, ?_⟩
  intro B T x loss hB hT init step cost
  let X (t i : ℕ) : ℝ := if i = levels then ∑ u ∈ Finset.range t, loss u else x t i
  have initX (i : ℕ) (hi : i < levels + 1) : X 0 i ≤ B := by
    by_cases h : i = levels
    · simpa [X, h] using (show 0 ≤ B by linarith)
    · simpa [X, h] using init i (by omega)
  have stepX (i : ℕ) (hi : i < levels + 1) (t : ℕ) (ht : t < T)
      (M : ℝ) (hM : B ≤ M) (old : ∀ j < i, X t j ≤ M) :
      X (t+1) i ≤ X t i + M ^ degree := by
    have earlier (j : ℕ) (hj : j < i) : x t j ≤ M := by
      simpa [X, show j ≠ levels by omega] using old j hj
    by_cases h : i = levels
    · subst i
      simpa [X, Finset.sum_range_succ] using
        add_le_add_right (cost t ht M hM earlier) (∑ u ∈ Finset.range t, loss u)
    · simpa [X, h] using step i (by omega) t ht M hM earlier
  simpa [X] using bound B T X hB hT initX stepX levels (by omega) T le_rfl

/-- A certificate below one may advance by a fixed factor. At the
manuscript's chosen horizon the final target is already at least one. -/
lemma no_full_run {α η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (cert : ℕ → ℝ → Prop)
    (initial : cert 0 (α / 2))
    (cap : ∀ t a, cert t a → a < 1)
    (step : ∀ t < ⌈log (2 / α) / log (1 + η)⌉₊, ∀ a, cert t a →
      cert (t+1) (a * (1 + η))) : False := by
  let T := ⌈log (2 / α) / log (1 + η)⌉₊
  have gain : 0 < log (1 + η) := Real.log_pos (by linarith)
  have hg : 0 < 1 + η := by linarith
  have run (t : ℕ) (ht : t ≤ T) : cert t (α / 2 * (1 + η) ^ t) := by
    induction t with
    | zero => simpa using initial
    | succ t ih =>
      simpa [pow_succ, mul_assoc] using
        step t (show t < T by omega) _ (ih (by omega))
  have cutoff : log (2 / α) ≤ (T : ℝ) * log (1 + η) :=
    (div_le_iff₀ gain).mp (Nat.le_ceil _)
  have hgrowth := Real.exp_le_exp.mpr cutoff
  rw [Real.exp_log (by positivity : 0 < 2 / α), Real.exp_nat_mul,
    Real.exp_log hg] at hgrowth
  have terminal := cap T _ (run T le_rfl)
  have hprod := (div_le_iff₀ hα).mp hgrowth
  nlinarith

/-- The section 10 inversion, with both constants of the finite-horizon
closure kept separate. -/
lemma invert_closure {N α K A : ℝ} (hN : 1 ≤ N)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hK : 0 < K) (hA : 0 < A)
    (closure : log N < K * (2 + log (1 / α)) ^ A) :
    α ≤ exp 2 * exp (-((K⁻¹) ^ A⁻¹) * (log N) ^ A⁻¹) := by
  have hlog : 0 ≤ log N := Real.log_nonneg hN
  have hbase : 0 ≤ 2 + log (1 / α) := by
    have : 1 ≤ 1 / α := (le_div_iff₀ hα).mpr (by linarith)
    linarith [Real.log_nonneg this]
  have hdiv : K⁻¹ * log N ≤ (2 + log (1 / α)) ^ A := by
    have hd : log N / K < (2 + log (1 / α)) ^ A :=
      (div_lt_iff₀ hK).mpr (by linarith)
    simpa only [div_eq_inv_mul] using hd.le
  have hp := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hK.le) hlog) hdiv (inv_nonneg.mpr hA.le)
  rw [Real.mul_rpow (inv_nonneg.mpr hK.le) hlog, ← Real.rpow_mul hbase,
    mul_inv_cancel₀ hA.ne', Real.rpow_one, one_div, Real.log_inv] at hp
  rw [← Real.exp_add, ← Real.exp_log hα]
  apply Real.exp_le_exp.mpr
  linarith

/-- The exact H1 follows if sufficiently long intervals support all rounds
of the manuscript's certificate increment. This hypothesis still requires
the analytic construction of the cells and their root-side estimates. -/
theorem h1_of_increments
    (realize : ∀ k : ℕ, 4 ≤ k → ∃ K A η : ℝ, 0 < K ∧ 0 < A ∧ 0 < η ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
      let α : ℝ := (S.card : ℝ) / N
      K * (2 + log (1 / α)) ^ A ≤ log (N : ℝ) →
      ∃ cert : ℕ → ℝ → Prop, cert 0 (α / 2) ∧
        (∀ t a, cert t a → a < 1) ∧
        ∀ t < ⌈log (2 / α) / log (1 + η)⌉₊, ∀ a, cert t a →
          cert (t+1) (a * (1 + η))) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  intro k hk
  obtain ⟨K, A, η, hK, hA, hη, hc⟩ := realize k hk
  refine ⟨exp 2, (K⁻¹) ^ A⁻¹, A⁻¹, Real.exp_pos _, by positivity, by positivity, ?_⟩
  intro N hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : 0 < (N : ℝ) := by linarith
  let E : Set ℕ := {x | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
                          (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x}
  by_cases hz : r k N = 0
  · rw [hz, Nat.cast_zero]
    positivity
  have nonempty : E.Nonempty := by
    by_contra hempty
    have : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    exact hz (show sSup E = 0 by simp [this])
  have bounded : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_le_card hS).trans (by simp)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem nonempty bounded
  change S.card = r k N at hcard
  have hcard₀ : 0 < S.card := by omega
  have hα : 0 < (S.card : ℝ) / N := by positivity
  have hα₁ : (S.card : ℝ) / N ≤ 1 := by
    apply (div_le_iff₀ hN₀).mpr
    rw [one_mul]
    exact_mod_cast (Finset.card_le_card hS).trans (show (Finset.Icc 1 N).card ≤ N by simp)
  have closure : log (N : ℝ) < K * (2 + log (1 / ((S.card : ℝ) / N))) ^ A := by
    by_contra! hlarge
    obtain ⟨cert, h₀, hcap, hstep⟩ := hc N S hN hS hfree hcard₀ hlarge
    exact no_full_run hα hη cert h₀ hcap hstep
  have h := (div_le_iff₀ hN₀).mp (invert_closure hN₁ hα hα₁ hK hA closure)
  rw [← hcard]
  linarith

/-- A run may stall if its next root slice is too short. Each charge
dominates both the logarithmic slice loss and the next side requirement.
Thus paying the prefix through round t suffices to execute that round. -/
def CellRun (S : Finset ℕ) (N : ℕ) (α η B : ℝ) (levels degree : ℕ) : Prop :=
  let T := ⌈log (2 / α) / log (1 + η)⌉₊
  ∃ (x : ℕ → ℕ → ℝ) (charge target : ℕ → ℝ),
    (∀ i < levels, x 0 i ≤ B) ∧
    (∀ i < levels, ∀ t < T, ∀ M : ℝ, B ≤ M →
      (∀ j < i, x t j ≤ M) → x (t+1) i ≤ x t i + M ^ degree) ∧
    (∀ t, 0 ≤ charge t) ∧
    (∀ t < T, ∀ M : ℝ, B ≤ M → (∀ j < levels, x t j ≤ M) →
      charge t ≤ M ^ degree) ∧
    α / 2 ≤ target 0 ∧
    (∀ t, ∃ inner outer, DensityCertificate S inner outer (target t)) ∧
    ∀ t < T, (∑ u ∈ Finset.range (t+1), charge u) ≤ log (N : ℝ) →
      target t * (1 + η) ≤ target (t+1)

/-- Section 10 closure from a local, graded cost forecast. Neither a
polynomial total cost nor the existence of a full sequence of successful
increments is assumed. Both follow inside the proof. -/
theorem h1_of_cell_runs
    (cells : ∀ k : ℕ, 4 ≤ k → ∃ (levels degree : ℕ) (D η : ℝ),
      0 < D ∧ 0 < η ∧ ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N →
        S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        let α : ℝ := (S.card : ℝ) / N
        ∀ B : ℝ, D * (2 + log (1 / α)) ≤ B → 2 ≤ B →
          CellRun S N α η B levels degree) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  apply h1_of_increments
  intro k hk
  obtain ⟨levels, degree, D, η, hD, hη, make⟩ := cells k hk
  obtain ⟨e, budget⟩ := root_cost_budget levels degree 1
  let g := log (1 + η)
  have hg : 0 < g := Real.log_pos (by linarith)
  let F := max D (2 + g⁻¹)
  have hF : 2 + g⁻¹ ≤ F := le_max_right _ _
  have hF₁ : 1 ≤ F := by linarith [inv_pos.mpr hg]
  refine ⟨F ^ e, ((e+1 : ℕ) : ℝ), η, pow_pos (by linarith) _, by positivity, hη, ?_⟩
  intro N S hN hS hfree hcard
  let α : ℝ := (S.card : ℝ) / N
  let p := 2 + log (1 / α)
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := by
    apply (div_le_iff₀ hN₀).mpr
    rw [one_mul]
    exact_mod_cast (Finset.card_le_card hS).trans (show (Finset.Icc 1 N).card ≤ N by simp)
  have hp : 2 ≤ p := by
    have h := Real.log_nonneg ((le_div_iff₀ hα).mpr (by linarith) : 1 ≤ 1 / α)
    dsimp [p]
    linarith
  let B := F * p
  let T := ⌈log (2 / α) / g⌉₊
  have hB : 2 ≤ B := hp.trans (le_mul_of_one_le_left (by linarith) hF₁)
  have hlog2 : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlogα : log (2 / α) ≤ p := by
    dsimp [p]
    rw [Real.log_div (by norm_num) hα.ne', one_div, Real.log_inv]
    linarith
  have hT : (T : ℝ) ≤ B := by
    have hquot : 0 ≤ log (2 / α) / g :=
      div_nonneg (Real.log_nonneg ((le_div_iff₀ hα).mpr (by linarith))) hg.le
    have hn : (T : ℝ) ≤ log (2 / α) / g + 1 := (Nat.ceil_lt_add_one hquot).le
    have hqp := mul_le_mul_of_nonneg_right hlogα (inv_nonneg.mpr hg.le)
    rw [div_eq_mul_inv] at hn
    have hB' := mul_le_mul_of_nonneg_right hF (show 0 ≤ p by linarith)
    dsimp [B]
    nlinarith
  change F ^ e * p ^ ((e+1 : ℕ) : ℝ) ≤ log (N : ℝ) → _
  intro large
  have hcost : B ^ e ≤ log (N : ℝ) := by
    rw [Real.rpow_natCast] at large
    have hm : p ^ e ≤ p ^ (e+1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc
      B ^ e = F ^ e * p ^ e := mul_pow F p e
      _ ≤ F ^ e * p ^ (e+1) := mul_le_mul_of_nonneg_left hm (pow_nonneg (by linarith) _)
      _ ≤ log (N : ℝ) := large
  obtain ⟨x, charge, target, init, step, nonneg, cost, start, cap, advance⟩ :=
    make N S hN hS hfree hcard B
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith : 0 ≤ p)) hB
  have hall := budget B T x charge hB (by simpa using hT) init step cost
  have bounded (t : ℕ) : target t < 1 := by
    obtain ⟨_, _, hcert⟩ := cap t
    exact certificate_below_one hcert
  refine ⟨fun t a => a ≤ target t, start, fun t a ha => ha.trans_lt (bounded t), ?_⟩
  intro t ht a ha
  have hprefix : (∑ u ∈ Finset.range (t+1), charge u) ≤ ∑ u ∈ Finset.range T, charge u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show t+1 ≤ T from ht))
      (fun u _ _ => nonneg u)
  exact (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ 1 + η)).trans
    (advance t ht (hprefix.trans (hall.trans hcost)))

/-- Centers whose simultaneous test of radius r contains the residual y. -/
def centerBox {d : ℕ} (y : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  Set.Icc (fun i => y i - r) (fun i => y i + r)

open scoped Classical NNReal

lemma centerBox_coverage {d : ℕ} (y : Fin d → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z => if z ∈ centerBox y r then (1 : ℝ) else 0) volume ∧
    (∫ z, (if z ∈ centerBox y r then (1 : ℝ) else 0)) = (2*r)^d := by
  classical
  have hm : MeasurableSet (centerBox y r) := measurableSet_Icc
  have hf : volume (centerBox y r) ≠ ⊤ := by
    exact isCompact_Icc.measure_ne_top
  have heq : (fun z => if z ∈ centerBox y r then (1 : ℝ) else 0) =
      (centerBox y r).indicator (fun _ => (1 : ℝ)) := by
    funext z; simp [Set.indicator]
  rw [heq]
  constructor
  · exact (integrable_indicator_iff hm).mpr (integrableOn_const hf)
  · rw [integral_indicator_const 1 hm]
    change (volume (centerBox y r)).toReal • (1 : ℝ) = _
    have hab : (fun i : Fin d => y i - r) ≤ (fun i => y i + r) :=
      fun i => by linarith
    rw [centerBox, Real.volume_Icc_pi_toReal hab]
    simp [show ∀ i, y i + r - (y i - r) = 2*r from fun i => by ring]

/-- Simultaneous coverage of the finite set of strict and padded sites. -/
lemma select_residual_center {d : ℕ} (y : ℕ → Fin d → ℝ)
    {S inner outer : Finset ℕ} {a r R : ℝ}
    (old : DensityCertificate S inner outer a) (ha : 0 ≤ a)
    (hr : 0 < r) (hrR : r ≤ R) :
    ∃ z : Fin d → ℝ, (∃ v ∈ inner, z ∈ centerBox (y v) r) ∧
      DensityCertificate S
        (inner.filter fun u => z ∈ centerBox (y u) r)
        (outer.filter fun u => z ∈ centerBox (y u) R)
        (a * (2*r)^d / (2*R)^d) := by
  classical
  let U (z : Fin d → ℝ) := inner.filter fun u => z ∈ centerBox (y u) r
  let V (z : Fin d → ℝ) := outer.filter fun u => z ∈ centerBox (y u) R
  have hR := hr.trans_le hrR
  have grow (u : ℕ) : centerBox (y u) r ⊆ centerBox (y u) R :=
    fun _ h => ⟨fun i => by linarith [h.1 i], fun i => by linarith [h.2 i]⟩
  have small (x : ℕ) (hx : x ∈ S ∩ inner) :
      (fun z => if x ∈ U z then (1 : ℝ) else 0) =
      (fun z => if z ∈ centerBox (y x) r then (1 : ℝ) else 0) := by
    funext z; simp [U, (Finset.mem_inter.mp hx).2]
  have large (x : ℕ) (hx : x ∈ outer) :
      (fun z => if x ∈ V z then (1 : ℝ) else 0) =
      (fun z => if z ∈ centerBox (y x) R then (1 : ℝ) else 0) := by
    funext z; simp [V, hx]
  obtain ⟨z, selected⟩ := select_compressed_cell volume old ha
    (show 0 < (2*r)^d by positivity) (show 0 < (2*R)^d by positivity) U V
    (fun z u hu => by
      obtain ⟨hi, hind⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨old.1 hi, grow u hind⟩)
    (fun _ => Finset.filter_subset _ _)
    (fun x hx => small x hx ▸ (centerBox_coverage (y x) hr.le).1)
    (fun x hx => large x hx ▸ (centerBox_coverage (y x) hR.le).1)
    (fun x hx => by rw [small x hx, (centerBox_coverage (y x) hr.le).2])
    (fun x hx => by rw [large x hx, (centerBox_coverage (y x) hR.le).2])
  have hpos : 0 < ((S ∩ U z).card : ℝ) :=
    lt_of_le_of_lt (by positivity) selected.2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (S ∩ U z).card by exact_mod_cast hpos)
  obtain ⟨hvi, hvz⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hv).2
  exact ⟨z, ⟨v, hvi, hvz⟩, selected⟩

/-- The padding condition transfers the enlarged test to the old enlarged
cell. The selected center lies within r of an actual old strict site. -/
lemma compress_residual_box {d : ℕ} (y : ℕ → Fin d → ℝ)
    {S sites inner outer : Finset ℕ} {a r R : ℝ}
    (old : DensityCertificate S inner outer a) (ha : 0 ≤ a)
    (ho : outer ⊆ sites) (hr : 0 < r) (hrR : r ≤ R)
    (padding : ∀ u ∈ sites, ∀ v ∈ inner,
      (∀ i, |y u i - y v i| ≤ R + r) → u ∈ outer) :
    ∃ z : Fin d → ℝ, (∃ v ∈ inner, z ∈ centerBox (y v) r) ∧
      DensityCertificate S
        (sites.filter fun u => z ∈ centerBox (y u) r)
        (sites.filter fun u => z ∈ centerBox (y u) R)
        (a * (2*r)^d / (2*R)^d) := by
  classical
  let U (z : Fin d → ℝ) := inner.filter fun u => z ∈ centerBox (y u) r
  let V (z : Fin d → ℝ) := outer.filter fun u => z ∈ centerBox (y u) R
  obtain ⟨z, ⟨v, hvi, hvz⟩, selected⟩ := select_residual_center y old ha hr hrR
  have grow (u : ℕ) : centerBox (y u) r ⊆ centerBox (y u) R :=
    fun _ h => ⟨fun i => by linarith [h.1 i], fun i => by linarith [h.2 i]⟩
  refine ⟨z, ⟨v, hvi, hvz⟩, ?_⟩
  have same : sites.filter (fun u => z ∈ centerBox (y u) R) = V z := by
    ext u
    simp only [V, Finset.mem_filter]
    constructor
    · rintro ⟨hu, huz⟩
      refine ⟨padding u hu v hvi (fun i => abs_le.mpr ⟨?_, ?_⟩), huz⟩ <;>
        linarith [huz.1 i, huz.2 i, hvz.1 i, hvz.2 i]
    · exact fun h => ⟨ho h.1, h.2⟩
  rw [same]
  constructor
  · intro u hu
    rw [← same]
    obtain ⟨hus, huz⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hus, grow u huz⟩
  · apply lt_of_lt_of_le selected.2
    exact_mod_cast Finset.card_le_card (show S ∩ U z ⊆
      S ∩ sites.filter (fun u => z ∈ centerBox (y u) r) from by
        intro u hu
        obtain ⟨hs, hi⟩ := Finset.mem_inter.mp hu
        obtain ⟨hm, hz⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_inter.mpr ⟨hs, Finset.mem_filter.mpr ⟨ho (old.1 hm), hz⟩⟩)

/-- The matrix padding condition used after reindexing a residual block.
The bound uses the absolute row sum, so it also covers sheared boxes. -/
lemma linear_box_padding {d m : ℕ} (A : Fin m → Fin d → ℝ) (offset w : Fin m → ℝ)
    (y : ℕ → Fin d → ℝ) {sites inner outer : Finset ℕ} {γ r R : ℝ}
    (inner_spec : ∀ v ∈ inner, ∀ i, |(∑ j, A i j * y v j) - offset i| ≤ w i)
    (outer_spec : ∀ u ∈ sites,
      (∀ i, |(∑ j, A i j * y u j) - offset i| ≤ (1+γ) * w i) → u ∈ outer)
    (margin : ∀ i, (∑ j, |A i j|) * (R+r) ≤ γ * w i) :
    ∀ u ∈ sites, ∀ v ∈ inner, (∀ j, |y u j - y v j| ≤ R+r) → u ∈ outer := by
  intro u hu v hv close
  apply outer_spec u hu
  intro i
  have shift : |∑ j, A i j * (y u j - y v j)| ≤ γ * w i := calc
    _ ≤ ∑ j, |A i j * (y u j - y v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * (R+r) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (close j) (abs_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := margin i
  have split : (∑ j, A i j * y u j) - offset i =
      (∑ j, A i j * (y u j - y v j)) + ((∑ j, A i j * y v j) - offset i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [split]
  exact (abs_add_le _ _).trans (by linarith [inner_spec v hv i])

/-- A root affine slice and its weighted triangular determining equations.
The spatial variable has index none. The integer slots use the indices
some j, and the ith determining polynomial may use only earlier slots. -/
structure RootSlice where
  start : ℕ
  stride : ℕ
  length : ℕ
  stride_pos : 0 < stride
  slots : ℕ
  weight : Fin slots → ℕ
  positive_weight : ∀ i, 0 < weight i
  poly : Fin slots → MvPolynomial (Option (Fin slots)) ℝ
  triangular : ∀ i j, some j ∈ (poly i).vars → j < i
  graded : ∀ i, ∀ m ∈ (poly i).support,
    (∑ j ∈ m.support, m j * j.elim 1 weight) ≤ weight i
  offset : Fin slots → ℝ
  width : Fin slots → ℝ
  width_pos : ∀ i, 0 < width i
  width_le : ∀ i, width i ≤ 1/32
  gap : ℝ
  gap_nonneg : 0 ≤ gap
  gap_le : gap ≤ 1

/-- Keep the spatial argument in the coordinates of the original interval.
Restricting an affine slice then preserves every determining polynomial. -/
def RootSlice.sites (q : RootSlice) : Finset ℕ :=
  (Finset.range q.length).image (fun u => q.start + q.stride * u)

noncomputable def RootSlice.prediction (q : RootSlice) (u : ℕ) (b : Fin q.slots → ℤ)
    (i : Fin q.slots) : ℝ :=
  MvPolynomial.eval (fun j => j.elim (u : ℝ) (fun t => (b t : ℝ))) (q.poly i) + q.offset i

def RootSlice.fits (q : RootSlice) (u : ℕ) (padding : ℝ) (b : Fin q.slots → ℤ) : Prop :=
  ∀ i, |(b i : ℝ) - q.prediction u b i| ≤ padding * q.width i

def RootSlice.test (q : RootSlice) (padding : ℝ) (u : ℕ) : Prop :=
  ∃ b, q.fits u padding b

noncomputable def RootSlice.region (q : RootSlice) (padding : ℝ) : Finset ℕ :=
  q.sites.filter (q.test padding)

def RootSlice.interval (N : ℕ) : RootSlice where
  start := 1
  stride := 1
  length := N
  stride_pos := by decide
  slots := 0
  weight := Fin.elim0
  positive_weight := fun i => Fin.elim0 i
  poly := Fin.elim0
  triangular := fun i => Fin.elim0 i
  graded := fun i => Fin.elim0 i
  offset := Fin.elim0
  width := Fin.elim0
  width_pos := fun i => Fin.elim0 i
  width_le := fun i => Fin.elim0 i
  gap := 1
  gap_nonneg := zero_le_one
  gap_le := le_rfl

lemma RootSlice.interval_region (N : ℕ) (p : ℝ) :
    (RootSlice.interval N).region p = Finset.Icc 1 N := by
  classical
  ext u
  simp only [RootSlice.region, RootSlice.sites, RootSlice.test, RootSlice.interval,
    Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Icc, one_mul]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, _⟩
    omega
  · rintro ⟨hu, hN⟩
    exact ⟨⟨u-1, by omega, by omega⟩, ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩⟩

/-- Dimensions first, then log inverse widths, each in descending weight.
An empty block has dimension and precision zero. -/
noncomputable def RootSlice.budget (q : RootSlice) (height level : ℕ) : ℝ :=
  if level < height then
    ((Finset.univ.filter fun i => q.weight i = height-level).card : ℝ)
  else
    ((Finset.univ.filter fun i => q.weight i = 2*height-level).sup
      (fun i => (log (2 / q.width i)).toNNReal) : ℝ≥0)

lemma RootSlice.interval_budget (N height i : ℕ) :
    (RootSlice.interval N).budget height i = 0 := by
  simp [RootSlice.budget, RootSlice.interval]
  intro _
  ext j
  exact Fin.elim0 j

structure RootCertificate (S : Finset ℕ) where
  slice : RootSlice
  target : ℝ
  valid : DensityCertificate S (slice.region 1) (slice.region (1 + slice.gap)) target

noncomputable def initialRoot {N : ℕ} {S : Finset ℕ} (hN : 0 < N)
    (hS : S ⊆ Finset.Icc 1 N) (hs : 0 < S.card) : RootCertificate S where
  slice := RootSlice.interval N
  target := ((S.card : ℝ) / N) / 2
  valid := by
    simpa only [RootSlice.interval_region] using interval_initial hN hS hs

/-- A short root cannot pay for even the first round. This supplies a
concrete CellRun, without any increment hypothesis, for every such input. -/
lemma cellRun_short_root {N : ℕ} {S : Finset ℕ} {η B : ℝ} {height degree : ℕ}
    (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N) (hs : 0 < S.card) (hB : 2 ≤ B)
    (short : log (N : ℝ) < B ^ degree) :
    CellRun S N ((S.card : ℝ) / N) η B height degree := by
  let q := initialRoot hN hS hs
  have hB₀ : 0 ≤ B := by linarith
  refine ⟨fun _ _ => 0, fun _ => B ^ degree, fun _ => q.target, ?_, ?_,
    fun _ => pow_nonneg hB₀ _, ?_, le_rfl, ?_, ?_⟩
  · exact fun _ _ => hB₀
  · intro i hi t ht M hM prev
    simpa using pow_nonneg (hB₀.trans hM) degree
  · exact fun _ _ _ hM _ => pow_le_pow_left₀ hB₀ hM _
  · exact fun _ => ⟨_, _, q.valid⟩
  · intro t ht available
    rw [Finset.sum_range_succ] at available
    have hc : 0 ≤ ∑ _u ∈ Finset.range t, B ^ degree :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg hB₀ _)
    linarith

/-- One prepared, admissible root can either fall below its side cutoff
or produce a new certified root. The same polynomial bound may dominate
the cutoff and the logarithmic length loss. -/
def RootIncrement {S : Finset ℕ} (good : RootCertificate S → Prop)
    (height degree : ℕ) (η B : ℝ) (q : RootCertificate S) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    (∀ M : ℝ, B ≤ M → (∀ j < 2*height, q.slice.budget height j ≤ M) →
      c ≤ M ^ degree) ∧
    (c ≤ log (q.slice.length : ℝ) → ∃ q' : RootCertificate S,
      good q' ∧ q.target * (1+η) ≤ q'.target ∧
      log (q.slice.length : ℝ) - c ≤ log (q'.slice.length : ℝ) ∧
      ∀ i < 2*height, ∀ M : ℝ, B ≤ M → (∀ j < i, q.slice.budget height j ≤ M) →
        q'.slice.budget height i ≤ q.slice.budget height i + M ^ degree)

/-- Choose successive actual root slices. If the current cutoff cannot be
paid, retain its certificate. Prefix charges cover all losses on the
chosen path and ensure that a globally affordable round cannot stall. -/
lemma cellRun_of_root_increment {N : ℕ} {S : Finset ℕ} {η B : ℝ}
    {height degree : ℕ} (hN : 0 < N) (hS : S ⊆ Finset.Icc 1 N)
    (hs : 0 < S.card) (hη : 0 < η) (hB : 2 ≤ B)
    (good : RootCertificate S → Prop) (initial : good (initialRoot hN hS hs))
    (advance : ∀ q, good q → ((S.card : ℝ) / N) / 2 ≤ q.target →
      RootIncrement good height degree η B q) :
    CellRun S N ((S.card : ℝ) / N) η B (2*height) degree := by
  classical
  let α := (S.card : ℝ) / N
  let Q := {q : RootCertificate S // good q ∧ α / 2 ≤ q.target}
  let q₀ : Q := ⟨initialRoot hN hS hs, initial, le_rfl⟩
  let side (q : Q) := log (q.val.slice.length : ℝ)
  let x (q : Q) := q.val.slice.budget height
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have one (q : Q) : ∃ (c : ℝ) (next : Q), 0 ≤ c ∧
      (∀ M : ℝ, B ≤ M → (∀ j < 2*height, x q j ≤ M) → c ≤ M ^ degree) ∧
      side q - c ≤ side next ∧
      (∀ i < 2*height, ∀ M : ℝ, B ≤ M → (∀ j < i, x q j ≤ M) →
        x next i ≤ x q i + M ^ degree) ∧
      (c ≤ side q → q.val.target * (1+η) ≤ next.val.target) := by
    obtain ⟨c, hc, bound, step⟩ := advance q.val q.property.1 q.property.2
    by_cases ready : c ≤ side q
    · obtain ⟨q', ok, gain, loss, widths⟩ := step ready
      have nonneg : 0 ≤ q.val.target := (show 0 ≤ α/2 by linarith).trans q.property.2
      have monotone : q.val.target ≤ q.val.target * (1+η) :=
        le_mul_of_one_le_right nonneg (by linarith)
      exact ⟨c, ⟨q', ok, q.property.2.trans (monotone.trans gain)⟩,
        hc, bound, loss, widths, fun _ => gain⟩
    · refine ⟨c, q, hc, bound, by linarith, ?_, fun h => (ready h).elim⟩
      intro i hi M hM _
      exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)
  choose charge next hc bounded length_loss update gain using one
  let path (t : ℕ) := next^[t] q₀
  have succ (t : ℕ) : path (t+1) = next (path t) := Function.iterate_succ_apply' _ _ _
  have account (t : ℕ) :
      log (N : ℝ) ≤ side (path t) + ∑ u ∈ Finset.range t, charge (path u) := by
    induction t with
    | zero => simp [path, side, q₀, initialRoot, RootSlice.interval]
    | succ t ih =>
      rw [Finset.sum_range_succ, succ]
      linarith [length_loss (path t)]
  refine ⟨fun t => x (path t), fun t => charge (path t), fun t => (path t).val.target,
    ?_, ?_, fun t => hc (path t), ?_, le_rfl, ?_, ?_⟩
  · intro i _
    change (RootSlice.interval N).budget height i ≤ B
    rw [RootSlice.interval_budget]
    linarith
  · intro i hi t _ M hM old
    change x (path (t+1)) i ≤ x (path t) i + M ^ degree
    rw [succ]
    exact update (path t) i hi M hM old
  · exact fun t _ => bounded (path t)
  · exact fun t => ⟨_, _, (path t).val.valid⟩
  · intro t _ afford
    rw [Finset.sum_range_succ] at afford
    change (path t).val.target * (1+η) ≤ (path (t+1)).val.target
    rw [succ]
    apply gain (path t)
    linarith [account t]

/-- It suffices to construct one analytic increment on each reachable
long root. The short-root regime is discharged directly, and the trajectory
and its arithmetic forecasts are constructed by the preceding lemmas. -/
theorem h1_of_long_root_increments
    (analytic : ∀ k : ℕ, 4 ≤ k → ∃ (height degree : ℕ) (D η : ℝ),
      0 < D ∧ 0 < η ∧ ∀ (N : ℕ) (S : Finset ℕ) (hN : 2 ≤ N)
        (hS : S ⊆ Finset.Icc 1 N), (S : Set ℕ).IsAPOfLengthFree k →
        ∀ hs : 0 < S.card, let α := (S.card : ℝ) / N
        ∀ B : ℝ, D * (2 + log (1 / α)) ≤ B → 2 ≤ B → B ^ degree ≤ log (N : ℝ) →
          ∃ good : RootCertificate S → Prop,
            good (initialRoot (by omega) hS hs) ∧
            ∀ q, good q → α / 2 ≤ q.target → RootIncrement good height degree η B q) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  apply h1_of_cell_runs
  intro k hk
  obtain ⟨height, degree, D, η, hD, hη, localStep⟩ := analytic k hk
  refine ⟨2*height, degree, D, η, hD, hη, ?_⟩
  intro N S hN hS free hs
  dsimp only
  intro B hscale hB
  by_cases ready : B ^ degree ≤ log (N : ℝ)
  · obtain ⟨good, init, step⟩ := localStep N S hN hS free hs B hscale hB ready
    exact cellRun_of_root_increment (by omega) hS hs hη hB good init step
  · exact cellRun_short_root (by omega) hS hs hB (lt_of_not_ge ready)

def RootSlice.front (q : RootSlice) (m : ℕ) : RootSlice := { q with length := m }

def RootSlice.back (q : RootSlice) (m : ℕ) : RootSlice :=
  { q with start := q.start + q.stride*m, length := q.length-m }

lemma RootSlice.split_sites (q : RootSlice) {m : ℕ} (hm : m ≤ q.length) :
    q.sites = (q.front m).sites ∪ (q.back m).sites ∧
    Disjoint (q.front m).sites (q.back m).sites := by
  have add (j : ℕ) : q.start + q.stride*m + q.stride*j = q.start + q.stride*(m+j) := by ring
  constructor
  · ext z
    simp only [sites, front, back, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i < m
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr ⟨i-m, by omega, by rw [add, Nat.add_sub_of_le (by omega : m ≤ i)]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨m+j, by omega, (add j).symm⟩
  · apply Finset.disjoint_left.mpr
    intro u h₁ h₂
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp h₂
    change q.start + q.stride*m + q.stride*j = q.start + q.stride*i at eq
    rw [add] at eq
    have := Nat.eq_of_mul_eq_mul_left q.stride_pos (Nat.add_left_cancel eq)
    have : i < m := Finset.mem_range.mp hi
    omega

lemma RootSlice.split_region (q : RootSlice) {m : ℕ} (hm : m ≤ q.length) (p : ℝ) :
    q.region p = (q.front m).region p ∪ (q.back m).region p ∧
    Disjoint ((q.front m).region p) ((q.back m).region p) := by
  obtain ⟨union, disj⟩ := q.split_sites hm
  constructor
  · change q.sites.filter (q.test p) = ((q.front m).sites.filter (q.test p)) ∪
      ((q.back m).sites.filter (q.test p))
    rw [union, Finset.filter_union]
  · exact disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma RootSlice.nested (q : RootSlice) : q.region 1 ⊆ q.region (1+q.gap) := by
  intro u hu
  obtain ⟨hu, b, hb⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_filter.mpr ⟨hu, b, fun i => (hb i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [q.gap_nonneg]) (q.width_pos i).le

/-- A concrete one-round gain, with the old slots retained. A first half
of density at most half the target and at least one third of the enlarged
mass forces a strict gain of one quarter on the complementary half. -/
lemma increment_from_sparse_half {S : Finset ℕ} (q : RootCertificate S)
    (ha : 0 ≤ q.target) (height degree : ℕ) {B : ℝ} (hB : 2 ≤ B)
    (low : let f := q.slice.front (q.slice.length/2)
      ((S ∩ f.region 1).card : ℝ) ≤ q.target/2 * (f.region (1+f.gap)).card)
    (mass : let f := q.slice.front (q.slice.length/2)
      let b := q.slice.back (q.slice.length/2)
      (b.region (1+b.gap)).card ≤ 2 * (f.region (1+f.gap)).card) :
    RootIncrement (fun _ => True) height degree (1/4) B q := by
  let m := q.slice.length / 2
  let f := q.slice.front m
  let b := q.slice.back m
  have hm : m ≤ q.slice.length := Nat.div_le_self _ _
  obtain ⟨uo, do'⟩ := q.slice.split_region hm (1+q.slice.gap)
  obtain ⟨ui, di⟩ := q.slice.split_region hm 1
  have outer_eq : ((q.slice.region (1+q.slice.gap)).card : ℝ) =
      (f.region (1+f.gap)).card + (b.region (1+b.gap)).card := by
    exact_mod_cast (uo ▸ Finset.card_union_of_disjoint do')
  have inner_eq : ((S ∩ q.slice.region 1).card : ℝ) =
      (S ∩ f.region 1).card + (S ∩ b.region 1).card := by
    rw [ui, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
    · push_cast; rfl
    · exact di.mono Finset.inter_subset_right Finset.inter_subset_right
  have balance : ((b.region (1+b.gap)).card : ℝ) ≤ 2 * (f.region (1+f.gap)).card := by
    exact_mod_cast mass
  change ((S ∩ f.region 1).card : ℝ) ≤ q.target/2 * (f.region (1+f.gap)).card at low
  have start := q.valid.2
  rw [outer_eq, inner_eq] at start
  have hscore : q.target * (1+1/4) * (b.region (1+b.gap)).card <
      ((S ∩ b.region 1).card : ℝ) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr balance)]
  refine ⟨log 2, Real.log_nonneg (by norm_num), ?_, ?_⟩
  · intro M hM _
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have hp : 1 ≤ M ^ degree := one_le_pow₀ (by linarith)
    linarith
  · intro afford
    have hlen : q.slice.length ≠ 0 := by
      rintro h
      rw [h, Nat.cast_zero, Real.log_zero] at afford
      linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
    let next : RootCertificate S := ⟨b, q.target*(1+1/4), b.nested, hscore⟩
    refine ⟨next, trivial, le_rfl, ?_, ?_⟩
    · change log (q.slice.length : ℝ) - log 2 ≤ log ((q.slice.length-m : ℕ) : ℝ)
      rw [← Real.log_div (by exact_mod_cast hlen) (by norm_num)]
      apply Real.log_le_log (by positivity)
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      exact_mod_cast (show q.slice.length ≤ (q.slice.length-m)*2 by dsimp [m]; omega)
    · intro i hi M hM _
      exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)

/-- A site has at most one padded integer marking. Later determining
equations therefore reuse exactly the same integer arguments. -/
lemma RootSlice.padded_unique (q : RootSlice) (u : ℕ) {b b' : Fin q.slots → ℤ}
    (hb : q.fits u (1+q.gap) b) (hb' : q.fits u (1+q.gap) b') : b = b' := by
  apply cell_slots_unique (fun i v => q.prediction u v i) _ _ hb hb'
  · intro i v v' prior
    apply congrArg (fun x : ℝ => x + q.offset i)
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro j hj _
    cases j with
    | none => rfl
    | some t =>
      change (v t : ℝ) = (v' t : ℝ)
      exact_mod_cast prior t (q.triangular i t hj)
  · intro i
    have h := mul_le_mul_of_nonneg_right (show 1+q.gap ≤ 2 by linarith [q.gap_le])
      (q.width_pos i).le
    linarith [q.width_le i]

abbrev RootSlice.recenter (q : RootSlice) (J : Finset (Fin q.slots))
    (shift : Fin q.slots → ℝ) (r : ℝ) (hr : 0 < r) (hsmall : r ≤ 1/32) : RootSlice :=
  { q with
    offset := fun i => q.offset i + (if i ∈ J then shift i else 0)
    width := fun i => if i ∈ J then r else q.width i
    width_pos := fun i => by split <;> first | exact hr | exact q.width_pos i
    width_le := fun i => by split <;> first | exact hsmall | exact q.width_le i }

lemma centerBox_iff {d : ℕ} {y z : Fin d → ℝ} {r : ℝ} :
    z ∈ centerBox y r ↔ ∀ i, |y i - z i| ≤ r := by
  constructor
  · intro h i
    exact abs_le.mpr ⟨by linarith [h.2 i], by linarith [h.1 i]⟩
  · intro h
    exact ⟨fun i => by linarith [(abs_le.mp (h i)).2],
      fun i => by linarith [(abs_le.mp (h i)).1]⟩

/-- Recenter any chosen block of slots in an actual certified root.
All other widths, all polynomials, and the spatial slice are preserved.
The only target discount is the padded-to-strict volume ratio. -/
lemma compressed_root_certificate {S : Finset ℕ} (q : RootSlice)
    {a : ℝ} (cert : DensityCertificate S (q.region 1) (q.region (1+q.gap)) a)
    (ha : 0 ≤ a) (J : Finset (Fin q.slots)) {r : ℝ} (hr : 0 < r)
    (hsmall : r ≤ 1/32) (room : ∀ i ∈ J, r + (1+q.gap)*r ≤ q.gap*q.width i) :
    ∃ shift : Fin q.slots → ℝ, let out := q.recenter J shift r hr hsmall
      DensityCertificate S (out.region 1) (out.region (1+out.gap))
        (a / (1+q.gap)^J.card) := by
  classical
  let P := 1+q.gap
  have hP : 1 ≤ P := by dsimp [P]; linarith [q.gap_nonneg]
  let mark (u : ℕ) : Fin q.slots → ℤ :=
    if h : q.test P u then Classical.choose h else 0
  have padded (u : ℕ) (hu : q.test P u) : q.fits u P (mark u) := by
    simpa only [mark, dif_pos hu] using Classical.choose_spec hu
  have strict (u : ℕ) (hu : u ∈ q.region 1) : q.fits u 1 (mark u) := by
    obtain ⟨_, b, hb⟩ := Finset.mem_filter.mp hu
    have hp : q.fits u P b := fun i =>
      (hb i).trans (mul_le_mul_of_nonneg_right hP (q.width_pos i).le)
    exact q.padded_unique u hp (padded u ⟨b,hp⟩) ▸ hb
  let e := Fintype.equivFin {i // i ∈ J}
  let res (u : ℕ) (i : Fin q.slots) := (mark u i : ℝ) - q.prediction u (mark u) i
  let y (u : ℕ) (j : Fin (Fintype.card {i // i ∈ J})) := res u (e.symm j).val
  have hrR : r ≤ P*r := le_mul_of_one_le_left hr.le hP
  obtain ⟨z, ⟨v, hv, hzv⟩, picked⟩ := select_residual_center y cert ha hr hrR
  let shift (i : Fin q.slots) := if h : i ∈ J then z (e ⟨i,h⟩) else 0
  let out := q.recenter J shift r hr hsmall
  have newPred (u : ℕ) (b : Fin q.slots → ℤ) (i : Fin q.slots) :
      out.prediction u b i = q.prediction u b i + (if i ∈ J then shift i else 0) := by
    simp only [out, RootSlice.recenter, RootSlice.prediction, add_assoc]
  have box {u : ℕ} {w : ℝ} :
      z ∈ centerBox (y u) w ↔ ∀ i ∈ J, |res u i - shift i| ≤ w := by
    rw [centerBox_iff]
    constructor
    · intro h i hi
      simpa [y, shift, e, hi] using h (e ⟨i,hi⟩)
    · intro h j
      simpa [y, shift, (e.symm j).property] using h (e.symm j).val (e.symm j).property
  have shift_bound (i : Fin q.slots) (hi : i ∈ J) : |shift i| ≤ q.width i + r := by
    have h₁ := strict v hv i
    change |res v i| ≤ 1 * q.width i at h₁
    have h₂ := box.mp hzv i hi
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2],
      by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]⟩
  let U := (q.region 1).filter (fun u => z ∈ centerBox (y u) r)
  let V := (q.region P).filter (fun u => z ∈ centerBox (y u) (P*r))
  have lower : U ⊆ out.region 1 := by
    intro u hu
    obtain ⟨hu, huz⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, mark u, ?_⟩
    intro i
    rw [newPred u (mark u) i]
    by_cases hi : i ∈ J
    · simpa [out, RootSlice.recenter, hi, res, sub_sub] using box.mp huz i hi
    · simpa [out, RootSlice.recenter, hi] using strict u hu i
  have upper : out.region P ⊆ V := by
    intro u hu
    obtain ⟨site, b, hb⟩ := Finset.mem_filter.mp hu
    have fit : q.fits u P b := by
      intro i
      have h := hb i
      rw [newPred u b i] at h
      by_cases hi : i ∈ J
      · have h' : |(b i : ℝ) - q.prediction u b i - shift i| ≤ P*r := by
          simpa [out, RootSlice.recenter, hi, sub_sub] using h
        have bound := shift_bound i hi
        have needed := room i hi
        change |(b i : ℝ) - q.prediction u b i| ≤ (1+q.gap)*q.width i
        change r + P*r ≤ q.gap*q.width i at needed
        apply abs_le.mpr
        constructor <;> linarith [(abs_le.mp h').1, (abs_le.mp h').2,
          (abs_le.mp bound).1, (abs_le.mp bound).2]
      · simpa [out, RootSlice.recenter, hi] using h
    have eq := q.padded_unique u fit (padded u ⟨b,fit⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨site,b,fit⟩, box.mpr ?_⟩
    intro i hi
    have h := hb i
    rw [newPred u b i] at h
    simpa [out, RootSlice.recenter, hi, res, ← eq, sub_sub] using h
  have hratio : a * (2*r)^(Fintype.card {i // i ∈ J}) /
      (2*(P*r))^(Fintype.card {i // i ∈ J}) = a / P^J.card := by
    rw [show 2*(P*r) = (2*r)*P by ring, mul_pow]
    simp only [Fintype.card_coe]
    have hPr : P ≠ 0 := by linarith
    field_simp
    simp only [mul_pow]
    ring
  rw [hratio] at picked
  refine ⟨shift, out.nested, ?_⟩
  have positive : 0 ≤ a/P^J.card := div_nonneg ha (pow_nonneg (by linarith) _)
  calc
    a/P^J.card * ((out.region P).card : ℝ) ≤ a/P^J.card * (V.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card upper) positive
    _ < ((S ∩ U).card : ℝ) := picked.2
    _ ≤ ((S ∩ out.region 1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl lower)

/-- Choose the largest common radius prescribed by the minimum width up
to the fixed factor four. The exact additional log precision is independent
of the incoming log precision at this weight. -/
lemma compress_weight {S : Finset ℕ} (q : RootCertificate S) (ha : 0 ≤ q.target)
    (J : Finset (Fin q.slice.slots)) (hJ : J.Nonempty) (hg : 0 < q.slice.gap) :
    ∃ i ∈ J, ∃ (r : ℝ) (hr : 0 < r) (hsmall : r ≤ 1/32) (shift : Fin q.slice.slots → ℝ),
      (∀ j ∈ J, q.slice.width i ≤ q.slice.width j) ∧
      log (2/r) = log (2/q.slice.width i) + log (4/q.slice.gap) ∧
      let out := q.slice.recenter J shift r hr hsmall
      DensityCertificate S (out.region 1) (out.region (1+out.gap))
        (q.target / (1+q.slice.gap)^J.card) := by
  obtain ⟨i, hi, minimal⟩ := Finset.exists_min_image J q.slice.width hJ
  let r := q.slice.gap * q.slice.width i / 4
  have wi := q.slice.width_pos i
  have hr : 0 < r := by dsimp [r]; positivity
  have hgw := mul_le_mul_of_nonneg_right q.slice.gap_le wi.le
  have hsmall : r ≤ 1/32 := by dsimp [r]; linarith [q.slice.width_le i]
  have room (j : Fin q.slice.slots) (hj : j ∈ J) :
      r + (1+q.slice.gap)*r ≤ q.slice.gap*q.slice.width j := by
    have h := mul_le_mul_of_nonneg_right (show 1+q.slice.gap ≤ 2 by linarith [q.slice.gap_le]) hr.le
    have h' := mul_le_mul_of_nonneg_left (minimal j hj) hg.le
    change q.slice.gap * q.slice.width i / 4 + _ ≤ _
    dsimp [r] at h ⊢
    linarith [mul_pos hg wi]
  obtain ⟨shift,hcert⟩ := compressed_root_certificate q.slice q.valid ha J hr hsmall room
  refine ⟨i, hi, r, hr, hsmall, shift, minimal, ?_, hcert⟩
  have eq : 2/r = (2/q.slice.width i)*(4/q.slice.gap) := by
    dsimp [r]
    field_simp
  rw [eq, Real.log_mul (by positivity) (by positivity)]

/-- Each complete block of k successive sites on an affine root has a
hole. This only uses AP-freeness of the actual input and positive stride. -/
lemma root_hole_count {k : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (free : (S : Set ℕ).IsAPOfLengthFree k) (q : RootSlice) :
    (S ∩ q.sites).card + q.length / k ≤ q.length := by
  classical
  let pos (n : ℕ) := q.start + q.stride*n
  have pinj : Function.Injective pos := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left q.stride_pos (Nat.add_left_cancel h)
  let hit := (Finset.range q.length).filter fun n => pos n ∈ S
  have count : (S ∩ q.sites).card = hit.card := by
    have same : S ∩ q.sites = hit.image pos := by
      ext z
      constructor
      · intro hz
        obtain ⟨hs, hp⟩ := Finset.mem_inter.mp hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn,hs⟩, rfl⟩
      · intro hz
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hn, hs⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_inter.mpr ⟨hs, Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩
    rw [same, Finset.card_image_of_injective _ pinj]
  have hole (j : ℕ) : ∃ i < k, pos (j*k+i) ∉ S := by
    by_contra! all
    let loc (i : ℕ) := pos (j*k+i)
    let AP := (Finset.range k).image loc
    have inj : Function.Injective loc := fun _ _ h => Nat.add_left_cancel (pinj h)
    have card : AP.card = k := by simp [AP, Finset.card_image_of_injective _ inj]
    have inside : (AP : Set ℕ) ⊆ S := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      exact all i (Finset.mem_range.mp hi)
    have formula (n : ℕ) : loc n = pos (j*k) + n • q.stride := by
      simp [loc, pos, Nat.mul_add, Nat.mul_comm, Nat.add_assoc]
    have eq : (AP : Set ℕ) = {pos (j*k) + n • q.stride | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext u
      simp [AP, formula]
    exact (show (1 : ℕ∞) < k by exact_mod_cast hk).not_ge
      (free _ inside ⟨pos (j*k), q.stride, by simp [card], eq⟩)
  let miss := Finset.range q.length \ hit
  have hk₀ : 0 < k := by omega
  have cover : Finset.range (q.length/k) ⊆ miss.image (fun n => n/k) := by
    intro j hj
    obtain ⟨i, hi, absent⟩ := hole j
    have hj' := Finset.mem_range.mp hj
    have hb := (Nat.le_div_iff_mul_le hk₀).mp (show j+1 ≤ q.length/k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hb
    refine Finset.mem_image.mpr ⟨j*k+i, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),
      fun h => absent (Finset.mem_filter.mp h).2⟩, ?_⟩
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk₀, Nat.div_eq_of_lt hi, Nat.zero_add]
  have holes := (Finset.card_le_card cover).trans Finset.card_image_le
  have hit_sub : hit ⊆ Finset.range q.length := Finset.filter_subset _ _
  have all := Finset.card_sdiff_add_card_eq_card hit_sub
  rw [count]
  simp only [Finset.card_range] at holes all
  change q.length/k ≤ (Finset.range q.length \ hit).card at holes
  omega

/-- In the high-density terminal case the initial interval has length
less than k. This constructs the entire CellRun for every k in that case. -/
lemma cellRun_dense_terminal {k N : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (free : (S : Set ℕ).IsAPOfLengthFree k) (hS : S ⊆ Finset.Icc 1 N)
    (hs : 0 < S.card) (hN : 0 < N) (dense : 2*k*(N-S.card) < N)
    {B η : ℝ} (hB : 2 ≤ B) (bk : (k : ℝ) ≤ B) (height : ℕ) :
    CellRun S N ((S.card : ℝ)/N) η B height 1 := by
  have sites : (RootSlice.interval N).sites = Finset.Icc 1 N := by
    rw [← RootSlice.interval_region N 1]
    apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
    intro u hu
    exact Finset.mem_filter.mpr ⟨hu, Fin.elim0, fun i => Fin.elim0 i⟩
  have cap := root_hole_count hk free (RootSlice.interval N)
  rw [sites, Finset.inter_eq_left.mpr hS] at cap
  change S.card + N/k ≤ N at cap
  have small : N < k := by
    by_contra! large
    have hk₀ : 0 < k := by omega
    have quot : 1 ≤ N/k := (Nat.le_div_iff_mul_le hk₀).mpr (by simpa using large)
    have hmul : k ≤ k*(N/k) := by simpa using Nat.mul_le_mul_left k quot
    have rem := Nat.mod_lt N hk₀
    have division := Nat.mod_add_div N k
    have gaps := Nat.mul_le_mul_left (2*k) (show N/k ≤ N-S.card by omega)
    rw [Nat.mul_assoc] at gaps
    omega
  apply cellRun_short_root hN hS hs hB
  rw [pow_one]
  have h := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) by exact_mod_cast hN)
  have hn : (N : ℝ) < k := by exact_mod_cast small
  linarith

/-- Charge common-width compression only at the selected weight. Every
dimension level and every other width level keeps its original budget. -/
lemma recenter_budget {q : RootSlice} {J : Finset (Fin q.slots)} {weight : ℕ}
    (same_weight : ∀ i ∈ J, q.weight i = weight) {i₀ : Fin q.slots} (hi₀ : i₀ ∈ J)
    {r loss : ℝ} (hr : 0 < r) (hs : r ≤ 1/32) (hloss : 0 ≤ loss)
    (precision : log (2/r) ≤ log (2/q.width i₀) + loss)
    (shift : Fin q.slots → ℝ) (height t : ℕ) :
    (q.recenter J shift r hr hs).budget height t ≤ q.budget height t +
      (if height ≤ t ∧ 2*height-t = weight then loss else 0) := by
  classical
  by_cases dim : t < height
  · simp [RootSlice.budget, RootSlice.recenter, dim, Nat.not_le.mpr dim]
  have width_level : height ≤ t := Nat.le_of_not_lt dim
  let W := (Finset.univ.filter fun i => q.weight i = 2*height-t).sup
    (fun i => (log (2/q.width i)).toNNReal)
  let extra := if 2*height-t = weight then loss else 0
  have he : 0 ≤ extra := by dsimp [extra]; split <;> positivity
  have member (j : Fin q.slots) (hj : q.weight j = 2*height-t) :
      (log (2/q.width j)).toNNReal ≤ W :=
    Finset.le_sup (f := fun i => (log (2/q.width i)).toNNReal) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  have upper : (Finset.univ.filter fun i => q.weight i = 2*height-t).sup
      (fun i => (log (2 / (if i ∈ J then r else q.width i))).toNNReal) ≤ W + extra.toNNReal := by
    apply Finset.sup_le
    intro j hj
    have hw := (Finset.mem_filter.mp hj).2
    by_cases inc : j ∈ J
    · have eq : 2*height-t = weight := hw.symm.trans (same_weight j inc)
      simp only [if_pos inc]
      apply Real.toNNReal_le_iff_le_coe.mpr
      have prev := member i₀ ((same_weight i₀ hi₀).trans eq.symm)
      have bound : log (2/q.width i₀) ≤ (W : ℝ) :=
        (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr prev)
      rw [NNReal.coe_add, Real.coe_toNNReal _ he]
      simpa [extra,eq] using (precision.trans (add_le_add bound (le_refl loss)))
    · simp only [if_neg inc]
      exact (member j hw).trans (le_add_of_nonneg_right (show 0 ≤ extra.toNNReal from bot_le))
  have realUpper := NNReal.coe_le_coe.mpr upper
  simpa [RootSlice.budget, RootSlice.recenter, dim, width_level, W,
    NNReal.coe_add, Real.coe_toNNReal _ he, extra] using realUpper

/-- Iteration of a normalized one-layer comparison from Proposition 6.2.
The loss depends on the threshold and the depth, independently of the strict surplus. -/
lemma iterate_mass_comparison (D : ℕ) (x : ℕ → ℝ) {a e b : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (he' : e ≤ 1) (hb : 0 ≤ b)
    (start : a-b ≤ x 0)
    (step : ∀ j < D, (1-e)*x j-e*a ≤ x (j+1)) :
    a-b-2*(D:ℝ)*e*a ≤ x D := by
  have bound (j : ℕ) (hj : j ≤ D) : a-b-2*(j:ℝ)*e*a ≤ x j := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have prev := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr he')
      have extra : 0 ≤ e*(b+2*(j:ℝ)*e*a) := by positivity
      push_cast
      nlinarith only [prev, step j (by omega), extra]
  exact bound D le_rfl

/-- The two normalized mass comparisons in Proposition 6.2 run in opposite
directions. Stopped paths are included with zero input. -/
lemma terminal_mean_of_layer_comparisons (D : ℕ) (s t : ℕ → ℝ) {a e : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (he' : e ≤ 1)
    (strict : a*t 0 ≤ s 0) (survival : 1-e ≤ t D)
    (input : ∀ j < D, (1-e)*s j-e*a ≤ s (j+1))
    (outer : ∀ j < D, (1-e)*t (j+1)-e ≤ t j) :
    (1-(1+4*(D:ℝ))*e)*a ≤ s D := by
  have backward (j : ℕ) (hj : j < D) :
      (1-e)*t (D-j)-e*1 ≤ t (D-(j+1)) := by
    have idx : D-j = D-(j+1)+1 := by omega
    rw [idx, mul_one]
    exact outer _ (by omega)
  have base := iterate_mass_comparison D (fun j => t (D-j)) zero_le_one he he' he
    (by simpa using survival) backward
  simp only [Nat.sub_self, mul_one] at base
  let b := (1+2*(D:ℝ))*e*a
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have initial : a-b ≤ s 0 := by
    dsimp [b]
    nlinarith only [mul_le_mul_of_nonneg_left base ha, strict]
  have finalMass := iterate_mass_comparison D s ha he he' hb initial input
  dsimp [b] at finalMass
  linarith only [show (1-(1+4*(D:ℝ))*e)*a = a-(1+2*(D:ℝ))*e*a-2*(D:ℝ)*e*a by ring, finalMass]

/-- A lower bound on the unconditioned terminal mean gives productive paths
of positive probability, with no division by the incoming certificate surplus. -/
lemma productive_path_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y) (hI : Integrable Y μ)
    {a η : ℝ} (ha : 0 ≤ a) (hη : 2*η ≤ 1) (cap : ∀ z, Y z ≤ 1)
    (mean : (1-η)*a ≤ ∫ z, Y z ∂μ) :
    η*a ≤ μ.real {z | (1-2*η)*a ≤ Y z} := by
  classical
  let b := (1-2*η)*a
  let P := {z | b ≤ Y z}
  have hP : MeasurableSet P := measurableSet_le measurable_const hY
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hη) ha
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hP
  have bound (z : Ω) : Y z ≤ b + P.indicator (fun _ => (1:ℝ)) z := by
    by_cases hz : z ∈ P
    · rw [Set.indicator_of_mem hz]
      linarith [cap z]
    · rw [Set.indicator_of_notMem hz, add_zero]
      exact le_of_lt (lt_of_not_ge hz)
  have est := integral_mono hI ((integrable_const b).add hi) bound
  change (∫ z, Y z ∂μ) ≤ ∫ z, b + P.indicator (fun _ => (1:ℝ)) z ∂μ at est
  rw [integral_add (integrable_const b) hi, integral_const, integral_indicator_const _ hP] at est
  simp at est
  change η*a ≤ μ.real P
  dsimp [b] at est
  linarith

/-- The mask may be arbitrary. Injectivity is needed only on the surviving
box, so the statement applies to rectangular charts of any dimension. -/
lemma masked_affine_apFree {X Z : Type*} [AddCommMonoid X] [AddCommMonoid Z]
    {A : Set Z} {k : ℕ∞} (free : A.IsAPOfLengthFree k) (L : X →+ Z) (c : Z)
    {box mask : Set X} (inj : Set.InjOn (fun x => c+L x) box)
    (inside : mask ⊆ box) (input : ∀ x ∈ mask, c+L x ∈ A) :
    mask.IsAPOfLengthFree k := by
  intro t ht prog
  obtain ⟨u,v,hcard,hpoints⟩ := prog
  let f (x : X) := c+L x
  have it : Set.InjOn f t := inj.mono (ht.trans inside)
  apply free (f '' t) (by rintro _ ⟨x,hx,rfl⟩; exact input x (ht hx))
  refine ⟨f u, L v, (it.encard_image).trans hcard, ?_⟩
  rw [hpoints]
  ext z
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
    exact ⟨j,hj,by simp [f, add_assoc]⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨_,⟨j,hj,rfl⟩,by simp [f,add_assoc]⟩

/-- Restrict the spatial index to one residue class, retaining every old determining equation. -/
def RootSlice.residue (q : RootSlice) {p : ℕ} (hp : 0 < p) (r : Fin p) : RootSlice :=
  { q with
    start := q.start + q.stride*r
    stride := q.stride*p
    stride_pos := Nat.mul_pos q.stride_pos hp
    length := (q.length + p - 1 - r.val)/p }

def RootSlice.classIndex (q : RootSlice) {p : ℕ} (hp : 0 < p) (u : ℕ) : Fin p :=
  ⟨((u-q.start)/q.stride)%p, Nat.mod_lt _ hp⟩

lemma RootSlice.residue_index_bound (q : RootSlice) {p : ℕ} (hp : 0 < p) (r : Fin p)
    (j : ℕ) : j < (q.residue hp r).length ↔ r.val+p*j < q.length := by
  change j+1 ≤ (q.length+p-1-r.val)/p ↔ _
  rw [Nat.le_div_iff_mul_le hp, Nat.add_mul, one_mul, Nat.mul_comm j p]
  have hr := r.isLt
  omega

lemma RootSlice.residue_region (q : RootSlice) {p : ℕ} (hp : 0 < p) (r : Fin p) (w : ℝ) :
    (q.residue hp r).region w = (q.region w).filter (fun u => q.classIndex hp u = r) := by
  classical
  ext u
  simp only [RootSlice.region, Finset.mem_filter, RootSlice.sites, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, fits⟩
    have eq : (q.residue hp r).start + (q.residue hp r).stride*j =
        q.start+q.stride*(r.val+p*j) := by dsimp [RootSlice.residue]; ring
    refine ⟨⟨⟨r.val+p*j, (q.residue_index_bound hp r j).mp hj, eq.symm⟩, fits⟩, ?_⟩
    apply Fin.ext
    simp [eq, RootSlice.classIndex, q.stride_pos,
      Nat.mod_eq_of_lt r.isLt, Nat.mul_comm p j]
  · rintro ⟨⟨⟨j, hj, rfl⟩, fits⟩, residue⟩
    have hr : j%p = r.val := by
      simpa [RootSlice.classIndex, q.stride_pos] using congrArg Fin.val residue
    have dec : r.val+p*(j/p) = j := hr ▸ Nat.mod_add_div j p
    refine ⟨⟨j/p, (q.residue_index_bound hp r _).mpr (by rw [dec]; exact hj), ?_⟩, fits⟩
    change q.start+q.stride*r.val+q.stride*p*(j/p) = q.start+q.stride*j
    calc
      _ = q.start+q.stride*(r.val+p*(j/p)) := by ring
      _ = _ := by rw [dec]

/-- Decompose the signed root score exactly along the fibres of a periodic patch. -/
lemma sum_class_scores {p : ℕ} (t : Finset ℕ) (c : ℕ → Fin p) (K : Fin p → ℝ) :
    ∑ r, K r * ((t.filter (fun u => c u = r)).card : ℝ) = ∑ u ∈ t, K (c u) := by
  classical
  calc
    _ = ∑ r, ∑ u ∈ t, if c u = r then K r else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = _ := by rw [Finset.sum_comm]; simp

/-- A nonnegative periodic test with a positive signed score gives a density
increment on an actual residue slice. The common period pays only spatial
cost, and all old weights and widths are preserved. -/
lemma increment_from_periodic_score {S : Finset ℕ} (q : RootCertificate S)
    {p : ℕ} (hp : 0 < p) (K : Fin p → ℝ) (hK : ∀ r, 0 ≤ K r)
    (height degree : ℕ) {η B : ℝ} (hB : 0 ≤ B)
    (cost : log (2*(p:ℝ)) ≤ B^degree)
    (score : q.target*(1+η) * (∑ u ∈ q.slice.region (1+q.slice.gap),
        K (q.slice.classIndex hp u)) <
      ∑ u ∈ S ∩ q.slice.region 1, K (q.slice.classIndex hp u)) :
    ∀ good : RootSlice → Prop, (∀ r : Fin p, good (q.slice.residue hp r)) →
      RootIncrement (fun u => good u.slice) height degree η B q := by
  classical
  intro good closed
  let a := q.target*(1+η)
  have hpr : (1:ℝ) ≤ p := by exact_mod_cast hp
  have cp : 0 < log (2*(p:ℝ)) := Real.log_pos (by linarith)
  refine ⟨_, cp.le, fun M hM _ => cost.trans (pow_le_pow_left₀ hB hM _), ?_⟩
  intro afford
  have hL : 0 < q.slice.length := by
    by_contra! h
    rw [show q.slice.length = 0 by omega, Nat.cast_zero, Real.log_zero] at afford
    linarith
  have large : 2*p ≤ q.slice.length := by
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by exact_mod_cast hL)).mp afford
  have partition (r : Fin p) :
      (S ∩ q.slice.region 1).filter (fun u => q.slice.classIndex hp u = r) =
      S ∩ (q.slice.residue hp r).region 1 := by
    rw [q.slice.residue_region hp r]
    ext u
    simp [and_assoc]
  have chosen : ∃ r : Fin p, a*((q.slice.residue hp r).region (1+q.slice.gap)).card <
      ((S ∩ (q.slice.residue hp r).region 1).card : ℝ) := by
    by_contra! fail
    have sumle := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
      mul_le_mul_of_nonneg_left (fail r) (hK r))
    have rearrange (r : Fin p) : K r * (a * (((q.slice.residue hp r).region (1+q.slice.gap)).card:ℝ)) =
        a * (K r * (((q.slice.residue hp r).region (1+q.slice.gap)).card:ℝ)) := by ring
    simp_rw [rearrange, ← partition, q.slice.residue_region hp _ (1+q.slice.gap)] at sumle
    rw [← Finset.mul_sum, sum_class_scores, sum_class_scores] at sumle
    exact score.not_ge sumle
  obtain ⟨r, hr⟩ := chosen
  let b := q.slice.residue hp r
  let next : RootCertificate S := ⟨b,a,b.nested,hr⟩
  refine ⟨next,closed r,le_rfl,?_,?_⟩
  · change log (q.slice.length : ℝ)-log (2*(p:ℝ)) ≤ log (b.length : ℝ)
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    have room : q.slice.length/p ≤ b.length := by
      apply Nat.div_le_div_right
      have := r.isLt
      omega
    have one : 1 ≤ q.slice.length/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    have rem := Nat.mod_lt q.slice.length hp
    have decomp := Nat.mod_add_div q.slice.length p
    have times := Nat.mul_le_mul_left p room
    have base := Nat.mul_le_mul_left p one
    have natural : q.slice.length ≤ b.length*(2*p) := by nlinarith only [rem,decomp,times,base]
    exact_mod_cast natural
  · intro i hi M hM _
    exact le_add_of_nonneg_right (pow_nonneg (hB.trans hM) _)

/-- A bounded-period test has positive signed score at the proposed higher
target, with its full spatial cost affordable in the round. -/
def HasPeriodicGain {S : Finset ℕ} (q : RootCertificate S) (degree : ℕ) (η B : ℝ) : Prop :=
  ∃ (p : ℕ) (hp : 0 < p) (K : Fin p → ℝ), (∀ r, 0 ≤ K r) ∧
    log (2*(p:ℝ)) ≤ B^degree ∧
    q.target*(1+η) * (∑ u ∈ q.slice.region (1+q.slice.gap), K (q.slice.classIndex hp u)) <
      ∑ u ∈ S ∩ q.slice.region 1, K (q.slice.classIndex hp u)

/-- The long-root obligation after using every affordable periodic return.
The remaining source must treat constrained roots without such a return. -/
theorem h1_of_no_periodic_gain_case
    (source : ∀ k : ℕ, 4 ≤ k → ∃ (height degree : ℕ) (D η : ℝ),
      0 < D ∧ 0 < η ∧ ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N →
        S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
        0 < S.card → let α := (S.card : ℝ) / N
        ∀ B : ℝ, D * (2 + log (1 / α)) ≤ B → 2 ≤ B → B ^ degree ≤ log (N : ℝ) →
          ∃ good : RootSlice → Prop, good (RootSlice.interval N) ∧
            (∀ b, good b → ∀ (p : ℕ) (hp : 0 < p) (r : Fin p), good (b.residue hp r)) ∧
            ∀ q : RootCertificate S, good q.slice → α/2 ≤ q.target →
              ¬HasPeriodicGain q degree η B →
                RootIncrement (fun u => good u.slice) height degree η B q) :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  apply h1_of_long_root_increments
  intro k hk
  obtain ⟨height,degree,D,η,hD,hη,build⟩ := source k hk
  refine ⟨height,degree,D,η,hD,hη,?_⟩
  intro N S hN hS free hs
  dsimp only
  intro B hscale hB hlong
  obtain ⟨good,hinit,hres,hrest⟩ := build N S hN hS free hs B hscale hB hlong
  refine ⟨fun q => good q.slice,hinit,?_⟩
  intro q hq ha
  by_cases found : HasPeriodicGain q degree η B
  · obtain ⟨p,hp,K,hK,cost,score⟩ := found
    exact increment_from_periodic_score q hp K hK height degree (by linarith)
      cost score good (hres q.slice hq p hp)
  · exact hrest q hq ha found

/-- Shrinking the common padding keeps the entire strict set and decreases
the enlarged set, including when some old slots lie on the boundary. -/
def RootSlice.withGap (q : RootSlice) (g : ℝ) (hg : 0 ≤ g) (hsmall : g ≤ q.gap) :
    RootSlice := { q with gap := g, gap_nonneg := hg, gap_le := hsmall.trans q.gap_le }

lemma RootSlice.region_mono (q : RootSlice) {v w : ℝ} (h : v ≤ w) :
    q.region v ⊆ q.region w := by
  classical
  intro u hu
  obtain ⟨hs, b, fits⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨hs, b, fun j =>
    (fits j).trans (mul_le_mul_of_nonneg_right h (q.width_pos j).le)⟩

def RootCertificate.withGap {S : Finset ℕ} (q : RootCertificate S) (ha : 0 ≤ q.target)
    (g : ℝ) (hg : 0 ≤ g) (hs : g ≤ q.slice.gap) : RootCertificate S where
  slice := q.slice.withGap g hg hs
  target := q.target
  valid := by
    refine ⟨(q.slice.withGap g hg hs).nested, ?_⟩
    have sub := q.slice.region_mono (add_le_add_right hs 1)
    have bound : ((q.slice.region (1+g)).card : ℝ) ≤ (q.slice.region (1+q.slice.gap)).card :=
      by exact_mod_cast Finset.card_le_card sub
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound ha) q.valid.2

/-- Reciprocal coverage loss for m fresh or recentered scalar coordinates. -/
lemma coverage_discount (m : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    (1+g)^m*(1-(m:ℝ)*g) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have err : (1+g)*(1-((m:ℝ)+1)*g) ≤ 1-(m:ℝ)*g := by
      nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) (sq_nonneg g)]
    calc
      _ = (1+g)^m*((1+g)*(1-((m:ℝ)+1)*g)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left err (by positivity)
      _ ≤ _ := ih

/-- Section 10.4. For a positive returned gain, choose padding before recentering
so the price of the whole block consumes at most half that gain. -/
lemma compress_returned_gain {S : Finset ℕ} (q : RootCertificate S) {a ξ : ℝ}
    (ha : 0 ≤ a) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (returned : a*(1+ξ) ≤ q.target)
    (J : Finset (Fin q.slice.slots)) (hJ : J.Nonempty) (hgap : 0 < q.slice.gap) :
    let g := min q.slice.gap (ξ/(4*((J.card:ℝ)+1)))
    ∃ (hg : 0 < g) (hs : g ≤ q.slice.gap) (i : Fin q.slice.slots), i ∈ J ∧
      ∃ (r : ℝ) (hr : 0 < r) (hsmall : r ≤ 1/32) (shift : Fin q.slice.slots → ℝ),
        log (2/r) = log (2/q.slice.width i) + log (4/g) ∧
        let out := (q.slice.withGap g hg.le hs).recenter J shift r hr hsmall
        DensityCertificate S (out.region 1) (out.region (1+out.gap)) (a*(1+ξ/2)) := by
  dsimp only
  let m : ℝ := J.card
  let g := min q.slice.gap (ξ/(4*(m+1)))
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have denom : 0 < 4*(m+1) := by positivity
  have hg : 0 < g := lt_min hgap (div_pos hξ denom)
  have hs : g ≤ q.slice.gap := min_le_left _ _
  have scale := (le_div_iff₀ denom).mp (show g ≤ ξ/(4*(m+1)) from min_le_right _ _)
  have mg : m*g ≤ ξ/4 := by linarith [show g*(4*(m+1)) = 4*(m*g)+4*g by ring]
  have remain : 0 ≤ 1-m*g := by linarith
  have price := coverage_discount J.card hg.le
  change (1+g)^J.card*(1-m*g) ≤ 1 at price
  have gain : 1+ξ/2 ≤ (1+ξ)*(1-m*g) := by
    nlinarith [mul_le_mul_of_nonneg_left mg (show 0 ≤ 1+ξ by linarith),
      mul_nonneg hξ.le (sub_nonneg.mpr hξ')]
  have hqt : 0 ≤ q.target := (mul_nonneg ha (by linarith)).trans returned
  let old := q.withGap hqt g hg.le hs
  obtain ⟨i,hi,r,hr,small,shift,_,width,cert⟩ := compress_weight old hqt J hJ hg
  refine ⟨hg,hs,i,hi,r,hr,small,shift,width,cert.1,?_⟩
  have disc : a*(1+ξ/2) ≤ q.target/(1+g)^J.card := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (a*((1+ξ)*(1-m*g)))*(1+g)^J.card :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gain ha) (by positivity)
      _ = (a*(1+ξ))*((1+g)^J.card*(1-m*g)) := by ring
      _ ≤ (a*(1+ξ))*1 := mul_le_mul_of_nonneg_left price (by positivity)
      _ ≤ q.target := by simpa using returned
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right disc (Nat.cast_nonneg _)) cert.2

/-- An integer polynomial divided by p defines a periodic phase on integer
spatial indices. Its degree and coefficients do not affect the period. -/
lemma rational_phase_residue (P : Polynomial ℤ) (F : ℝ → ℝ)
    (per : Function.Periodic F 1) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    F (((P.eval (n : ℤ) : ℤ) : ℝ) / p) = F (((P.eval ((n%p : ℕ) : ℤ) : ℤ) : ℝ) / p) := by
  let r : ℤ := (n%p : ℕ)
  have modEq : r ≡ (n:ℤ) [ZMOD (p:ℤ)] := by
    simpa [r, Int.natCast_mod] using Int.mod_modEq (n:ℤ) (p:ℤ)
  obtain ⟨z,hz⟩ := modEq.dvd.trans (Polynomial.sub_dvd_eval_sub (n:ℤ) r P)
  have diff : ((P.eval (n:ℤ) : ℤ) : ℝ) - ((P.eval r : ℤ) : ℝ) = (p:ℝ)*(z:ℝ) := by exact_mod_cast hz
  have hp' : (p:ℝ) ≠ 0 := by positivity
  have split : ((P.eval (n:ℤ) : ℤ) : ℝ)/p = ((P.eval r : ℤ) : ℝ)/p + (z:ℝ)*1 := by
    field_simp
    nlinarith only [diff]
  rw [split]
  exact per.int_mul z _

/-- If a positive returned score is approximated on all strict and enlarged
sites by a common rational polynomial phase, its surplus pays the two
approximation errors. This produces the bounded-period case on the marked root. -/
lemma gain_of_rational_phase_approximation {S : Finset ℕ} (q : RootCertificate S)
    (P : Polynomial ℤ) (F : ℝ → ℝ) (per : Function.Periodic F 1) (hF : ∀ x, 0 ≤ F x)
    {p : ℕ} (hp : 0 < p) {η B e : ℝ} (degree : ℕ) (ht : 0 ≤ q.target*(1+η))
    (cost : log (2*(p:ℝ)) ≤ B^degree) (W : ℕ → ℝ)
    (approx : ∀ u ∈ q.slice.region (1+q.slice.gap),
      |W u - F (((P.eval (((u-q.slice.start)/q.slice.stride : ℕ) : ℤ) : ℤ) : ℝ)/p)| ≤ e)
    (score : let a := q.target*(1+η)
      let U := S ∩ q.slice.region 1
      let V := q.slice.region (1+q.slice.gap)
      a * (∑ u ∈ V, W u) + e*((U.card:ℝ)+a*V.card) < ∑ u ∈ U, W u) :
    HasPeriodicGain q degree η B := by
  classical
  let U := S ∩ q.slice.region 1
  let V := q.slice.region (1+q.slice.gap)
  let a := q.target*(1+η)
  let K (r : Fin p) := F (((P.eval (r.val:ℤ) : ℤ) : ℝ)/p)
  let K' (u : ℕ) := K (q.slice.classIndex hp u)
  have ub : U ⊆ V := Finset.inter_subset_right.trans q.slice.nested
  have err (u : ℕ) (hu : u ∈ V) : |W u - K' u| ≤ e := by
    have h := approx u hu
    rw [rational_phase_residue P F per hp] at h
    exact h
  have low := Finset.sum_le_sum (s := U) (fun u hu =>
    show W u ≤ K' u + e by linarith [(abs_le.mp (err u (ub hu))).2])
  have high := Finset.sum_le_sum (s := V) (fun u hu =>
    show K' u ≤ W u + e by linarith [(abs_le.mp (err u hu)).1])
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at low high
  refine ⟨p,hp,K,fun _ => hF _,cost,?_⟩
  change a * (∑ u ∈ V, K' u) < ∑ u ∈ U, K' u
  change a * (∑ u ∈ V, W u) + e*((U.card:ℝ)+a*V.card) < ∑ u ∈ U, W u at score
  nlinarith only [low,score,mul_le_mul_of_nonneg_left high ht]

/-- Embed the spatial site and all old integer labels into a root with one more slot. -/
def keepVariable {n : ℕ} : Option (Fin n) → Option (Fin (n+1)) := Option.map Fin.castSucc

lemma keepVariable_injective {n : ℕ} : Function.Injective (@keepVariable n) := by
  rintro (a|a) (b|b) h <;> simp_all [keepVariable]

lemma weight_under_rename {n : ℕ} (w : Fin n → ℕ) (t : ℕ)
    (P : MvPolynomial (Option (Fin n)) ℝ) {h : ℕ}
    (graded : ∀ m ∈ P.support, (∑ j ∈ m.support, m j * j.elim 1 w) ≤ h) :
    ∀ m ∈ (MvPolynomial.rename keepVariable P).support,
      (∑ j ∈ m.support, m j * j.elim 1 (Fin.snoc w t)) ≤ h := by
  let old (i : Option (Fin n)) := i.elim 1 w
  let newW (i : Option (Fin (n+1))) := i.elim 1 (Fin.snoc w t)
  have comp : newW ∘ keepVariable = old := by
    funext i
    cases i <;> simp [old,newW,keepVariable]
  have deg : MvPolynomial.weightedTotalDegree old P ≤ h := by
    apply Finset.sup_le
    intro m hm
    simpa [Finsupp.weight_apply,Finsupp.sum,old] using graded m hm
  have renamed := MvPolynomial.weightedTotalDegree_rename_of_injective
      (w := newW) (P := P) keepVariable_injective
  rw [comp] at renamed
  intro m hm
  have le := (Finset.le_sup (f := Finsupp.weight newW) hm).trans (renamed.le.trans deg)
  simpa [Finsupp.weight_apply,Finsupp.sum,newW] using le

/-- A returned polynomial may depend on the original spatial coordinate and every
previous integer label. Appending it preserves each inherited determining equation. -/
noncomputable def RootSlice.adjoin (q : RootSlice)
    (P : MvPolynomial (Option (Fin q.slots)) ℝ) (w : ℕ) (hw : 0 < w)
    (grade : ∀ m ∈ P.support, (∑ j ∈ m.support, m j * j.elim 1 q.weight) ≤ w)
    (r : ℝ) (hr : 0 < r) (hn : r ≤ 1/32) : RootSlice where
  start := q.start
  length := q.length
  stride := q.stride
  stride_pos := q.stride_pos
  slots := q.slots+1
  weight := Fin.snoc q.weight w
  positive_weight := Fin.lastCases (by simpa using hw)
    (fun i => by simpa using q.positive_weight i)
  poly := Fin.snoc (fun i => MvPolynomial.rename keepVariable (q.poly i))
    (MvPolynomial.rename keepVariable P)
  triangular := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      intro mem
      obtain ⟨u,_,eq⟩ := MvPolynomial.mem_vars_rename _ _ mem
      cases u with
      | none => cases eq
      | some t =>
        have hj : t.castSucc = j := Option.some.inj eq
        exact hj ▸ t.castSucc_lt_last
    | cast i =>
      simp only [Fin.snoc_castSucc]
      intro mem
      obtain ⟨u,hu,eq⟩ := MvPolynomial.mem_vars_rename _ _ mem
      cases u with
      | none => cases eq
      | some t =>
        have hj : t.castSucc = j := Option.some.inj eq
        exact hj ▸ (show t.castSucc < i.castSucc from q.triangular i t hu)
  graded := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa using weight_under_rename q.weight w P grade
    | cast i => simpa using weight_under_rename q.weight w (q.poly i) (q.graded i)
  offset := Fin.snoc q.offset 0
  width := Fin.snoc q.width r
  width_pos := Fin.lastCases (by simpa using hr) (fun i => by simpa using q.width_pos i)
  width_le := Fin.lastCases (by simpa using hn) (fun i => by simpa using q.width_le i)
  gap := q.gap
  gap_nonneg := q.gap_nonneg
  gap_le := q.gap_le

def parameterValues {n : ℕ} (u : ℕ) (b : Fin n → ℤ) (i : Option (Fin n)) : ℝ :=
  i.elim (u:ℝ) (fun j => (b j:ℝ))

lemma eval_keepVariable {n : ℕ} (P : MvPolynomial (Option (Fin n)) ℝ)
    (u : ℕ) (b : Fin (n+1) → ℤ) :
    MvPolynomial.eval (parameterValues u b) (MvPolynomial.rename keepVariable P) =
    MvPolynomial.eval (parameterValues u (Fin.init b)) P := by
  rw [MvPolynomial.eval_rename]
  have eq : parameterValues u b ∘ keepVariable = parameterValues u (Fin.init b) := by
    funext i
    cases i <;> rfl
  rw [eq]

lemma RootSlice.fits_adjoin (q : RootSlice) (P : MvPolynomial (Option (Fin q.slots)) ℝ)
    (w : ℕ) (hw : 0 < w) (grade) (r : ℝ) (hr : 0 < r) (hn : r ≤ 1/32)
    (u : ℕ) (padding : ℝ) (b : Fin (q.slots+1) → ℤ) :
    (q.adjoin P w hw grade r hr hn).fits u padding b ↔
      q.fits u padding (Fin.init b) ∧
      |(b (Fin.last _) : ℝ) - MvPolynomial.eval (parameterValues u (Fin.init b)) P| ≤ padding*r := by
  let out := q.adjoin P w hw grade r hr hn
  have predOld (i : Fin q.slots) : out.prediction u b i.castSucc =
      q.prediction u (Fin.init b) i := by
    simp only [out,RootSlice.prediction,RootSlice.adjoin, Fin.snoc_castSucc]
    exact congrArg (· + q.offset i) (eval_keepVariable (q.poly i) u b)
  have predLast : out.prediction u b (Fin.last _) =
      MvPolynomial.eval (parameterValues u (Fin.init b)) P := by
    simp only [out,RootSlice.prediction,RootSlice.adjoin,Fin.snoc_last,add_zero]
    exact eval_keepVariable P u b
  have old (i : Fin q.slots) :
      (|(b i.castSucc : ℝ) - out.prediction u b i.castSucc| ≤ padding*out.width i.castSucc) ↔
      (|((Fin.init b i : ℤ):ℝ) - q.prediction u (Fin.init b) i| ≤ padding*q.width i) := by
    rw [predOld]; simp only [out,RootSlice.adjoin,Fin.snoc_castSucc,Fin.init]
  have last :
      (|(b (Fin.last _) : ℝ) - out.prediction u b (Fin.last _)| ≤ padding*out.width (Fin.last _)) ↔
      (|(b (Fin.last _):ℝ) - MvPolynomial.eval (parameterValues u (Fin.init b)) P| ≤ padding*r) := by
    rw [predLast]; simp only [out,RootSlice.adjoin,Fin.snoc_last]
  constructor
  · intro h
    exact ⟨fun i => (old i).mp (h i.castSucc),last.mp (h (Fin.last _))⟩
  · rintro ⟨a,c⟩ i
    exact Fin.lastCases (last.mpr c) (fun j => (old j).mpr (a j)) i

/-- Appending a coordinate pays one dimension at its own weight, keeps the
spatial slice, and takes the maximum of the old and new log-width bounds. -/
lemma RootSlice.adjoin_budget (q : RootSlice)
    (P : MvPolynomial (Option (Fin q.slots)) ℝ) (w : ℕ) (hw : 0 < w)
    (grade) (r : ℝ) (hr : 0 < r) (hn : r ≤ 1/32) (height t : ℕ) :
    let out := q.adjoin P w hw grade r hr hn
    out.length = q.length ∧ out.stride = q.stride ∧
      (if t < height then
        out.budget height t = q.budget height t + (if w = height-t then 1 else 0)
       else
        out.budget height t ≤ max (q.budget height t)
          (if w = 2*height-t then log (2/r) else 0)) := by
  dsimp only
  refine ⟨rfl,rfl,?_⟩
  by_cases dim : t < height
  · have count {n : ℕ} (v : Fin n → ℕ) (d : ℕ) :
        (Finset.univ.filter (fun i => v i = d)).card =
          ∑ i : Fin n, (if v i = d then 1 else 0 : ℕ) := by
      rw [← Finset.sum_filter]
      simp
    simp only [if_pos dim,RootSlice.budget,RootSlice.adjoin]
    change ((Finset.univ.filter (fun i : Fin (q.slots+1) =>
      Fin.snoc (α := fun _ => ℕ) q.weight w i = height-t)).card : ℝ) = _
    rw [count (Fin.snoc (α := fun _ => ℕ) q.weight w) (height-t), Fin.sum_univ_castSucc,
      count q.weight (height-t)]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Nat.cast_add]
    split <;> simp_all
  · simp only [if_neg dim,RootSlice.budget,RootSlice.adjoin]
    let d := 2*height-t
    let W : ℝ≥0 := ((Finset.univ.filter fun j => q.weight j = d).sup
      fun j => (log (2/q.width j)).toNNReal)
    let newW : ℝ≥0 := if w = d then (log (2/r)).toNNReal else 0
    have hb : (Finset.univ.filter (fun j : Fin (q.slots+1) => Fin.snoc (α := fun _ => ℕ) q.weight w j = d)).sup
        (fun j => (log (2/Fin.snoc (α := fun _ => ℝ) q.width r j)).toNNReal) ≤ max W newW := by
      apply Finset.sup_le
      intro j hj
      have eq := (Finset.mem_filter.mp hj).2
      induction j using Fin.lastCases with
      | last =>
        have ew : w = d := by simpa using eq
        simpa [newW,ew] using le_max_right W newW
      | cast i =>
        have ei : q.weight i = d := by simpa using eq
        have prev : (log (2/q.width i)).toNNReal ≤ W :=
          Finset.le_sup (f := fun j => (log (2/q.width j)).toNNReal)
            (show i ∈ Finset.univ.filter (fun j => q.weight j = d) from
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,ei⟩)
        simpa using prev.trans (le_max_left W newW)
    have positive : 0 ≤ log (2/r) := Real.log_nonneg ((le_div_iff₀ hr).mpr (by linarith))
    have cn : (newW:ℝ) = (if w=d then log (2/r) else 0) := by
      by_cases eq : w = d <;> simp [newW,eq,Real.coe_toNNReal _ positive]
    have hb' := NNReal.coe_le_coe.mpr hb
    rw [NNReal.coe_max,cn] at hb'
    exact hb'

/-- Averaging the patch kernel on a translated box approximates its value
at the residual. The factor is the exact d-dimensional coverage volume. -/
lemma box_kernel_integral {d : ℕ} (K : (Fin d → ℝ) → ℝ) (hK : Integrable K volume)
    (y : Fin d → ℝ) {r e : ℝ} (hr : 0 ≤ r)
    (osc : ∀ z ∈ centerBox y r, |K z-K y| ≤ e) :
    let f := (centerBox y r).indicator K
    Integrable f volume ∧ (K y-e)*(2*r)^d ≤ ∫ z, f z ∧
      (∫ z, f z) ≤ (K y+e)*(2*r)^d := by
  classical
  dsimp only
  have hm : MeasurableSet (centerBox y r) := measurableSet_Icc
  have hi := hK.indicator hm
  have vol : volume.real (centerBox y r) = (2*r)^d := by
    obtain ⟨_,h⟩ := centerBox_coverage y hr
    have eq : (fun z => if z ∈ centerBox y r then (1:ℝ) else 0) =
        (centerBox y r).indicator (fun _ => (1:ℝ)) := by funext z; simp [Set.indicator]
    rw [eq] at h
    change (∫ z, (centerBox y r).indicator (fun _ => (1:ℝ)) z) = _ at h
    simpa only [integral_indicator_const (1:ℝ) hm,smul_eq_mul,mul_one] using h
  have ic (c : ℝ) : Integrable ((centerBox y r).indicator (fun _ => c)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const isCompact_Icc.measure_ne_top)
  refine ⟨hi,?_,?_⟩
  · have b := integral_mono (ic (K y-e)) hi (fun z => by
      by_cases hz : z ∈ centerBox y r
      · simp only [Set.indicator_of_mem hz]
        linarith [(abs_le.mp (osc z hz)).1]
      · simp [Set.indicator_of_notMem hz])
    simpa only [integral_indicator_const _ hm, smul_eq_mul,vol,mul_comm] using b
  · have b := integral_mono hi (ic (K y+e)) (fun z => by
      by_cases hz : z ∈ centerBox y r
      · simp only [Set.indicator_of_mem hz]
        linarith [(abs_le.mp (osc z hz)).2]
      · simp [Set.indicator_of_notMem hz])
    simpa only [integral_indicator_const _ hm,smul_eq_mul,vol,mul_comm] using b

/-- For a general real polynomial residual tuple, a positive smooth score selects
one common center. Width depends on the new score and the kernel's oscillation. -/
lemma box_from_patch_score {d : ℕ} (y : ℕ → Fin d → ℝ) (U V : Finset ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : Integrable K volume) (nonneg : ∀ z, 0 ≤ K z)
    {a r R e : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hrR : r ≤ R)
    (osc : ∀ u, ∀ z ∈ centerBox (y u) R, |K z-K (y u)| ≤ e)
    (score : a*(∑ u ∈ V, K (y u)) + e*((U.card:ℝ)+a*V.card) < ∑ u ∈ U, K (y u)) :
    ∃ z, 0 < K z ∧
      (a * (2*r)^d / (2*R)^d) * ((V.filter fun u => z ∈ centerBox (y u) R).card : ℝ) <
        ((U.filter fun u => z ∈ centerBox (y u) r).card : ℝ) := by
  classical
  let f (t : ℝ) (u : ℕ) := (centerBox (y u) t).indicator K
  have small (u : ℕ) (z : Fin d → ℝ) (hz : z ∈ centerBox (y u) r) :
      z ∈ centerBox (y u) R := (centerBox_iff.mpr (fun i => (centerBox_iff.mp hz i).trans hrR))
  have lo (u : ℕ) := box_kernel_integral K hK (y u) hr.le (fun z hz => osc u z (small u z hz))
  have hi (u : ℕ) := box_kernel_integral K hK (y u) (hr.le.trans hrR) (osc u)
  have isum (t : ℝ) (A : Finset ℕ) (z : Fin d → ℝ) :
      (∑ u ∈ A, f t u z) = ((A.filter fun u => z ∈ centerBox (y u) t).card : ℝ)*K z := by
    simp only [f,Set.indicator]
    rw [← Finset.sum_filter]
    simp
  let c := a*(2*r)^d/(2*R)^d
  have hR : 0 < R := hr.trans_le hrR
  have hc : 0 ≤ c := by dsimp [c]; positivity
  by_contra! bad
  have mono (z : Fin d → ℝ) : ∑ u ∈ U, f r u z ≤ c*∑ u ∈ V, f R u z := by
    rw [isum, isum, ← mul_assoc]
    by_cases hp : 0 < K z
    · exact mul_le_mul_of_nonneg_right (bad z hp) hp.le
    · simp [le_antisymm (le_of_not_gt hp) (nonneg z)]
  have il : ∀ u ∈ U, Integrable (f r u) volume := fun u _ => (lo u).1
  have ih : ∀ u ∈ V, Integrable (f R u) volume := fun u _ => (hi u).1
  have cmp := integral_mono (integrable_finsetSum U il) ((integrable_finsetSum V ih).const_mul c) mono
  rw [integral_finsetSum U il, integral_const_mul, integral_finsetSum V ih] at cmp
  have lower := Finset.sum_le_sum (s := U) (fun u _ => (lo u).2.1)
  have upper := Finset.sum_le_sum (s := V) (fun u _ => (hi u).2.2)
  have both := lower.trans (cmp.trans (mul_le_mul_of_nonneg_left upper hc))
  simp only [← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul] at both
  have cvol : c*(2*R)^d = a*(2*r)^d := by
    exact div_mul_cancel₀ _ (by positivity)
  have reorder (X : ℝ) : c*(X*(2*R)^d) = (a*X)*(2*r)^d := by
    calc _ = X*(c*(2*R)^d) := by ring
         _ = _ := by rw [cvol]; ring
  rw [reorder] at both
  have clash := le_of_mul_le_mul_right both (by positivity)
  linarith only [clash, show (U.card:ℝ)*e+a*((V.card:ℝ)*e) = e*((U.card:ℝ)+a*V.card) by ring,score]

/-- Unchanged slots use their old widths. A newly returned slot can contribute
to a supported patch only in a single integer chart of radius 3/8. -/
def RootSlice.patchFits (q : RootSlice) (J : Finset (Fin q.slots)) (u : ℕ) (p : ℝ)
    (b : Fin q.slots → ℤ) : Prop :=
  ∀ i, |(b i:ℝ)-q.prediction u b i| ≤ if i ∈ J then 3/8 else p*q.width i

noncomputable def RootSlice.patchRegion (q : RootSlice) (J : Finset (Fin q.slots))
    (p : ℝ) : Finset ℕ := q.sites.filter fun u => ∃ b, q.patchFits J u p b

noncomputable def RootSlice.patchMark (q : RootSlice) (J : Finset (Fin q.slots))
    (u : ℕ) : Fin q.slots → ℤ :=
  if h : ∃ b, q.patchFits J u (1+q.gap) b then h.choose else 0

lemma RootSlice.patchMark_unique (q : RootSlice) (J : Finset (Fin q.slots)) (u : ℕ)
    {b : Fin q.slots → ℤ} (hb : q.patchFits J u (1+q.gap) b) :
    b = q.patchMark J u := by
  have ex : ∃ b, q.patchFits J u (1+q.gap) b := ⟨b,hb⟩
  have hm : q.patchFits J u (1+q.gap) (q.patchMark J u) := by
    simpa only [RootSlice.patchMark,dif_pos ex] using ex.choose_spec
  apply cell_slots_unique (fun i v => q.prediction u v i) _ _ hb hm
  · intro i v v' prior
    apply congrArg (· + q.offset i)
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro j hj _
    cases j with
    | none => rfl
    | some t =>
      change (v t : ℝ) = (v' t : ℝ)
      exact_mod_cast prior t (q.triangular i t hj)
  · intro i
    split
    · norm_num
    · have h := mul_le_mul_of_nonneg_right (show 1+q.gap ≤ 2 by linarith [q.gap_le])
          (q.width_pos i).le
      linarith [q.width_le i]

lemma RootSlice.patchMark_fits (q : RootSlice) (J : Finset (Fin q.slots)) {u : ℕ} {p : ℝ}
    (hp : p ≤ 1+q.gap) (hu : u ∈ q.patchRegion J p) : q.patchFits J u p (q.patchMark J u) := by
  obtain ⟨_, b, hb⟩ := Finset.mem_filter.mp hu
  have padded : q.patchFits J u (1+q.gap) b := by
    intro i
    by_cases hi : i ∈ J
    · simpa [hi] using hb i
    · simpa [hi] using (hb i).trans (show (if i ∈ J then 3/8 else p*q.width i) ≤
        (1+q.gap)*q.width i by simp [hi,mul_le_mul_of_nonneg_right hp (q.width_pos i).le])
  exact q.patchMark_unique J u padded ▸ hb

noncomputable def RootSlice.patchResidual (q : RootSlice) (J : Finset (Fin q.slots))
    (e : {i // i ∈ J} ≃ Fin J.card) (u : ℕ) (j : Fin J.card) : ℝ :=
  let i := (e.symm j).val
  (q.patchMark J u i : ℝ)-q.prediction u (q.patchMark J u) i

/-- Restore a selected real residual box on the root. The same integer labels
are used for all later polynomials, including those depending on fresh slots. -/
lemma RootSlice.patchRegion_restore (q : RootSlice) (J : Finset (Fin q.slots))
    (e : {i // i ∈ J} ≃ Fin J.card) (z : Fin J.card → ℝ)
    (support : ∀ j, |z j| ≤ 1/4) (r : ℝ) (hr : 0 < r) (hn : r ≤ 1/32) :
    ∃ shift : Fin q.slots → ℝ, ∀ p : ℝ, 0 ≤ p → p ≤ 1+q.gap →
      (q.recenter J shift r hr hn).region p =
        (q.patchRegion J p).filter (fun u => z ∈ centerBox (q.patchResidual J e u) (p*r)) := by
  classical
  let shift (i : Fin q.slots) : ℝ := if h : i ∈ J then z (e ⟨i,h⟩) else 0
  let out := q.recenter J shift r hr hn
  have pred (u : ℕ) (b : Fin q.slots → ℤ) (i : Fin q.slots) :
      out.prediction u b i = q.prediction u b i + (if i ∈ J then shift i else 0) := by
    simp [out,RootSlice.prediction,RootSlice.recenter,add_assoc]
  refine ⟨shift,?_⟩
  intro p _ hp
  have pad : p*r ≤ 1/16 := by
    have h := mul_le_mul_of_nonneg_right (show p ≤ 2 by linarith [q.gap_le]) hr.le
    linarith
  ext u
  constructor
  · intro hu
    obtain ⟨site,b,hb⟩ := Finset.mem_filter.mp hu
    change out.fits u p b at hb
    have fit : q.patchFits J u p b := by
      intro i
      have bound := hb i
      rw [pred] at bound
      by_cases hi : i ∈ J
      · have near : |(b i:ℝ)-q.prediction u b i-shift i| ≤ p*r := by
          simpa [out,RootSlice.recenter,hi,sub_sub] using bound
        have cen : |shift i| ≤ 1/4 := by simpa [shift,hi] using support (e ⟨i,hi⟩)
        simp only [if_pos hi]
        exact abs_le.mpr ⟨by linarith [(abs_le.mp near).1,(abs_le.mp cen).1],
          by linarith [(abs_le.mp near).2,(abs_le.mp cen).2]⟩
      · simpa [out,RootSlice.recenter,hi] using bound
    have old : u ∈ q.patchRegion J p := Finset.mem_filter.mpr ⟨site,b,fit⟩
    have mark_eq : b = q.patchMark J u := by
      apply q.patchMark_unique J u
      intro i
      by_cases hi : i ∈ J
      · simpa [hi] using fit i
      · have h := mul_le_mul_of_nonneg_right hp (q.width_pos i).le
        simpa [hi] using (fit i).trans (show (if i ∈ J then 3/8 else p*q.width i) ≤
          (1+q.gap)*q.width i by simp [hi,h])
    refine Finset.mem_filter.mpr ⟨old,centerBox_iff.mpr (fun j => ?_)⟩
    let i := e.symm j
    have bound := hb i.val
    rw [pred] at bound
    simpa [out,RootSlice.recenter,i,i.property,RootSlice.patchResidual,
      shift,(e.symm j).property,← mark_eq,sub_sub] using bound
  · intro hu
    obtain ⟨hold,hz⟩ := Finset.mem_filter.mp hu
    have hb := q.patchMark_fits J hp hold
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hold).1,q.patchMark J u,?_⟩
    intro i
    rw [pred]
    by_cases hi : i ∈ J
    · have near := centerBox_iff.mp hz (e ⟨i,hi⟩)
      simpa [out,RootSlice.recenter,shift,hi,RootSlice.patchResidual,sub_sub] using near
    · simpa [out,RootSlice.recenter,hi] using hb i

/-- An exponentially small terminal score at budget T and an exponentially
bounded Lipschitz constant need only radius exp(-2T)/64. -/
lemma terminal_patch_radius {T L σ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (lip : L ≤ exp T) (surplus : exp (-T) ≤ σ) :
    let r := exp (-(2*T))/64
    0 < r ∧ r ≤ 1/32 ∧ 4*L*r < σ ∧ log (2/r) = log 128 + 2*T := by
  dsimp only
  have et : exp (-(2*T)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have eq : exp T * exp (-(2*T)) = exp (-T) := by rw [← Real.exp_add]; congr 1; ring
  have paid := mul_le_mul_of_nonneg_right lip (Real.exp_pos (-(2*T))).le
  rw [eq] at paid
  refine ⟨by positivity,by linarith,?_,?_⟩
  · nlinarith only [paid,surplus,Real.exp_pos (-T)]
  · have identity : 2/(exp (-(2*T))/64) = 128*exp (2*T) := by rw [Real.exp_neg]; field_simp <;> norm_num
    rw [identity,Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp]

/-- Turn the returned polynomial patch into simultaneous strict and enlarged
boxes on its actual root. Its coefficients are unrestricted. The spatial slice
is unchanged and the only target discount is the enlarged coverage ratio. -/
lemma restore_scored_patch {S : Finset ℕ} (q : RootSlice) (J : Finset (Fin q.slots))
    (e : {i // i ∈ J} ≃ Fin J.card) (K : (Fin J.card → ℝ) → ℝ)
    (hK : Integrable K volume) (nonneg : ∀ z, 0 ≤ K z)
    (compactSupport : ∀ z, 0 < K z → ∀ j, |z j| ≤ 1/4)
    {a r ε : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hn : r ≤ 1/32)
    (osc : ∀ u, ∀ z ∈ centerBox (q.patchResidual J e u) ((1+q.gap)*r),
      |K z-K (q.patchResidual J e u)| ≤ ε)
    (score : let U := S ∩ q.patchRegion J 1
      let V := q.patchRegion J (1+q.gap)
      a*(∑ u ∈ V, K (q.patchResidual J e u)) + ε*((U.card:ℝ)+a*V.card) <
        ∑ u ∈ U, K (q.patchResidual J e u)) :
    ∃ shift : Fin q.slots → ℝ, let out := q.recenter J shift r hr hn
      DensityCertificate S (out.region 1) (out.region (1+out.gap)) (a/(1+q.gap)^J.card) := by
  classical
  let P := 1+q.gap
  have hP : 1 ≤ P := by dsimp [P]; linarith [q.gap_nonneg]
  let U := S ∩ q.patchRegion J 1
  let V := q.patchRegion J P
  let y := q.patchResidual J e
  obtain ⟨z,hz,win⟩ := box_from_patch_score y U V K hK nonneg ha hr
    (show r ≤ P*r by nlinarith [mul_nonneg (sub_nonneg.mpr hP) hr.le]) osc score
  obtain ⟨shift,out_eq⟩ := q.patchRegion_restore J e z (compactSupport _ hz) r hr hn
  let out := q.recenter J shift r hr hn
  have strict : S ∩ out.region 1 = U.filter (fun u => z ∈ centerBox (y u) r) := by
    rw [out_eq 1 zero_le_one hP]
    ext u; simp [U,y,and_assoc]
  have padded : out.region P = V.filter fun u => z ∈ centerBox (y u) (P*r) :=
    out_eq P (by linarith) le_rfl
  have ratio : a*(2*r)^J.card / (2*(P*r))^J.card = a/P^J.card := by
    rw [show 2*(P*r) = (2*r)*P by ring,mul_pow]
    have hP' : P ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨shift,out.nested,?_⟩
  change (a/P^J.card)*((out.region P).card:ℝ) < ((S ∩ out.region 1).card:ℝ)
  rw [strict,padded,← ratio]
  exact win

/-- Convert a quantitative returned score, normalized by the full spatial slice,
into a strict certificate. The radius uses only its score and Lipschitz budget. -/
lemma restore_normalized_patch {S : Finset ℕ} (q : RootSlice)
    (J : Finset (Fin q.slots)) (e : {i // i ∈ J} ≃ Fin J.card)
    (K : (Fin J.card → ℝ) → ℝ) (hK : Integrable K volume) (nonneg : ∀ z, 0 ≤ K z)
    (support : ∀ z, 0 < K z → ∀ j, |z j| ≤ 1/4)
    {a T L : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hLip : L ≤ exp T) (osc : ∀ x z : Fin J.card → ℝ, ∀ v : ℝ, 0 ≤ v →
      (∀ j, |z j-x j| ≤ v) → |K z-K x| ≤ L*v)
    (sites : q.sites.Nonempty)
    (score : let y := q.patchResidual J e
      let U := S ∩ q.patchRegion J 1
      let V := q.patchRegion J (1+q.gap)
      exp (-T)*(q.sites.card:ℝ) + a*(∑ u ∈ V, K (y u)) ≤ ∑ u ∈ U, K (y u)) :
    ∃ (r : ℝ) (hr : 0 < r) (hn : r ≤ 1/32) (shift : Fin q.slots → ℝ),
      log (2/r) = log 128 + 2*T ∧
      let out := q.recenter J shift r hr hn
      out.length = q.length ∧ out.stride = q.stride ∧
      DensityCertificate S (out.region 1) (out.region (1+out.gap)) (a/(1+q.gap)^J.card) := by
  classical
  let r := exp (-(2*T))/64
  obtain ⟨hr,hn,paid,width⟩ := terminal_patch_radius hT hL hLip (le_refl (exp (-T)))
  let U := S ∩ q.patchRegion J 1
  let V := q.patchRegion J (1+q.gap)
  let y := q.patchResidual J e
  have ru : U ⊆ q.sites := Finset.inter_subset_right.trans (Finset.filter_subset _ _)
  have rv : V ⊆ q.sites := Finset.filter_subset _ _
  have cu : (U.card:ℝ) ≤ q.sites.card := by exact_mod_cast Finset.card_le_card ru
  have cv : (V.card:ℝ) ≤ q.sites.card := by exact_mod_cast Finset.card_le_card rv
  have av : a*(V.card:ℝ) ≤ V.card := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (Nat.cast_nonneg (α := ℝ) V.card)
  have pos : 0 < (q.sites.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr sites
  have error : 0 ≤ 2*L*r := by positivity
  have margin : (2*L*r)*((U.card:ℝ)+a*V.card) < exp (-T)*(q.sites.card:ℝ) := calc
    _ ≤ (2*L*r)*(2*q.sites.card) := mul_le_mul_of_nonneg_left (by linarith) error
    _ = (4*L*r)*(q.sites.card:ℝ) := by ring
    _ < _ := mul_lt_mul_of_pos_right paid pos
  have near : ∀ u, ∀ z ∈ centerBox (y u) ((1+q.gap)*r), |K z-K (y u)| ≤ 2*L*r := by
    intro u z hz
    have localOsc := osc (y u) z ((1+q.gap)*r)
      (mul_nonneg (by linarith [q.gap_nonneg]) hr.le) (fun j => abs_le.mpr
      ⟨by linarith [hz.1 j],by linarith [hz.2 j]⟩)
    have scale : (1+q.gap)*r ≤ 2*r :=
      mul_le_mul_of_nonneg_right (show 1+q.gap ≤ 2 by linarith [q.gap_le]) hr.le
    calc
      _ ≤ L*(2*r) := localOsc.trans (mul_le_mul_of_nonneg_left scale hL)
      _ = 2*L*r := by ring
  obtain ⟨shift,cert⟩ := restore_scored_patch q J e K hK nonneg support ha hr hn near
    ((show a*(∑ u ∈ V, K (y u)) + (2*L*r)*((U.card:ℝ)+a*V.card)
        < exp (-T)*(q.sites.card:ℝ)+a*(∑ u ∈ V, K (y u)) by linarith only [margin]).trans_le score)
  exact ⟨r,hr,hn,shift,width,rfl,rfl,cert⟩

/-- Specialize the rank-zero lifting parameters in Lemma 2.2. The
dimension n enlarges the resource Q only after the fresh rank is fixed. -/
lemma terminal_rank_zero_parameters (p a mean κ H : ℝ) (hp : 2 ≤ p)
    (ha : exp (-p) ≤ a) (hmean : a ≤ mean) (gain : 1 < κ*H) (C n : ℕ) :
    let θ := (κ*H-1)/(2*(κ*H))
    let b := (1-θ)*a
    let p₀ := p+log (1/θ)
    let Q := (2+p₀)^(C+1)+n
    0 < θ ∧ θ ≤ 1/2 ∧ 2 ≤ p₀ ∧ p₀ ≤ Q ∧ (n:ℝ) ≤ Q ∧
      exp (-p₀) ≤ b ∧ exp (-Q) ≤ mean-b ∧
      κ*(H*b) = (1+(κ*H-1)/2)*a := by
  let g := κ*H
  have hg : 1 < g := gain
  let θ := (g-1)/(2*g)
  have pos : 0 < θ := div_pos (by linarith) (by linarith)
  have half : θ ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < 2*g)).mpr (by linarith)
  have cancel : θ*(2*g) = g-1 := div_mul_cancel₀ _ (by linarith)
  let p₀ := p+log (1/θ)
  have hp0 : p ≤ p₀ := le_add_of_nonneg_right (Real.log_nonneg
    ((le_div_iff₀ pos).mpr (by linarith)))
  have powBound : 2+p₀ ≤ (2+p₀)^(C+1) := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 2+p₀ by linarith) (show 1 ≤ C+1 by omega)
  let Q := (2+p₀)^(C+1)+n
  have pq : p₀ ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have nq : (n:ℝ) ≤ Q := by dsimp [Q]; linarith
  have ep : exp (-p₀) = θ*exp (-p) := by
    dsimp [p₀]; rw [neg_add,Real.exp_add,Real.exp_neg (log _),Real.exp_log (by positivity)]
    field_simp
  have sm : exp (-p₀) ≤ θ*a := ep.le.trans (mul_le_mul_of_nonneg_left ha pos.le)
  have a0 : 0 ≤ a := (Real.exp_pos _).le.trans ha
  refine ⟨pos,half,hp.trans hp0,pq,nq,?_,?_,?_⟩
  · exact sm.trans (mul_le_mul_of_nonneg_right (by linarith) a0)
  · exact (Real.exp_le_exp.mpr (neg_le_neg pq)).trans (sm.trans (by nlinarith only [hmean]))
  · change κ*(H*((1-θ)*a)) = _
    calc
      _ = (g*(1-θ))*a := by dsimp [g]; ring
      _ = _ := by congr 1; change g*(1-θ) = 1+(g-1)/2; nlinarith only [cancel]

/-- Scale the input before the rank-zero lift so that even a target near one
satisfies the absolute rule's upper bound. The rank parameter p₀ is fixed
before the ambient dimension n is added to Q. -/
lemma scaled_terminal_parameters (p a mean κ H : ℝ) (hp : 2 ≤ p)
    (ha : exp (-p) ≤ a) (ha1 : a ≤ 1) (hmean : a ≤ mean)
    (hH : 1 ≤ H) (gain : 1 < κ*H) (C n : ℕ) :
    let t := 1/(1+H)
    let θ := (κ*H-1)/(2*(κ*H))
    let b := (1-θ)*(t*a)
    let p₀ := p+log (1+H)+log (1/θ)
    let Q := (2+p₀)^(C+1)+n
    0 < t ∧ t ≤ 1 ∧ 2 ≤ p₀ ∧ p₀ ≤ Q ∧ (n:ℝ) ≤ Q ∧
      exp (-p₀) ≤ b ∧ b ≤ H*b ∧ H*b ≤ 1 ∧ exp (-Q) ≤ t*mean-b ∧
      κ*(H*b) = t*((1+(κ*H-1)/2)*a) := by
  let t := 1/(1+H)
  let θ := (κ*H-1)/(2*(κ*H))
  let b := (1-θ)*(t*a)
  have hpos : 0 < 1+H := by linarith
  have ht : 0 < t := one_div_pos.mpr hpos
  have ht1 : t ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have shift : exp (-(p+log (1+H))) = t*exp (-p) := by
    rw [neg_add,Real.exp_add,Real.exp_neg (log _),Real.exp_log hpos]
    dsimp [t]; ring
  have hp' : 2 ≤ p+log (1+H) := by linarith [Real.log_nonneg (show 1 ≤ 1+H by linarith)]
  obtain ⟨θpos,_,p2,pQ,nQ,eb,es,et⟩ := terminal_rank_zero_parameters
    (p+log (1+H)) (t*a) (t*mean) κ H hp'
    (shift.le.trans (mul_le_mul_of_nonneg_left ha ht.le))
    (mul_le_mul_of_nonneg_left hmean ht.le) gain C n
  have hb : 0 ≤ b := (Real.exp_pos _).le.trans eb
  have hta : 0 ≤ t*a := mul_nonneg ht.le ((Real.exp_pos _).le.trans ha)
  have bt : b ≤ t := calc
    _ ≤ t*a := by dsimp [b]; nlinarith only [mul_nonneg θpos.le hta]
    _ ≤ t := by simpa using mul_le_mul_of_nonneg_left ha1 ht.le
  have hHt : H*t ≤ 1 := by
    dsimp [t]; rw [mul_one_div]; exact (div_le_iff₀ hpos).mpr (by linarith)
  refine ⟨ht,ht1,p2,pQ,nQ,eb,?_,?_,es,?_⟩
  · change b ≤ H*b
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hH hb
  · exact (mul_le_mul_of_nonneg_left bt (by linarith : 0 ≤ H)).trans hHt
  · exact et.trans (by ring)

/-- Removing the common amplitude scaling keeps the same patch and slice,
including their rank, side lengths and kernel bounds. -/
lemma unscale_patch_score {X : Type*} (B : Finset X) (f W : X → ℝ)
    {t a σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hσ : 0 ≤ σ)
    (score : σ ≤ ∑ x ∈ B, (t*f x-t*a)*W x) :
    σ ≤ ∑ x ∈ B, (f x-a)*W x := by
  have eq : (∑ x ∈ B, (t*f x-t*a)*W x) = t * ∑ x ∈ B, (f x-a)*W x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [eq] at score
  have nonneg := nonneg_of_mul_nonneg_right (hσ.trans score) ht
  exact score.trans (by simpa using mul_le_mul_of_nonneg_right ht1 nonneg)

/-- The supported unit kernels of Lemma 2.2 have mass at most one in every
rank, including rank zero. -/
lemma terminal_kernel_mass {d : ℕ} (K : (Fin d → ℝ) → ℝ) (hK : Integrable K volume)
    (bounded : ∀ z, K z ≤ 1) (support : ∀ z, 0 < K z → ∀ j, |z j| ≤ 1/4) :
    (∫ z, K z) ≤ 1 := by
  classical
  obtain ⟨hi,area⟩ := centerBox_coverage (0 : Fin d → ℝ) (show (0:ℝ) ≤ 1/2 by norm_num)
  have le := integral_mono hK hi (fun z => by
    by_cases hz : z ∈ centerBox (0 : Fin d → ℝ) (1/2)
    · rw [if_pos hz]
      exact bounded z
    · have h : K z ≤ 0 := by
        by_contra! h
        apply hz
        apply centerBox_iff.mpr
        intro j
        simpa only [Pi.zero_apply,zero_sub,abs_neg] using
          (support z h j).trans (show (1:ℝ)/4 ≤ 1/2 by norm_num)
      rw [if_neg hz]
      exact h)
  rw [area] at le
  norm_num at le ⊢
  exact le

/-- Signed patch scores use different positive and negative site multipliers.
This bound retains the quantitative error for either multiplier separately. -/
lemma weighted_patch_integral {ι : Type*} {d : ℕ} (A : Finset ι)
    (y : ι → Fin d → ℝ) (w : ι → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i)
    (K : (Fin d → ℝ) → ℝ) (hK : Integrable K volume) {r e : ℝ} (hr : 0 ≤ r)
    (osc : ∀ i ∈ A, ∀ z ∈ centerBox (y i) r, |K z-K (y i)| ≤ e) :
    let F := fun z => (∑ i ∈ A, if z ∈ centerBox (y i) r then w i else 0)*K z
    let m := ∑ i ∈ A, w i*K (y i)
    let v := ∑ i ∈ A, w i
    Integrable F volume ∧ (m-e*v)*(2*r)^d ≤ ∫ z, F z ∧
      (∫ z, F z) ≤ (m+e*v)*(2*r)^d := by
  classical
  dsimp only
  let f (i : ι) := (centerBox (y i) r).indicator K
  have ker (i : ι) (hi : i ∈ A) := box_kernel_integral K hK (y i) hr (osc i hi)
  have eq : (fun z => (∑ i ∈ A, if z ∈ centerBox (y i) r then w i else 0)*K z) =
      fun z => ∑ i ∈ A, w i*f i z := by
    funext z
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by by_cases h : z ∈ centerBox (y i) r <;> simp [f,h])
  rw [eq]
  have hi : ∀ i ∈ A, Integrable (fun z => w i*f i z) volume :=
    fun i hi => (ker i hi).1.const_mul (w i)
  refine ⟨integrable_finsetSum A hi,?_⟩
  rw [integral_finsetSum A hi]
  simp_rw [integral_const_mul]
  constructor
  · calc
      _ = (∑ i ∈ A, (w i*K (y i)-w i*e))*(2*r)^d := by
        rw [Finset.sum_sub_distrib,←Finset.sum_mul]; ring
      _ = ∑ i ∈ A, w i*((K (y i)-e)*(2*r)^d) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ _ := Finset.sum_le_sum (fun i h => mul_le_mul_of_nonneg_left (ker i h).2.1 (hw i h))
  · calc
      _ ≤ ∑ i ∈ A, w i*((K (y i)+e)*(2*r)^d) :=
        Finset.sum_le_sum (fun i h => mul_le_mul_of_nonneg_left (ker i h).2.2 (hw i h))
      _ = (∑ i ∈ A, (w i*K (y i)+w i*e))*(2*r)^d := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_mul]; ring

/-- Terminal conversion before ascent. The selected center retains an explicit
full-site surplus even when the original terminal input is fractional. -/
lemma quantitative_terminal_box {ι : Type*} {d : ℕ} (A : Finset ι)
    (y : ι → Fin d → ℝ) (P N : ι → ℝ) (hP : ∀ i ∈ A, 0 ≤ P i) (hN : ∀ i ∈ A, 0 ≤ N i)
    (K : (Fin d → ℝ) → ℝ) (hK : Integrable K volume) (nonneg : ∀ z, 0 ≤ K z)
    (mass : (∫ z, K z) ≤ 1) {a r R e δ : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hrR : r ≤ R)
    (hd : 0 < δ) (osc : ∀ i ∈ A, ∀ z ∈ centerBox (y i) R, |K z-K (y i)| ≤ e)
    (score : δ+a*(∑ i ∈ A, N i*K (y i))+e*((∑ i ∈ A, P i)+a*(∑ i ∈ A, N i))
      ≤ ∑ i ∈ A, P i*K (y i)) :
    ∃ z, 0 < K z ∧
      δ*(2*r)^d/2 + (a*(2*r)^d/(2*R)^d)*(∑ i ∈ A, if z ∈ centerBox (y i) R then N i else 0)
      < ∑ i ∈ A, if z ∈ centerBox (y i) r then P i else 0 := by
  classical
  let g (w : ι → ℝ) (t : ℝ) (z : Fin d → ℝ) := ∑ i ∈ A, if z ∈ centerBox (y i) t then w i else 0
  obtain ⟨ip,lo,_⟩ := weighted_patch_integral A y P hP K hK hr.le
    (fun i hi z hz => osc i hi z (centerBox_iff.mpr (fun j => (centerBox_iff.mp hz j).trans hrR)))
  obtain ⟨in_,_,up⟩ := weighted_patch_integral A y N hN K hK (hr.le.trans hrR) osc
  let c := a*(2*r)^d/(2*R)^d
  let v := δ*(2*r)^d/2
  have hR : 0 < R := hr.trans_le hrR
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  by_contra! bad
  have point (z) : g P r z*K z ≤ v*K z+c*(g N R z*K z) := by
    by_cases hp : 0 < K z
    · have le := mul_le_mul_of_nonneg_right (bad z hp) hp.le
      change g P r z*K z ≤ (v+c*g N R z)*K z at le
      linarith only [le,show (v+c*g N R z)*K z = v*K z+c*(g N R z*K z) by ring]
    · simp [le_antisymm (le_of_not_gt hp) (nonneg z)]
  have cmp := integral_mono ip ((hK.const_mul v).add (in_.const_mul c)) point
  simp only [Pi.add_apply] at cmp
  rw [integral_add (hK.const_mul v) (in_.const_mul c),integral_const_mul,integral_const_mul] at cmp
  have cap := lo.trans (cmp.trans (add_le_add (mul_le_mul_of_nonneg_left mass hv.le)
    (mul_le_mul_of_nonneg_left up hc)))
  have cvol : c*(2*R)^d = a*(2*r)^d := div_mul_cancel₀ _ (by positivity)
  have reorder (X : ℝ) : c*(X*(2*R)^d) = (a*X)*(2*r)^d := by
    calc _ = X*(c*(2*R)^d) := by ring
         _ = _ := by rw [cvol]; ring
  rw [reorder,mul_one] at cap
  have half : 0 < (2*r)^d := by positivity
  have scaled := mul_le_mul_of_nonneg_right score half.le
  dsimp [v] at cap
  nlinarith only [cap,scaled,mul_pos hd half]

/-- The full-site score reserve after boxing a productive terminal patch,
expressed as a logarithmic cost in the terminal budget and fresh rank. -/
lemma terminal_box_cost (T : ℝ) (d : ℕ) :
    let r := exp (-(2*T))/64
    let v := exp (-T)*(2*r)^d/4
    0 < v ∧ log (1/v) = T+(d:ℝ)*(2*T+log 32)+log 4 := by
  let r := exp (-(2*T))/64
  have hr : 0 < r := by dsimp [r]; positivity
  have lr : log (2*r) = -(2*T)-log 32 := by
    have eq : 2*r = exp (-(2*T))/32 := by dsimp [r]; ring
    rw [eq,Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp]
  change 0 < exp (-T)*(2*r)^d/4 ∧ log (1/(exp (-T)*(2*r)^d/4)) = _
  refine ⟨by positivity,?_⟩
  rw [one_div,Real.log_inv,Real.log_div (by positivity) (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_pow,lr]
  ring

/-- On an arbitrary finite terminal box the strict and enlarged tests retain
a quantitative full-site score. Both multipliers may include masks, and the
width and surplus depend only on the terminal input budget and patch rank. -/
lemma terminal_patch_to_boxes {ι : Type*} {d : ℕ} (A : Finset ι) (hA : A.Nonempty)
    (y : ι → Fin d → ℝ) (P N : ι → ℝ)
    (hP : ∀ i ∈ A, P i ∈ Set.Icc (0:ℝ) 1) (hN : ∀ i ∈ A, N i ∈ Set.Icc (0:ℝ) 1)
    (K : (Fin d → ℝ) → ℝ) (unit : ∀ z, K z ∈ Set.Icc (0:ℝ) 1)
    (support : ∀ z, 0 < K z → ∀ j, |z j| ≤ 1/4)
    {a T g : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hT : 0 ≤ T) (hg : g ∈ Set.Icc (0:ℝ) 1)
    (lip : LipschitzWith (exp T).toNNReal K)
    (score : exp (-T)*(A.card:ℝ)+a*(∑ i ∈ A, N i*K (y i)) ≤ ∑ i ∈ A, P i*K (y i)) :
    let r := exp (-(2*T))/64
    0 < r ∧ r ≤ 1/32 ∧ ∃ z, (∀ j, |z j| ≤ 1/4) ∧
      (exp (-T)*(2*r)^d/4)*(A.card:ℝ) +
        (a/(1+g)^d)*(∑ i ∈ A, if z ∈ centerBox (y i) ((1+g)*r) then N i else 0)
        < ∑ i ∈ A, if z ∈ centerBox (y i) r then P i else 0 := by
  classical
  let r := exp (-(2*T))/64
  let R := (1+g)*r
  let δ := exp (-T)*(A.card:ℝ)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hcompact : HasCompactSupport K := by
    apply HasCompactSupport.intro (K := centerBox (0 : Fin d → ℝ) (1/4)) isCompact_Icc
    intro z hout
    apply le_antisymm _ (unit z).1
    by_contra! hp
    apply hout
    exact centerBox_iff.mpr (fun j => by simpa only [Pi.zero_apply,zero_sub,abs_neg] using support z hp j)
  have hK : Integrable K volume := lip.continuous.integrable_of_hasCompactSupport hcompact
  have cpos : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hd : 0 < δ := by dsimp [δ]; positivity
  have gpos : 0 < 1+g := by linarith [hg.1]
  have rr : r ≤ R := by dsimp [R]; nlinarith [mul_nonneg hg.1 hr.le]
  have cut : R ≤ 2*r := mul_le_mul_of_nonneg_right (by linarith [hg.2]) hr.le
  have localOsc (i : ι) (_ : i ∈ A) (z) (hz : z ∈ centerBox (y i) R) :
      |K z-K (y i)| ≤ exp T*(2*r) := by
    have close : dist (y i) z ≤ R := (dist_pi_le_iff (hr.le.trans rr)).mpr
      (fun j => by simpa only [Real.dist_eq] using centerBox_iff.mp hz j)
    have le := lip.dist_le_mul (y i) z
    rw [Real.dist_eq,abs_sub_comm,Real.coe_toNNReal _ (Real.exp_pos T).le] at le
    exact le.trans (mul_le_mul_of_nonneg_left (close.trans cut) (Real.exp_pos _).le)
  have count (w : ι → ℝ) (bound : ∀ i ∈ A, w i ∈ Set.Icc (0:ℝ) 1) :
      (∑ i ∈ A, w i) ≤ A.card := by
    simpa using Finset.sum_le_sum (fun i hi => (bound i hi).2)
  have nc : a*(∑ i ∈ A, N i) ≤ A.card := by
    calc
      _ ≤ a*(A.card:ℝ) := mul_le_mul_of_nonneg_left (count N hN) ha.1
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right ha.2 cpos.le
  have et : exp T*exp (-(2*T)) = exp (-T) := by rw [←Real.exp_add]; congr 1; ring
  have err : exp T*(2*r)*(2*(A.card:ℝ)) = exp (-T)*(A.card:ℝ)/16 := by
    dsimp [r]; rw [←et]; ring
  have errle := mul_le_mul_of_nonneg_left
    (show (∑ i ∈ A, P i)+a*(∑ i ∈ A, N i) ≤ 2*(A.card:ℝ) by linarith [count P hP])
    (show 0 ≤ exp T*(2*r) by positivity)
  rw [err] at errle
  obtain ⟨z,hz,win⟩ := quantitative_terminal_box A y P N (fun i h => (hP i h).1)
    (fun i h => (hN i h).1) K hK (fun z => (unit z).1) (terminal_kernel_mass K hK
      (fun z => (unit z).2) support) ha.1 hr rr hd localOsc
      (by dsimp [δ]; linarith only [errle,score,mul_pos (Real.exp_pos (-T)) cpos])
  have disc : a*(2*r)^d/(2*R)^d = a/(1+g)^d := by
    have id : 2*R = (1+g)*(2*r) := by dsimp [R]; ring
    have denom : (2*R)^d = (1+g)^d*(2*r)^d := by
      rw [id,mul_pow]
    rw [denom]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    ac_rfl
  have surplus : δ*(2*r)^d/2 = (exp (-T)*(2*r)^d/4)*(A.card:ℝ) := by dsimp [δ]; ring
  rw [disc,surplus] at win
  have hn : r ≤ 1/32 := (terminal_patch_radius hT (Real.exp_pos T).le
    (le_refl (exp T)) (le_refl (exp (-T)))).2.1
  exact ⟨hr,hn,z,support z hz,win⟩

/-- For one selected affine plane, translation takes its zero-output origins
bijectively to the matching fiber. This applies to modules over composite
residue rings as well as over prime fields. -/
lemma affine_section_sum {X Y R : Type*} [Fintype X] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup R] (v : (Y × R) →+ X) (b : X → R → Y)
    (selected : X → R → Prop)
    (law : ∀ x r, selected x r → ∀ s h,
      selected (x+v (s,h)) (r+h) ∧ b (x+v (s,h)) (r+h) = b x r+s)
    (B : Y) (r : R) (F : X → ℝ) :
    (∑ x : X, if selected x r ∧ b x r = B then F x else 0) =
      ∑ a : X, if selected a 0 ∧ b a 0 = 0 then F (a+v (B,r)) else 0 := by
  classical
  have negv : v (-B,-r) = -v (B,r) := map_neg v (B,r)
  have iff_origin (a : X) :
      (selected (a+v (B,r)) r ∧ b (a+v (B,r)) r = B) ↔
        (selected a 0 ∧ b a 0 = 0) := by
    constructor
    · rintro ⟨sel,val⟩
      obtain ⟨s,h⟩ := law _ _ sel (-B) (-r)
      simpa [negv,val] using And.intro s h
    · rintro ⟨sel,val⟩
      obtain ⟨s,h⟩ := law _ _ sel B r
      simpa [val] using And.intro s h
  let f := fun x => if selected x r ∧ b x r = B then F x else 0
  calc
    _ = ∑ a : X, f ((Equiv.addRight (v (B,r))) a) :=
      (Equiv.sum_comp (Equiv.addRight (v (B,r))) f).symm
    _ = _ := Finset.sum_congr rfl (fun a _ => by
      change (if selected (a+v (B,r)) r ∧ b (a+v (B,r)) r = B then F (a+v (B,r)) else 0) = _
      simp only [iff_origin])

/-- A single section works simultaneously at all parent sites even when the
matched output and the inactive parameter vary from site to site. The
loss is bounded by total origin mass, independently of the modulus. -/
lemma freeze_affine_matching {X Y R I : Type*} [Fintype X] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup R] (sites : Finset I)
    (v : (Y × R) →+ X) (b : X → R → Y) (selected : X → R → Prop)
    (law : ∀ x r, selected x r → ∀ s h,
      selected (x+v (s,h)) (r+h) ∧ b (x+v (s,h)) (r+h) = b x r+s)
    (B : I → Y) (r : I → R) (pay : I → X → ℝ)
    {w cap δ : ℝ} (hw : 0 ≤ w) (hc : 0 < cap) (hd : 0 < δ)
    (mass : w*((Finset.univ.filter (fun a : X => selected a 0 ∧ b a 0 = 0)).card:ℝ) ≤ cap)
    (score : δ ≤ w*∑ u ∈ sites, ∑ x : X,
      if selected x (r u) ∧ b x (r u) = B u then pay u x else 0) :
    ∃ a : X, selected a 0 ∧ b a 0 = 0 ∧
      δ/(2*cap) < ∑ u ∈ sites, pay u (a+v (B u,r u)) := by
  classical
  let O := Finset.univ.filter (fun a : X => selected a 0 ∧ b a 0 = 0)
  have site (u : I) :
      (∑ x : X, if selected x (r u) ∧ b x (r u) = B u then pay u x else 0) =
      ∑ a ∈ O, pay u (a+v (B u,r u)) := by
    rw [affine_section_sum v b selected law, Finset.sum_filter]
  simp_rw [site] at score
  rw [Finset.sum_comm] at score
  by_contra! no
  have bound : (∑ a ∈ O, ∑ u ∈ sites, pay u (a+v (B u,r u))) ≤
        ∑ _a ∈ O, δ/(2*cap) := by
    apply Finset.sum_le_sum
    intro a ha
    obtain ⟨sel,zero⟩ := (Finset.mem_filter.mp ha).2
    exact no a sel zero
  have h := score.trans (mul_le_mul_of_nonneg_left bound hw)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  rw [←mul_assoc] at h
  have d₁ : 0 ≤ δ/(2*cap) := by positivity
  have upper := h.trans (mul_le_mul_of_nonneg_right mass d₁)
  have he : cap*(δ/(2*cap)) = δ/2 := by field_simp
  rw [he] at upper
  linarith

/-- Quantitative freezing on the full parent measure. The score pays only
the chart mass and the measure bound, even for an infinite parameter family. -/
lemma freeze_chart_score {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (score : Ω → ℝ) (hs : Integrable score μ) {δ m B : ℝ}
    (hd : 0 < δ) (hm : 0 < m) (hB : 0 < B) (mass : μ.real Set.univ ≤ B)
    (avg : δ*m ≤ ∫ ω, score ω ∂μ) :
    ∃ ω, δ*m/(2*B) < score ω := by
  by_contra! no
  have bound := integral_mono hs (integrable_const (δ*m/(2*B))) no
  rw [integral_const,smul_eq_mul] at bound
  have pos : 0 < δ*m/(2*B) := by positivity
  have cap := mul_le_mul_of_nonneg_right mass pos.le
  have eq : B*(δ*m/(2*B)) = δ*m/2 := by field_simp
  rw [eq] at cap
  linarith [mul_pos hd hm]

/-- A finite sequence of fresh real polynomials. Every successive
polynomial can use every previously appended integer slot. -/
inductive AppendedPatch (r : ℝ) : RootSlice → RootSlice → ℕ → Prop where
  | empty (q : RootSlice) : AppendedPatch r q q 0
  | next {q b : RootSlice} {n : ℕ} (old : AppendedPatch r q b n)
      (P : MvPolynomial (Option (Fin b.slots)) ℝ) (w : ℕ) (hw : 0 < w)
      (grade : ∀ m ∈ P.support, (∑ j ∈ m.support, m j*j.elim 1 b.weight) ≤ w)
      (hr : 0 < r) (hn : r ≤ 1/32) : AppendedPatch r q (b.adjoin P w hw grade r hr hn) (n+1)

/-- All fresh slots together charge their actual count in dimension and
only one maximum inverse width. Spatial length and stride are preserved. -/
lemma AppendedPatch.bounds {r : ℝ} {q b : RootSlice} {n : ℕ} (p : AppendedPatch r q b n)
    (height t : ℕ) : b.length = q.length ∧ b.stride = q.stride ∧
      (if t < height then b.budget height t ≤ q.budget height t+n
       else b.budget height t ≤ max (q.budget height t) (max 0 (log (2/r)))) := by
  induction p with
  | empty =>
    refine ⟨rfl,rfl,?_⟩
    split
    · simp
    · exact le_max_left _ _
  | @next b n old P w hw grade hr hn ih =>
    obtain ⟨len,stride,cost⟩ := b.adjoin_budget P w hw grade r hr hn height t
    refine ⟨len.trans ih.1,stride.trans ih.2.1,?_⟩
    by_cases h : t < height
    · rw [if_pos h] at cost ⊢
      have prev := ih.2.2
      rw [if_pos h] at prev
      rw [cost,Nat.cast_add,Nat.cast_one]
      split <;> linarith
    · rw [if_neg h] at cost ⊢
      have prev := ih.2.2
      rw [if_neg h] at prev
      apply cost.trans (max_le prev ?_)
      split
      · exact (le_max_right 0 _).trans (le_max_right _ _)
      · exact (le_max_left 0 _).trans (le_max_right _ _)

/-- On a constrained parent carrying the returned patch score, the actual
recentered tuple gives a RootIncrement at zero additional spatial cost.
Rank and log-width are paid separately, without multiplying by each other. -/
lemma increment_from_returned_patch {S : Finset ℕ} (q : RootCertificate S)
    {b : RootSlice} {n : ℕ} {r a η B : ℝ} (p : AppendedPatch r q.slice b n)
    (J : Finset (Fin b.slots)) (e : {i // i ∈ J} ≃ Fin J.card)
    (fresh : ∀ i ∈ J, b.width i = r) (hr : 0 < r) (hn : r ≤ 1/32)
    (K : (Fin J.card → ℝ) → ℝ) (hK : Integrable K volume) (nonneg : ∀ z, 0 ≤ K z)
    (support : ∀ z, 0 < K z → ∀ j, |z j| ≤ 1/4) (ha : 0 ≤ a)
    {ε : ℝ} (osc : ∀ u, ∀ z ∈ centerBox (b.patchResidual J e u) ((1+b.gap)*r),
      |K z-K (b.patchResidual J e u)| ≤ ε)
    (score : let U := S ∩ b.patchRegion J 1
      let V := b.patchRegion J (1+b.gap)
      a*(∑ u ∈ V, K (b.patchResidual J e u))+ε*((U.card:ℝ)+a*V.card) <
        ∑ u ∈ U, K (b.patchResidual J e u))
    (gain : q.target*(1+η) ≤ a/(1+b.gap)^J.card)
    (height degree : ℕ) (hB : 0 ≤ B) (rank : (n:ℝ) ≤ B^degree)
    (width : log (2/r) ≤ B^degree) : RootIncrement (fun _ => True) height degree η B q := by
  obtain ⟨shift,cert⟩ := restore_scored_patch b J e K hK nonneg support ha hr hn osc score
  let out := b.recenter J shift r hr hn
  have same (i : Fin b.slots) : (if i ∈ J then r else b.width i) = b.width i := by
    by_cases hi : i ∈ J
    · rw [if_pos hi,fresh i hi]
    · rw [if_neg hi]
  have keep (i : ℕ) : out.budget height i = b.budget height i := by
    simp only [out,RootSlice.budget,RootSlice.recenter,same]
  let q' : RootCertificate S := ⟨out,a/(1+b.gap)^J.card,cert⟩
  refine ⟨0,le_rfl,fun M hM _ => pow_nonneg (hB.trans hM) _,fun _ =>
    ⟨q',trivial,gain,?_,?_⟩⟩
  · change log (q.slice.length:ℝ)-0 ≤ log (b.length:ℝ)
    rw [(p.bounds height 0).1,sub_zero]
  · intro i _ M hM _
    change out.budget height i ≤ q.slice.budget height i+M^degree
    rw [keep]
    have paid := pow_le_pow_left₀ hB hM degree
    have zero : 0 ≤ q.slice.budget height i := by unfold RootSlice.budget; split <;> positivity
    have budget := (p.bounds height i).2.2
    by_cases dim : i < height
    · rw [if_pos dim] at budget
      linarith only [budget,rank,paid]
    · rw [if_neg dim] at budget
      exact budget.trans (max_le (le_add_of_nonneg_right (pow_nonneg (hB.trans hM) _))
        (max_le (by linarith [pow_nonneg (hB.trans hM) degree]) (by linarith only [width,paid,zero])))

end Erdos142.FiniteHorizon
