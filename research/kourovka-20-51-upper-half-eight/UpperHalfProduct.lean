import UpperHalfVariance
import MathlibNt.SieveTheory.Arithmetic.MertensTheorem

namespace Kourovka2051

open Variance

private theorem ordinary_interval_bound :
    ∃ K : ℝ, 1<K ∧ ∀ S : Finset ℕ, (∀ p∈S, p.Prime ∧ 2<p) →
      ∀ u v : ℝ, 2≤u → u≤v → (∀ p∈S, u≤(p:ℝ) ∧ (p:ℝ)<v) →
      (∏ p ∈ S, (1-1/(p:ℝ))⁻¹) ≤ Real.log v / Real.log u * (1+K/Real.log u) := by
  obtain ⟨K,hK,h⟩ := MathlibNt.SieveTheory.MertensTheorem.exists_goldbach_inverse_interval_bound
  refine ⟨K,hK,?_⟩
  intro S hS u v hu huv hin
  apply le_trans _ (h S hS u v hu huv hin)
  apply Finset.prod_le_prod
  · intro p hp
    have hp' : (2:ℝ)<p := by exact_mod_cast (hS p hp).2
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))
  · intro p hp
    have hp' : (2:ℝ)<p := by exact_mod_cast (hS p hp).2
    apply inv_anti₀
    · apply sub_pos.mpr
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · apply sub_le_sub_left
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

private theorem exp_linear {x a : ℝ} (hx : 0≤x) (ha : x≤a) :
    Real.exp x ≤ 1+Real.exp a*x := by
  have h : 1-x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) hx]

/-- Quantitative dimension one above the logarithmic cutoff, with a constant
    independent of the target, the block and both endpoints of the interval. -/
theorem typical_mertens_large :
    ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, 128≤k →
      ∃ E : Finset ℕ, E.card*k^8≤192*(16^k).primeCounting ∧
        ∀ t<16^k, t.Prime → t∉E → ∀ u v : ℕ, k^12≤u → u≤v → v≤2^k →
          (∏ q ∈ primesBetween u v, (1-density q t)⁻¹) ≤
            Real.log v / Real.log u * (1+C/Real.log u) := by
  obtain ⟨K,hK,hM⟩ := ordinary_interval_bound
  let B := K+(2*Real.log 2+16*Real.log 4)+80
  have h₂ : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have h₄ : (0:ℝ)<Real.log 4 := Real.log_pos (by norm_num)
  have hB : 0≤B := by dsimp [B]; linarith
  refine ⟨Real.exp (B/Real.log 2)*B,by positivity,?_⟩
  intro k hk
  obtain ⟨E,hcard,hE⟩ := typical_euler_products k hk
  refine ⟨E,hcard,?_⟩
  intro t ht hp he u v hWu huv hv
  let S := primesBetween u v
  have h2u : 3≤u := (show 3≤k^12 from (by decide : 3≤128^12).trans (Nat.pow_le_pow_left hk 12)).trans hWu
  have hu : (2:ℝ)<u := by exact_mod_cast h2u
  have hv' : (u:ℝ)≤v := by exact_mod_cast huv
  have hl : Real.log 2≤Real.log u := Real.log_le_log (by norm_num) hu.le
  have hlu := h₂.trans_le hl
  have hlv := hlu.trans_le (Real.log_le_log (by linarith) hv')
  have hnu : Real.log (u:ℝ) ≤ u := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0<(u:ℝ))]
  have hstd := hM S (by
    intro q hq
    obtain ⟨hr,hp'⟩ := Finset.mem_filter.mp hq
    exact ⟨hp',h2u.trans (Finset.mem_Ico.mp hr).1⟩) u v hu.le hv' (by
      intro q hq
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
      exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩)
  let ratio := Real.log v / Real.log u
  have hnRatio : 0≤ratio := div_nonneg hlv.le hlu.le
  let err := (2*Real.log 2+16*Real.log 4)/Real.log u + 80/(u:ℝ)
  have hc : K/Real.log u+err ≤ B/Real.log u := by
    simp only [B,err,add_div]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤80) hlu hnu]
  have hpart : (1+K/Real.log u)*Real.exp err ≤ Real.exp (B/Real.log u) := by
    calc
      _ ≤ Real.exp (K/Real.log u)*Real.exp err :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (K/Real.log u)]) (Real.exp_pos _).le
      _ ≤ _ := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr hc
  have hlin := exp_linear (div_nonneg hB hlu.le) (div_le_div_of_nonneg_left hB h₂ hl)
  calc
    _ ≤ (∏ q ∈ S, (1-1/(q:ℝ))⁻¹)*Real.exp err := hE t ht hp he u v hWu huv hv
    _ ≤ (ratio*(1+K/Real.log u))*Real.exp err := mul_le_mul_of_nonneg_right hstd (Real.exp_pos _).le
    _ = ratio*((1+K/Real.log u)*Real.exp err) := mul_assoc _ _ _
    _ ≤ ratio*Real.exp (B/Real.log u) := mul_le_mul_of_nonneg_left hpart hnRatio
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlin.trans_eq (by ring)) hnRatio

/-- Uniform quadratic upper bound for the inverse product, including
    intervals below the cutoff used in the variance estimate. -/
theorem mertens_squared :
    ∃ B : ℝ, 1≤B ∧ ∀ u v t : ℕ, 5≤u → u≤v →
      (∏ q ∈ primesBetween u v, (1-density q t)⁻¹) ≤
        B * (Real.log v / Real.log u)^2 := by
  obtain ⟨K,hK,hM⟩ := ordinary_interval_bound
  let b := (1+K/Real.log 5)^2 * Real.exp (14/5)
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨max 1 b, le_max_left _ _, ?_⟩
  intro u v t hu huv
  let S := primesBetween u v
  have hsub : S ⊆ Finset.Ico u v := Finset.filter_subset _ _
  have hp (q) (hq : q∈S) : q.Prime := (Finset.mem_filter.mp hq).2
  have hu' : (5:ℝ)≤u := by exact_mod_cast hu
  have hv' : (u:ℝ)≤v := by exact_mod_cast huv
  have hlu : Real.log 5 ≤ Real.log u := Real.log_le_log (by norm_num) hu'
  have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  let r := Real.log v / Real.log u
  have hr : 0≤r := div_nonneg hlv (hl5.le.trans hlu)
  have hstd := hM S (fun q hq => ⟨hp q hq, by
    have := (Finset.mem_Ico.mp (hsub hq)).1
    omega⟩) u v (by linarith) hv' (by
      intro q hq
      obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp (hsub hq)
      exact ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩)
  have hprod : 0 ≤ ∏ q ∈ S, (1-1/(q:ℝ))⁻¹ := by
    apply Finset.prod_nonneg
    intro q hq
    have hq5 : (5:ℝ)≤q := by exact_mod_cast hu.trans (Finset.mem_Ico.mp (hsub hq)).1
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))
  have hc : (∏ q ∈ S, (1-1/(q:ℝ))⁻¹) ≤ r * (1+K/Real.log 5) := by
    exact hstd.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (div_le_div_of_nonneg_left (by linarith) hl5 hlu) _) hr)
  have he : Real.exp (14/(u:ℝ)) ≤ Real.exp (14/5) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu')
  calc
    _ ≤ _ := crude_euler_comparison u v t hu huv S hsub hp
    _ ≤ (r*(1+K/Real.log 5))^2 * Real.exp (14/5) :=
      mul_le_mul (pow_le_pow_left₀ hprod hc 2) he (Real.exp_pos _).le (sq_nonneg _)
    _ = b*r^2 := by dsimp only [b]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private theorem interval_split (u w v t : ℕ) (huw : u≤w) (hwv : w≤v) :
    (∏ q ∈ primesBetween u v, (1-density q t)⁻¹) =
      (∏ q ∈ primesBetween u w, (1-density q t)⁻¹) *
      ∏ q ∈ primesBetween w v, (1-density q t)⁻¹ := by
  classical
  have he : primesBetween u v = primesBetween u w ∪ primesBetween w v := by
    ext q
    simp only [primesBetween,Finset.mem_filter,Finset.mem_Ico,Finset.mem_union]
    by_cases hp : q.Prime <;> simp [hp] <;> omega
  have hd : Disjoint (primesBetween u w) (primesBetween w v) := by
    apply Finset.disjoint_left.mpr
    intro q h₁ h₂
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1).2.not_ge
      (Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1).1
  rw [he, Finset.prod_union hd]

/-- Dimension-one bound through the full integer range. Its parameter depends
    at most linearly on the logarithm of the variance cutoff. -/
theorem typical_mertens_all :
    ∃ B C : ℝ, 1≤B ∧ 0≤C ∧ ∀ k : ℕ, 128≤k →
      ∃ E : Finset ℕ, E.card*k^8≤192*(16^k).primeCounting ∧
        ∀ t<16^k, t.Prime → t∉E → ∀ u v : ℕ, 5≤u → u≤v → v≤2^k →
          (∏ q ∈ primesBetween u v, (1-density q t)⁻¹) ≤
            Real.log v / Real.log u * (1+B*(Real.log ((k^12:ℕ):ℝ)+C)/Real.log u) := by
  obtain ⟨B,hB,hsmall⟩ := mertens_squared
  obtain ⟨C,hC,hlarge⟩ := typical_mertens_large
  refine ⟨B,C,hB,hC,?_⟩
  intro k hk
  obtain ⟨E,hcard,hE⟩ := hlarge k hk
  refine ⟨E,hcard,?_⟩
  intro t ht htp hout u v hu huv hv
  let W := k^12
  let L := fun n : ℕ => Real.log (n:ℝ)
  have hW : 5≤W := (by decide : 5≤128^12).trans (Nat.pow_le_pow_left hk 12)
  have pos (n : ℕ) (h : 5≤n) : 0<L n :=
    Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have mono (x y : ℕ) (hx : 5≤x) (hxy : x≤y) : L x≤L y :=
    Real.log_le_log (by exact_mod_cast (by omega : 0<x)) (by exact_mod_cast hxy)
  have hlu := pos u hu
  have hlv := pos v (hu.trans huv)
  have hlw := pos W hW
  have hratio := div_nonneg hlv.le hlu.le
  change _ ≤ L v/L u * (1+B*(L W+C)/L u)
  by_cases hWu : W≤u
  · apply (hE t ht htp hout u v hWu huv hv).trans
    have bc : C ≤ B*(L W+C) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hB) (add_nonneg hlw.le hC),hlw]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (div_le_div_of_nonneg_right bc hlu.le) _) hratio
  by_cases hvW : v≤W
  · apply (hsmall u v t hu huv).trans
    have hc := mono v W (hu.trans huv) hvW
    calc
      B*(L v/L u)^2 = L v/L u * (B*L v/L u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_right hC)) (by linarith : 0≤B)) hlu.le
        linarith only [this]) hratio
  have huw : u≤W := by omega
  have hwv : W≤v := by omega
  rw [interval_split u W v t huw hwv]
  have habove := hE t ht htp hout W v le_rfl hwv hv
  have hbelow := hsmall u W t hu huw
  have h0 : 0 ≤ ∏ q ∈ primesBetween W v, (1-density q t)⁻¹ := by
    apply Finset.prod_nonneg
    intro q hq
    have hq5 : 5≤q := hW.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
    have hp := (Finset.mem_filter.mp hq).2
    letI : Fact q.Prime := ⟨hp⟩
    unfold density
    rw [dif_pos hp]
    apply inv_nonneg.mpr
    apply sub_nonneg.mpr
    have : (5:ℝ)≤q := by exact_mod_cast hq5
    apply (div_le_one (by linarith : 0<(q:ℝ)-1)).mpr
    have htwo := Variance.roots_le_two (ZMod q) (t:ZMod q)
    linarith
  calc
    _ ≤ (B*(L W/L u)^2) * (L v/L W*(1+C/L W)) :=
      mul_le_mul hbelow habove h0 (mul_nonneg (by linarith) (sq_nonneg _))
    _ = L v/L u * (B*(L W+C)/L u) := by field_simp [hlu.ne',hlw.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hratio

end Kourovka2051

#print axioms Kourovka2051.typical_mertens_large
#print axioms Kourovka2051.mertens_squared
#print axioms Kourovka2051.typical_mertens_all
