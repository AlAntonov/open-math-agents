import UpperHalfAP
import MathlibNt.SieveTheory.LinearSieve.Richert.Richert1969Ordinary418Specialization

namespace Kourovka2051

open Distribution Variance
open MathlibNt.SieveTheory MathlibNt.SieveTheory.Richert1969
open MathlibNt.SieveTheory.BombieriVinogradov
open Filter

private theorem li_envelope : ∃ L : ℝ, 0≤L ∧ ∀ X y : ℕ, 2≤X → y≤X →
    |trueLogarithmicIntegral y| ≤ L*(X:ℝ) := by
  let A := LiuWeight.liuLogarithmicIntegralUpperConstant (2/Real.log 2)
  let L := A/Real.log 2 + |trueLogarithmicIntegral 0| + |trueLogarithmicIntegral 1|
  have ha : 0≤A := LiuWeight.liuLogarithmicIntegralUpperConstant_nonneg _
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0≤L := by dsimp [L]; positivity
  have hAL : A/Real.log 2≤L := by
    dsimp only [L]
    linarith [abs_nonneg (trueLogarithmicIntegral 0), abs_nonneg (trueLogarithmicIntegral 1)]
  refine ⟨L,hL,?_⟩
  intro X y hX hy
  have hX' : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have hXL : L≤L*(X:ℝ) := le_mul_of_one_le_right hL hX'
  by_cases hy₂ : 2≤y
  · have hy₂' : (2:ℝ)≤y := by exact_mod_cast hy₂
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hy₂'
    have hl : |trueLogarithmicIntegral y| ≤ A*(y:ℝ)/Real.log y :=
      LiuWeight.liuLogarithmicIntegral_abs_le _ hy₂'
    calc
      _ ≤ _ := hl
      _ ≤ A*(y:ℝ)/Real.log 2 := div_le_div_of_nonneg_left (by positivity) h₂ hlog
      _ = (A/Real.log 2)*y := by ring
      _ ≤ L*(X:ℝ) := mul_le_mul hAL (by exact_mod_cast hy) (by positivity) hL
  · have hy1 : y≤1 := by omega
    interval_cases y <;> apply le_trans _ hXL <;> dsimp only [L] <;>
      linarith [div_nonneg ha h₂.le,abs_nonneg (trueLogarithmicIntegral 0),abs_nonneg (trueLogarithmicIntegral 1)]

/-- Pointwise estimate at all positive moduli, including both exceptional
    initial endpoints in the maximal Bombieri–Vinogradov convention. -/
theorem prefix_envelope : ∃ A : ℝ, 0<A ∧ ∀ X d : ℕ, 2≤X → 1≤d → d≤X →
    (d:ℝ)*standardPrimeAPPrefixMaxError X d ≤ A*X*(1+Real.log X) := by
  obtain ⟨L,hL,hli⟩ := li_envelope
  let R := richertReciprocalTotientConstant
  have hR : 0≤R := richertReciprocalTotientConstant_pos.le
  refine ⟨2+L*R,by positivity,?_⟩
  intro X d hX hd hdX
  have hd' : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have hX' : (2:ℝ)≤X := by exact_mod_cast hX
  have hX0 : 0≤(X:ℝ) := by positivity
  have hlog : 0≤Real.log X := Real.log_nonneg (by linarith)
  have hphi := reciprocal_totient_le_richertConstant_log_div hX hd hdX
  have hphi' : (d:ℝ)*(1/(d.totient:ℝ)) ≤ R*Real.log X := by
    simpa [mul_comm] using (le_div_iff₀ hd').mp hphi
  let U := (2+L*R)*(X:ℝ)*(1+Real.log X)
  have hU : 0≤U := by dsimp only [U]; positivity
  change (d:ℝ)*standardPrimeAPPrefixMaxError X d≤U
  rw [mul_comm,← le_div_iff₀ hd']
  unfold standardPrimeAPPrefixMaxError
  apply Finset.max'_le
  intro v hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  have hyX : y≤X := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
  unfold standardPrimeAPMaxError
  dsimp only
  split
  · apply Finset.max'_le
    intro w hw
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hw
    apply (le_div_iff₀ hd').mpr
    have hcount : (d:ℝ)*(primesInAP y d l:ℝ) ≤ 2*(X:ℝ) := by
      exact_mod_cast (modulus_mul_primesInAP_le y d l hd).trans (by omega : y+d≤2*X)
    have hfrac : |trueLogarithmicIntegral y/(d.totient:ℝ)| * (d:ℝ) ≤ L*X*(R*Real.log X) := by
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg d.totient : (0:ℝ)≤d.totient)]
      calc
        _ = |trueLogarithmicIntegral y| * ((d:ℝ)*(1/d.totient)) := by ring
        _ ≤ _ := mul_le_mul (hli X y hX hyX) hphi' (by positivity) (by positivity)
    unfold standardPrimeAPError
    have hab := mul_le_mul_of_nonneg_right
      (abs_sub (primesInAP y d l:ℝ) (trueLogarithmicIntegral y/d.totient)) hd'.le
    rw [abs_of_nonneg (Nat.cast_nonneg (primesInAP y d l) : (0:ℝ)≤primesInAP y d l),add_mul] at hab
    dsimp only [U]
    nlinarith only [hab,hcount,hfrac,mul_nonneg hX0 hlog,mul_nonneg (mul_nonneg hL hR) hX0]
  · exact div_nonneg hU hd'.le

/-- Root-weighted maximal distribution error at the selected block level.
    Squaring keeps all logarithmic savings integral. -/
theorem weighted_block_error :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ t : ℕ, ∀ T : Finset ℕ,
      T⊆Finset.Icc 1 (blockLevel k) → (∀ d∈T, Squarefree d) →
      (∑ d ∈ T, (rho t d:ℝ)*(2*standardPrimeAPPrefixMaxError (16^k) d))^2 * (k:ℝ)^23 ≤
        C*((16^k:ℕ):ℝ)^2 := by
  obtain ⟨A,hA,henv⟩ := prefix_envelope
  obtain ⟨B,hB,hbv⟩ := block_bv40
  let L := Real.log 16
  have hL : 0<L := Real.log_pos (by norm_num)
  let C := Real.exp 16 * 4^16 * (2*A*(1+L)) * (2*B)/L^40
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [hbv,eventually_ge_atTop (5000:ℕ)] with k hb hk
  intro t T hT hsq
  let X := 16^k
  let M := primesBetween 2 (2^(4*k+1))
  let E := fun d => 2*standardPrimeAPPrefixMaxError X d
  have hk1 : 1≤k := by omega
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk1
  have hk0 : (0:ℝ)<k := by linarith
  have hX : 2≤X := (show 2≤k by omega).trans (Nat.lt_pow_self (by decide : 1<16)).le
  have hDX : blockLevel k ≤ X := by
    change 2^(97*(k/50+1))≤16^k
    rw [show (16:ℕ)=2^4 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hxlog : Real.log (X:ℝ) = (k:ℝ)*L := by simp [X,L,Real.log_pow]
  have he (d : ℕ) : 0≤E d := mul_nonneg (by norm_num) (standardPrimeAPPrefixMaxError_nonneg X d)
  have henv' (d : ℕ) (hd : d∈T) : (d:ℝ)*E d ≤ (2*A*(1+L))*(X:ℝ)*k := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (hT hd)
    have hh := henv X d hX hlo (hhi.trans hDX)
    rw [hxlog] at hh
    dsimp only [E]
    nlinarith only [hh,mul_nonneg (mul_nonneg hA.le (Nat.cast_nonneg X)) (sub_nonneg.mpr hk')]
  have hsmall (d : ℕ) (hd : d∈T) : d.primeFactors ⊆ M := by
    intro q hq
    obtain ⟨hp,hdvd,hd0⟩ := Nat.mem_primeFactors.mp hq
    have hqX := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd).trans ((Finset.mem_Icc.mp (hT hd)).2.trans hDX)
    have hpow : X=2^(4*k) := by simp [X,show (16:ℕ)=2^4 by decide,pow_mul]
    rw [hpow] at hqX
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le,hqX.trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))⟩,hp⟩
  have herr := root_weighted_error_sq t T M E ((2*A*(1+L))*(X:ℝ)*k) hsq hsmall
    (fun d _ => he d) (by positivity) henv'
  have hp := ordinary_root_product (4*k) (by omega)
  have hsum : ∑ d ∈ T, E d ≤ 2*B*(X:ℝ)/((k:ℝ)*L)^40 := by
    have h := hb T hT
    change ∑ d ∈ T, standardPrimeAPPrefixMaxError X d ≤ B*(X:ℝ)/(Real.log X)^(40:ℝ) at h
    rw [hxlog,show (40:ℝ)=(40:ℕ) by norm_num,Real.rpow_natCast] at h
    dsimp only [E]
    rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hh := herr.trans (mul_le_mul hp (mul_le_mul_of_nonneg_left hsum (by positivity))
    (mul_nonneg (by positivity) (Finset.sum_nonneg (fun d _ => he d))) (by positivity))
  change (∑ d ∈ T, (rho t d:ℝ)*E d)^2 * (k:ℝ)^23 ≤ C*(X:ℝ)^2
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0≤(k:ℝ)^23)).trans_eq
  dsimp only [C]
  push_cast
  field_simp [hk0.ne',hL.ne'] <;> ring

end Kourovka2051

#print axioms Kourovka2051.prefix_envelope
#print axioms Kourovka2051.weighted_block_error
