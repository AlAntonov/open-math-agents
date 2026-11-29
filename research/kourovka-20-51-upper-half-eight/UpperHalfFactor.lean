import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965Section13HatSource
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiUpperSourcePTail

namespace Kourovka2051

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

/-- The canonical lower factor of the actual Suzuki comparison is positive
    at the exact ratio of the two block exponents used for this quadratic. -/
theorem lower_factor_pos : 0 < suzukiContinuousLowerFactor (97/46) := by
  have hs₂ : (2:ℝ) ≤ 97/46 := by norm_num
  have hs₄ : (97/46:ℝ) ≤ 4 := by norm_num
  rw [suzukiContinuousLowerFactor,suzukiContinuousLowerTail,
    one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract hs₂ hs₄,
    suzukiLowerSieveFactorFirstInterval_eq_log hs₂ hs₄,
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]
  exact div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by norm_num)

end Kourovka2051

#print axioms Kourovka2051.lower_factor_pos
