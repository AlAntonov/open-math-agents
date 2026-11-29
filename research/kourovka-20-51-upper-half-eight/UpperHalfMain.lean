import UpperHalfLocal
import UpperHalfFactor
import UpperHalfAP
import MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiLemma147JurkatRichertInterval

namespace Kourovka2051

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
open JurkatRichert1965ChenGammaOneQOne Distribution
open Filter
open scoped Topology

theorem block_support_sizes {k : ℕ} (hk : 5000≤k) :
    2≤blockLevel k ∧ 2≤blockCutoff k ∧ blockCutoff k≤2^k ∧
    (k:ℝ)*Real.log 2 ≤ Real.log (blockLevel k) := by
  have hd : k≤97*(k/50+1) := by omega
  have h2 (n : ℕ) (hn : 1≤n) : 2≤2^n := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) hn
  refine ⟨h2 _ (by omega),h2 _ (by omega),Nat.pow_le_pow_right (by decide) (by omega),?_⟩
  simp only [blockLevel,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Real.log_nonneg (by norm_num))

private theorem log_level_tendsto :
    Tendsto (fun k : ℕ => Real.log (blockLevel k)) atTop atTop := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ)<2))
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [eventually_ge_atTop (5000:ℕ)] with k hk
  exact (block_support_sizes hk).2.2.2

private theorem sigma_legal : ∀ᶠ k : ℕ in atTop,
    (97/46:ℝ)≤sourceSigma (blockLevel k) 16 := by
  have hloglog := Real.tendsto_log_atTop.comp log_level_tendsto
  filter_upwards [log_level_tendsto.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop (97/46:ℝ),eventually_ge_atTop (5000:ℕ)] with k h1 h2 hk
  have hd : (0:ℝ)<blockLevel k := by exact_mod_cast (by have := (block_support_sizes hk).1; omega : 0<blockLevel k)
  have hinner : Real.log (blockLevel k) ≤ Real.log (27*(blockLevel k:ℝ)) := Real.log_le_log hd (by linarith)
  have houter := Real.log_le_log (by linarith : 0<Real.log (blockLevel k)) hinner
  change (97/46:ℝ)≤Real.log (Real.log (blockLevel k)) at h2
  unfold sourceSigma
  have hpow : 1≤(Real.log (blockLevel k))^(1/(16:ℝ)) :=
    Real.one_le_rpow h1 (by norm_num)
  exact (h2.trans houter).trans (le_mul_of_one_le_left (by linarith) hpow)

private theorem exp_sqrt_bound {x A B : ℝ} (hx : 1≤x) (hA : 0≤A) (hB : 0≤B) :
    Real.exp (Real.sqrt (A*Real.log x+B)) ≤ Real.exp (A+B+1)*x^(1/4:ℝ) := by
  have hl := Real.log_nonneg hx
  have hsq := Real.sq_sqrt (add_nonneg (mul_nonneg hA hl) hB)
  have h0 := Real.sqrt_nonneg (A*Real.log x+B)
  have hs : Real.sqrt (A*Real.log x+B) ≤ A+B+1+(Real.log x)*(1/4) := by
    nlinarith only [hsq,h0,hl,hA,hB,sq_nonneg (Real.log x/4-A),sq_nonneg B,
      mul_nonneg hA hB,mul_nonneg hl hB]
  rw [Real.rpow_def_of_pos (by linarith : 0<x),←Real.exp_add]
  exact Real.exp_le_exp.mpr hs

private theorem envelope_bound :
    ∃ H : ℝ, 0≤H ∧ ∀ D : ℕ, 1≤Real.log D → ∀ n : ℕ,
      errorEnvelope jr1965Section13HatLayers (2*n) D 16 (97/46) ≤ H := by
  let s : ℝ := 97/46
  let L := jr1965Section13HatLayers
  let h := s^(L.kappaHat-1+1) * L.T .minus s
  let m := (1+s^(16:ℝ))^s
  have hs : 0<s := by norm_num [s]
  have hm : 0≤m := by dsimp only [m]; positivity
  refine ⟨m*|h|,mul_nonneg hm (abs_nonneg _),?_⟩
  intro D hD n
  have hd : 0<Real.log D := by linarith
  have hbase : 1+s^(16:ℝ)/Real.log D ≤ 1+s^(16:ℝ) :=
    add_le_add_right (div_le_self (by positivity) hD) _
  have hp : (1+s^(16:ℝ)/Real.log D)^s ≤ m := Real.rpow_le_rpow (by positivity) hbase hs.le
  unfold errorEnvelope
  rw [ErrorSign.ofDepth_of_even (even_two_mul n),mul_assoc]
  exact (mul_le_mul_of_nonneg_left (le_abs_self h) (by positivity)).trans
    (mul_le_mul_of_nonneg_right hp (abs_nonneg h))

/-- Uniform decay of Suzuki's explicit error for a dimension constant
    linear in log k. This includes every adaptive even depth in the block. -/
theorem block_suzuki_error {A B C : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      C*Real.exp (Real.sqrt (A*Real.log k+B)) *
        errorEnvelope jr1965Section13HatLayers (2*n) (blockLevel k) 16 (97/46) *
        (Real.log (blockLevel k))^(-(1/2):ℝ) ≤ suzukiContinuousLowerFactor (97/46)/2 := by
  obtain ⟨H,hH,hbound⟩ := envelope_bound
  let F := C*Real.exp (A+B+1)*H*(Real.log 2)^(-(1/2):ℝ)
  have hlim : Tendsto (fun k : ℕ => F*(k:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=F)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop)
  have hpos := lower_factor_pos
  filter_upwards [eventually_ge_atTop (5000:ℕ),log_level_tendsto.eventually_ge_atTop 1,
    hlim.eventually_le_const (show 0<suzukiContinuousLowerFactor (97/46)/2 by linarith)] with k hk hD herr
  intro n
  have hk1 : (1:ℝ)≤k := by exact_mod_cast (by omega : 1≤k)
  have hk0 : (0:ℝ)<k := by linarith
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl := (block_support_sizes hk).2.2.2
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hk0 h₂) hl (by norm_num : -(1/2:ℝ)≤0)
  have he := exp_sqrt_bound hk1 hA hB
  have hscaled := mul_le_mul_of_nonneg_left (hbound _ hD n)
    (mul_nonneg hC (Real.exp_pos (Real.sqrt (A*Real.log k+B))).le)
  have htop := hscaled.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) hH)
  apply le_trans (mul_le_mul htop hpow (Real.rpow_nonneg (by linarith) _) (by positivity)) _
  apply le_trans _ herr
  dsimp only [F]
  rw [Real.mul_rpow hk0.le h₂.le]
  have heq : (k:ℝ)^(1/4:ℝ)*(k:ℝ)^(-(1/2):ℝ) = (k:ℝ)^(-(1/4):ℝ) := by
    rw [←Real.rpow_add hk0]; norm_num
  rw [←heq]
  ring_nf <;> exact le_rfl

/-- Uniform Suzuki lower bound specialized to the actual quadratic sieve
    at its exact block exponents. The absolute constant precedes every sieve
    parameter and every target. -/
theorem uniform_quadratic_main :
    ∃ C : ℝ, 3≤C ∧ ∀ D z t : ℕ, ∀ P : Finset ℕ, ∀ mass K : ℝ,
      let S := quadraticSieve t z P mass
      let N := 2*((suzukiSupportedBelow S z).card+1)
      2≤D → 2≤z → ⌈(D:ℝ)^(1/(97/46):ℝ)⌉₊=z →
      2≤K → HasDimensionOneLocalProductBound S K →
      (97/46:ℝ)≤sourceSigma (D:ℝ) 16 →
      suzukiVProduct S z *
        (suzukiContinuousLowerFactor (97/46) -
          C*Real.exp (Real.sqrt K)*errorEnvelope jr1965Section13HatLayers N D 16 (97/46)*
            (Real.log D)^(-(1/2):ℝ)) ≤ S.mainSum (lowerRosserWeight S.prodPrimes D) := by
  obtain ⟨c,hc,h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract
      (show SuzukiClaim145SourceParameters (16:ℝ) (1/2:ℝ) (7:ℝ) by constructor <;> norm_num)
  obtain ⟨_,_,C,_,_,hC,hlower⟩ := h c le_rfl
  refine ⟨C,hC,?_⟩
  intro D z t P mass K S N hD hz hr hK hdim hSigma
  have hz' : 2≤⌈(D:ℝ)^(1/(97/46):ℝ)⌉₊ := hr.symm ▸ hz
  have hl := hlower S K hK hdim D hD (97/46) (by norm_num) hSigma hz'
  dsimp only at hl
  rw [hr] at hl
  have hprime (q : ℕ) (hq : q∈activePrimes t z) : q<z ∧ q.Prime := by
    unfold activePrimes at hq
    simpa only [Finset.mem_filter,Finset.mem_range] using (Finset.mem_filter.mp hq).1
  have hpf : S.prodPrimes.primeFactors = activePrimes t z :=
    Nat.primeFactors_prod (fun q hq => (hprime q hq).2)
  have hs : suzukiSupportedBelow S z=S.prodPrimes.primeFactors := by
    apply Finset.filter_eq_self.mpr
    intro q hq
    exact (hprime q (hpf ▸ hq)).1
  exact hl.trans_eq ((congrArg (lowerRosserSetDensitySum S.nu D) hs).trans
    (mainSum_lowerRosserWeight_eq_setDensitySum S D).symm)

private theorem volume_lower {k z : ℕ} (hk : 1≤k) (hz : 2≤z) (hzk : z≤2^k)
    (S : BoundingSieve) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hdim : HasDimensionOneLocalProductBound S (A*Real.log k+B)) :
    1≤suzukiVProduct S z*((1+(A+B)/Real.log 2)*(k:ℝ)^2) := by
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hk0 : 0<(k:ℝ) := by linarith
  have hlogk := Real.log_nonneg hk'
  have hv := suzukiVProduct_pos S (z:ℝ)
  have hl := hdim 2 z le_rfl (by exact_mod_cast hz)
  have he : S.prodPrimes.primeFactors.filter (fun p : ℕ => (2:ℝ)≤p ∧ (p:ℝ)<z) =
      S.prodPrimes.primeFactors.filter (fun p : ℕ => (p:ℝ)<z) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,_,hzp⟩; exact ⟨hp,hzp⟩
    · rintro ⟨hp,hzp⟩; exact ⟨hp,by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le,hzp⟩
  rw [he,Finset.prod_inv_distrib] at hl
  change (suzukiVProduct S z)⁻¹ ≤ _ at hl
  have hlogz : Real.log (z:ℝ)/Real.log 2 ≤ k := by
    apply (div_le_iff₀ h₂).mpr
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0<z))
      (show (z:ℝ)≤(2:ℝ)^k by exact_mod_cast hzk)
    simpa [Real.log_pow] using h
  have hKK : A*Real.log k+B≤(A+B)*k := by
    nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk0) hA,
      mul_nonneg hB (sub_nonneg.mpr hk'),hA]
  have hKK' := div_le_div_of_nonneg_right hKK h₂.le
  have hbig : 1+(A*Real.log k+B)/Real.log 2 ≤ (1+(A+B)/Real.log 2)*k := by
    calc
      _ ≤ (k:ℝ)+((A+B)*k)/Real.log 2 := add_le_add hk' hKK'
      _ = _ := by ring
  have hinv := hl.trans (mul_le_mul hlogz hbig (by positivity) hk0.le)
  have hmul := mul_le_mul_of_nonneg_left hinv hv.le
  rw [mul_inv_cancel₀ hv.ne'] at hmul
  exact hmul.trans_eq (by ring)

private theorem scaled_main {f V m L r : ℝ} (hf : 0<f) (hL : 0<L) (hr : 0≤r)
    (hv : 1≤V*(L*r)) (hm : V*(f/2)≤m) : (f/2)/L≤m*r := by
  apply (div_le_iff₀ hL).mpr
  have h1 := mul_le_mul_of_nonneg_right hv (by linarith : 0≤f/2)
  have h2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hr hL.le)
  nlinarith only [h1,h2]

/-- Outside an explicit proportion of exceptions, the normalized main sum
    is bounded below by a positive constant times k⁻². -/
theorem typical_main_scale :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ,
      E.card*k^8≤192*(16^k).primeCounting ∧
      ∀ t<16^k, t.Prime → t∉E → ∀ P : Finset ℕ, ∀ mass : ℝ,
        let S := quadraticSieve t (blockCutoff k) P mass
        c≤S.mainSum (lowerRosserWeight S.prodPrimes (blockLevel k))*(k:ℝ)^2 := by
  obtain ⟨b,d,hb,hd,hlocal⟩ := typical_dimension_one
  obtain ⟨C,hC,hmain⟩ := uniform_quadratic_main
  let A := 24*b
  let B := 2+2*b*d+Real.log 2
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0≤A := by dsimp only [A]; linarith
  have hb' : 2≤B := by dsimp only [B]; nlinarith [mul_nonneg (by linarith : 0≤b) hd]
  have hb0 : 0≤B := by linarith
  let L := 1+(A+B)/Real.log 2
  have hL : 0<L := by dsimp only [L]; positivity
  let f := suzukiContinuousLowerFactor (97/46)
  have hf : 0<f := lower_factor_pos
  refine ⟨(f/2)/L,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (5000:ℕ),sigma_legal,block_suzuki_error ha hb0 (by linarith : 0≤C)]
    with k hk hSigma herr
  obtain ⟨E,hcard,hE⟩ := hlocal k (by omega)
  refine ⟨E,hcard,?_⟩
  intro t ht hp he P mass S
  let z := blockCutoff k
  let D := blockLevel k
  let K := A*Real.log k+B
  have hlk : 0≤Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1≤k))
  have hK : 2≤K := by dsimp only [K]; linarith only [mul_nonneg ha hlk,hb']
  obtain ⟨hD,hz,hzk,_⟩ := block_support_sizes hk
  have hraw := hE t ht hp he z hzk P mass
  have hdim : HasDimensionOneLocalProductBound S K := by
    intro u v hu huv
    apply (hraw u v hu huv).trans
    have hu0 : 0<Real.log u := Real.log_pos (by linarith)
    have hv0 : 0≤Real.log v := Real.log_nonneg (by linarith)
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hv0 hu0.le)
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hu0.le
    simp only [K,A,B,Nat.cast_pow,Real.log_pow]
    push_cast
    linarith
  let n := (suzukiSupportedBelow S z).card+1
  have hlow := hmain D z t P mass K hD hz (rounded_cutoff k) hK hdim hSigma
  have hv := suzukiVProduct_pos S (z:ℝ)
  have hh := herr n
  have hmain' : suzukiVProduct S z*(f/2) ≤ S.mainSum (lowerRosserWeight S.prodPrimes D) := by
    apply le_trans _ hlow
    apply mul_le_mul_of_nonneg_left _ hv.le
    change f/2 ≤ f-_
    linarith only [hh]
  have hV := volume_lower (S:=S) (by omega : 1≤k) hz hzk ha hb0 hdim
  change 1≤suzukiVProduct S z*(L*(k:ℝ)^2) at hV
  exact scaled_main hf hL (sq_nonneg (k:ℝ)) hV hmain'

end Kourovka2051

#print axioms Kourovka2051.uniform_quadratic_main
#print axioms Kourovka2051.typical_main_scale
