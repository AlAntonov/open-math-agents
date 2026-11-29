import UpperHalfProduct
import UpperHalfDistribution
import MathlibNt.SieveTheory.Switching.SuzukiPrimeSums

namespace Kourovka2051

open Distribution Variance MathlibNt.SieveTheory.SwitchingPrinciple

theorem prime_density_eq (q t : ℕ) (hq : q.Prime) :
    rootDensity t q = density q t := by
  letI : Fact q.Prime := ⟨hq⟩
  change (rho t q:ℝ)/q.totient = _
  simp [density,hq,rho,hq.ne_zero,Nat.totient_prime hq,Nat.cast_sub hq.one_le,
    roots,rootSet,Finset.sum_ite]

private theorem active_spec {q t z : ℕ} (h : q∈activePrimes t z) :
    5≤q ∧ q<z ∧ q.Prime := by
  obtain ⟨⟨hlt,hp⟩,hpos,hr⟩ : (q<z ∧ q.Prime) ∧ 0<rho t q ∧ rho t q<q.totient := by
    simpa only [activePrimes,Finset.mem_filter,Finset.mem_range] using h
  refine ⟨?_,hlt,hp⟩
  by_contra! hsmall
  interval_cases q <;> try norm_num at hp
  · norm_num at hr
    omega
  · have h3 : ∀ s : ZMod 3,
        ((Finset.univ.filter (fun x : ZMod 3 => 1+x*(s-x)=0)).card) ≠ 1 := by decide
    have h3' : rho t 3 ≠ 1 := by simpa [rho,rootSet] using h3 (t:ZMod 3)
    rw [show Nat.totient 3=2 by decide] at hr
    omega

private theorem prime_factor_one_le (q t : ℕ) (hp : q.Prime) (h5 : 5≤q) :
    1≤(1-density q t)⁻¹ := by
  letI : Fact q.Prime := ⟨hp⟩
  have hq : (5:ℝ)≤q := by exact_mod_cast h5
  have hr := roots_le_two (ZMod q) (t:ZMod q)
  have hr0 : 0≤roots (ZMod q) (t:ZMod q) :=
    Finset.sum_nonneg (fun p _ => by split <;> norm_num)
  unfold density
  rw [dif_pos hp]
  apply (one_le_inv₀ (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))).mpr
  linarith only [div_nonneg hr0 (by linarith : 0≤(q:ℝ)-1)]

/-- Transfer the integer Euler-product estimate to the real-endpoint condition
    in the uniform lower linear sieve, including endpoints outside its support. -/
theorem dimension_of_integer_products (t z Z : ℕ) (hz : z≤Z) (P : Finset ℕ) (mass A : ℝ)
    (hA : 0≤A)
    (hprod : ∀ u v : ℕ, 5≤u → u≤v → v≤Z →
      (∏ q ∈ primesBetween u v, (1-density q t)⁻¹) ≤
      Real.log v/Real.log u*(1+A/Real.log u)) :
    HasDimensionOneLocalProductBound (quadraticSieve t z P mass) (2*A+Real.log 2) := by
  let S := quadraticSieve t z P mass
  have hpf : S.prodPrimes.primeFactors = activePrimes t z :=
    Nat.primeFactors_prod (fun q hq => (active_spec hq).2.2)
  intro a b ha hab
  let T := S.prodPrimes.primeFactors.filter (fun q : ℕ => a≤(q:ℝ) ∧ (q:ℝ)<b)
  let u := max 5 ⌈a⌉₊
  let v := min z ⌈b⌉₊
  have hu5 : 5≤u := le_max_left _ _
  have hvZ : v≤Z := (min_le_left _ _).trans hz
  have hU : a≤(u:ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast (le_max_right 5 ⌈a⌉₊))
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hla : Real.log 2≤Real.log a := Real.log_le_log (by norm_num) ha
  have hla0 := h2.trans_le hla
  have hlab := Real.log_le_log (by linarith : 0<a) hab
  have hratio : 1≤Real.log b/Real.log a := (one_le_div hla0).mpr hlab
  have hk : 0≤(2*A+Real.log 2)/Real.log a := div_nonneg (by linarith) hla0.le
  have hsub : T ⊆ primesBetween u v := by
    intro q hq
    obtain ⟨hs,haq,hqb⟩ := Finset.mem_filter.mp hq
    obtain ⟨h5,hzq,hp⟩ := active_spec (hpf ▸ hs)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨max_le h5 (Nat.ceil_le.mpr haq),lt_min hzq (Nat.lt_ceil.mpr hqb)⟩,hp⟩
  change (∏ q ∈ T, (1-S.nu q)⁻¹) ≤ _
  by_cases huv : u≤v
  · have hcoef : (∏ q ∈ T, (1-S.nu q)⁻¹) = ∏ q ∈ T, (1-density q t)⁻¹ := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [show S.nu q = density q t from prime_density_eq q t (Finset.mem_filter.mp (hsub hq)).2]
    rw [hcoef]
    have hone (q : ℕ) (hq : q∈primesBetween u v) : 1≤(1-density q t)⁻¹ :=
      prime_factor_one_le q t (Finset.mem_filter.mp hq).2
        (hu5.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1)
    apply le_trans (Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q hq => zero_le_one.trans (hone q (hsub hq))) (fun q hq _ => hone q hq))
    apply (hprod u v hu5 huv hvZ).trans
    have haU := Real.log_le_log (by linarith : 0<a) hU
    have hv2 : (v:ℝ) ≤ b*2 := by
      have hmin : (v:ℝ) ≤ ⌈b⌉₊ := by exact_mod_cast (min_le_right z ⌈b⌉₊)
      linarith [Nat.ceil_lt_add_one (by linarith : 0≤b)]
    have hvpos : 0<(v:ℝ) := by exact_mod_cast (by omega : 0<v)
    have hlv : Real.log v≤Real.log b+Real.log 2 := by
      simpa [Real.log_mul (by linarith : b≠0) (by norm_num : (2:ℝ)≠0)] using
        Real.log_le_log hvpos hv2
    have hlb := hla0.trans_le hlab
    have hu0 := hla0.trans_le haU
    have h1 : Real.log v/Real.log u ≤ (Real.log b+Real.log 2)/Real.log a :=
      (div_le_div_of_nonneg_right hlv hu0.le).trans
        (div_le_div_of_nonneg_left (by linarith) hla0 haU)
    have h2' := div_le_div_of_nonneg_left hA hla0 haU
    have hs : 0≤Real.log b-Real.log a := sub_nonneg.mpr hlab
    have hlog : 0≤Real.log b-Real.log 2 := by linarith
    calc
      _ ≤ ((Real.log b+Real.log 2)/Real.log a)*(1+A/Real.log a) :=
        mul_le_mul h1 (add_le_add_right h2' 1) (by positivity)
          (div_nonneg (by linarith) hla0.le)
      _ ≤ _ := by
        field_simp [hla0.ne']
        nlinarith only [mul_nonneg hs h2.le,mul_nonneg hA hlog]
  · have hem : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub hq)).1
      omega)
    rw [hem,Finset.prod_empty]
    exact one_le_mul_of_one_le_of_one_le hratio (by linarith)

/-- One dimension constant works uniformly in the carrier, mass and all
    real endpoints, outside a single exceptional set in each block. -/
theorem typical_dimension_one :
    ∃ B C : ℝ, 1≤B ∧ 0≤C ∧ ∀ k : ℕ, 128≤k →
      ∃ E : Finset ℕ, E.card*k^8≤192*(16^k).primeCounting ∧
        ∀ t<16^k, t.Prime → t∉E → ∀ z≤2^k, ∀ P : Finset ℕ, ∀ mass : ℝ,
          HasDimensionOneLocalProductBound (quadraticSieve t z P mass)
            (2*(B*(Real.log ((k^12:ℕ):ℝ)+C))+Real.log 2) := by
  obtain ⟨B,C,hB,hC,h⟩ := typical_mertens_all
  refine ⟨B,C,hB,hC,?_⟩
  intro k hk
  obtain ⟨E,hcard,hE⟩ := h k hk
  refine ⟨E,hcard,?_⟩
  intro t ht hp hout z hz P mass
  have hW : 1≤k^12 := Nat.one_le_pow _ _ (by omega)
  have hlog : 0≤Real.log ((k^12:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast hW)
  exact dimension_of_integer_products t z (2^k) hz P mass _
    (mul_nonneg (by linarith) (add_nonneg hlog hC)) (hE t ht hp hout)

end Kourovka2051

#print axioms Kourovka2051.dimension_of_integer_products
#print axioms Kourovka2051.typical_dimension_one
