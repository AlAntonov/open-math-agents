import UpperHalfMain
import UpperHalfError

namespace Kourovka2051

open Distribution MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.BombieriVinogradov
open Filter

private theorem compare_scales {X k m s e c a H : ℝ}
    (hX : 0<X) (hk : 0<k) (hc : 0<c) (ha : 0<a)
    (hm : a*X≤m*k^4) (hs : c≤s*k^2)
    (he : e^2*k^23≤H*X^2) (hsep : H<(a*c)^2*k^11) :
    e<m*s := by
  have hms : a*c*X ≤ m*s*k^6 := by
    calc
      _ = (a*X)*c := by ring
      _ ≤ (m*k^4)*(s*k^2) := mul_le_mul hm hs hc.le ((mul_pos ha hX).le.trans hm)
      _ = _ := by ring
  by_contra! hn
  have hx : a*c*X ≤ e*k^6 := hms.trans (mul_le_mul_of_nonneg_right hn (by positivity))
  have hsq := pow_le_pow_left₀ (by positivity : 0≤a*c*X) hx 2
  have h₁ := mul_le_mul_of_nonneg_right hsq (by positivity : 0≤k^11)
  have h₂ := mul_lt_mul_of_pos_right hsep (sq_pos_of_pos hX)
  have h₃ : (a*c)^2*k^11*X^2 ≤ e^2*k^23 := by
    calc
      _ = (a*c*X)^2*k^11 := by ring
      _ ≤ _ := h₁
      _ = _ := by ring
  exact (not_lt_of_ge (h₃.trans he)) h₂

private theorem scaled_mass {k t : ℕ} (hk : 1≤k) (ht : 8≤t) (htX : t≤16^k)
    (hlarge : 16^k≤t*k^3) :
    (1/(8*Real.log 16))*((16^k:ℕ):ℝ) ≤ intervalMass t*(k:ℝ)^4 := by
  let L := Real.log 16
  have hL : 0<L := Real.log_pos (by norm_num)
  have hk0 : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have h := interval_mass_lower t (16^k) ht htX
  have hlog : Real.log (((16^k:ℕ):ℝ))=(k:ℝ)*L := by simp [L,Real.log_pow]
  rw [hlog] at h
  have ht' := (div_le_iff₀ (by positivity : 0<8*((k:ℝ)*L))).mp h
  have hX : (((16^k:ℕ):ℝ))≤(t:ℝ)*k^3 := by exact_mod_cast hlarge
  have hl := hX.trans (mul_le_mul_of_nonneg_right ht' (by positivity : 0≤(k:ℝ)^3))
  change (1/(8*L))*_≤_
  rw [one_div,←div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  exact hl.trans_eq (by ring)

private theorem witness_of_scaled_bounds {k t : ℕ} (hk : 5000≤k)
    (ht : t<16^k) (hp : t.Prime) (ht8 : 8≤t) (hlarge : 16^k≤t*k^3)
    {c H : ℝ} (hc : 0<c)
    (hsep : H<((1/(8*Real.log 16))*c)^2*(k:ℝ)^11)
    (hmain : ∀ P : Finset ℕ, ∀ mass : ℝ,
      let S := quadraticSieve t (blockCutoff k) P mass
      c≤S.mainSum (lowerRosserWeight S.prodPrimes (blockLevel k))*(k:ℝ)^2)
    (herr : ∀ T : Finset ℕ, T⊆Finset.Icc 1 (blockLevel k) → (∀ d∈T, Squarefree d) →
      (∑ d ∈ T, (rho t d:ℝ)*(2*standardPrimeAPPrefixMaxError (16^k) d))^2*(k:ℝ)^23 ≤
        H*((16^k:ℕ):ℝ)^2) : HasEightWitness t := by
  let X := 16^k
  let z := blockCutoff k
  let D := blockLevel k
  let P := upperPrimes t
  let m := intervalMass t
  let S := quadraticSieve t z P m
  let mu := lowerRosserWeight S.prodPrimes D
  let T := S.prodPrimes.divisors.filter (fun d => d<D)
  let e := ∑ d ∈ T, (rho t d:ℝ)*(2*standardPrimeAPPrefixMaxError X d)
  have hT : T ⊆ Finset.Icc 1 D := fun d hd => Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2.le⟩
  have hsquare (d) (hd : d∈T) : Squarefree d :=
    S.prodPrimes_squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
  have herr' : e^2*(k:ℝ)^23≤H*(X:ℝ)^2 := herr T hT hsquare
  have hsc : c≤S.mainSum mu*(k:ℝ)^2 := hmain P m
  have hs : e<m*S.mainSum mu := compare_scales
    (show 0<(X:ℝ) by dsimp only [X]; positivity)
    (show 0<(k:ℝ) by exact_mod_cast (by omega : 0<k)) hc
    (show 0<1/(8*Real.log (16:ℝ)) by positivity)
    (scaled_mass (by omega) ht8 ht.le hlarge) hsc herr' hsep
  have hzD : z≤D := by
    unfold z D blockCutoff blockLevel
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have lower : m*S.mainSum mu-e ≤ S.siftedSum := quadratic_rosser_prefix_lower X t z D ht.le hzD
  have hrough : X^23≤z^100 := by
    unfold X z blockCutoff
    rw [show (16:ℕ)=2^4 by decide,←pow_mul,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact eight_of_positive_upper_half_sieve (X:=X) (t:=t) (z:=z)
    (Nat.one_lt_pow (by omega : k≠0) (by decide)) hp (by omega) (ht.le.trans (by omega)) hrough P m
    (by
      intro p h
      obtain ⟨hr,hp',hhalf,_⟩ := Finset.mem_filter.mp h
      exact ⟨hp',Finset.mem_range.mp hr,hhalf⟩) ((sub_pos.mpr hs).trans_le lower)

private theorem true_failure_count {k : ℕ} (hk : 5000≤k) (E : Finset ℕ)
    (hcard : E.card*k^8≤192*(16^k).primeCounting)
    (hgood : ∀ t<16^k, t.Prime → 8≤t → 16^k≤t*k^3 → t∉E → HasEightWitness t) :
    (badThrough (16^k)).card*k^3≤204*16^k := by
  classical
  let X := 16^k
  let T := Finset.range (X/k^3+9)
  have hsub : badThrough X ⊆ E ∪ T ∪ {X} := by
    intro t h
    obtain ⟨ht,hp,hbad⟩ := Finset.mem_filter.mp h
    have htX : t≤X := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    by_cases heq : t=X
    · exact Finset.mem_union_right _ (by simpa using heq)
    apply Finset.mem_union_left
    by_cases he : t∈E
    · exact Finset.mem_union_left _ he
    apply Finset.mem_union_right
    apply Finset.mem_range.mpr
    by_contra! hlarge
    have hlt : X < t*k^3 := (Nat.div_lt_iff_lt_mul (by positivity : 0<k^3)).mp (by omega)
    have ht8 := (show 8≤9 by decide).trans ((Nat.le_add_left 9 (X/k^3)).trans hlarge)
    exact hbad (hgood t (lt_of_le_of_ne htX heq) hp ht8 hlt.le he)
  have htotal := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hinner := Finset.card_union_le E T
  simp only [T,Finset.card_range,Finset.card_singleton] at htotal hinner
  have hk1 : 1≤k := by omega
  have hcnt (n : ℕ) : n.primeCounting≤n := by
    induction n with
    | zero => decide
    | succ n ih =>
      change Nat.count Nat.Prime ((n+1)+1)≤n+1
      change Nat.count Nat.Prime (n+1)≤n at ih
      rw [Nat.count_succ]
      split <;> omega
  have hE : E.card*k^3≤192*X := (Nat.mul_le_mul_left E.card
    (Nat.pow_le_pow_right hk1 (by decide : 3≤8))).trans (hcard.trans (Nat.mul_le_mul_left _ (hcnt X)))
  have hsmall : k^3≤X :=
    ((Nat.pow_le_pow_right hk1 (by decide : 3≤12)).trans (Variance.polylog_cutoff k (by omega))).trans
      (Nat.pow_le_pow_left (by decide) k)
  have htot : (badThrough X).card≤E.card+(X/k^3)+10 := by omega
  have h := Nat.mul_le_mul_right (k^3) htot
  simp only [Nat.add_mul] at h
  have hdiv := Nat.div_mul_le_self X (k^3)
  change (badThrough X).card*k^3≤204*X
  omega

/-- Among prime targets, the relative density of those without a prime
    in the upper half giving at most eight prime factors, counted with
    multiplicity, tends to zero. -/
theorem almost_all_prime_eight : AlmostAllPrimeEight := by
  obtain ⟨c,hc,hmain⟩ := typical_main_scale
  obtain ⟨H,hH,herr⟩ := weighted_block_error
  let g := (1/(8*Real.log (16:ℝ)))*c
  have hg : 0<g := by dsimp only [g]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (H/g^2)
  have hblock : ∀ᶠ k : ℕ in atTop, (badThrough (16^k)).card*k^3≤204*16^k := by
    filter_upwards [hmain,herr,eventually_ge_atTop (5000:ℕ),eventually_ge_atTop n]
      with k hm he hk hnk
    obtain ⟨E,hcard,hE⟩ := hm
    apply true_failure_count hk E hcard
    intro t ht hp ht8 hlarge hout
    have hk' : (1:ℝ)≤k := by exact_mod_cast (by omega : 1≤k)
    have hkp : (k:ℝ)≤(k:ℝ)^11 := by
      simpa using pow_le_pow_right₀ hk' (show 1≤11 by decide)
    have hsep : H<g^2*(k:ℝ)^11 := by
      have h := (div_lt_iff₀ (sq_pos_of_pos hg)).mp
        (hn.trans_le ((show (n:ℝ)≤k by exact_mod_cast hnk).trans hkp))
      simpa [mul_comm] using h
    exact witness_of_scaled_bounds hk ht hp ht8 hlarge hc hsep (hE t ht hp hout) (he t)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hblock
  exact density_of_block_counts 204 K hK

end Kourovka2051

#print axioms Kourovka2051.almost_all_prime_eight
