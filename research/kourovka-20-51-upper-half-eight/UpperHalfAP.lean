import UpperHalfRosser
import MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional

namespace Kourovka2051

open MathlibNt.SieveTheory.BombieriVinogradov
open MathlibNt.SieveTheory.LinearSieve Distribution
open Filter

noncomputable def intervalMass (t : ℕ) : ℝ :=
  trueLogarithmicIntegral (3*t/4 : ℕ) - trueLogarithmicIntegral (t/2 : ℕ)

theorem interval_mass_lower (t X : ℕ) (ht : 8≤t) (htX : t≤X) :
    (t:ℝ)/(8*Real.log X) ≤ intervalMass t := by
  let a : ℝ := (t/2:ℕ)
  let b : ℝ := (3*t/4:ℕ)
  have ha : 2≤a := by dsimp only [a]; exact_mod_cast (by omega : 2≤t/2)
  have hab : a≤b := by dsimp only [a,b]; exact_mod_cast (by omega : t/2≤3*t/4)
  have hX : b≤X := by dsimp only [b]; exact_mod_cast (by omega : 3*t/4≤X)
  have hwidth : (t:ℝ)≤8*(b-a) := by
    have hw : t+8*(t/2)≤8*(3*t/4) := by omega
    have hw' : (t:ℝ)+8*a≤8*b := by dsimp only [a,b]; exact_mod_cast hw
    linarith
  have hl : 0<Real.log X := Real.log_pos (by linarith)
  have hi := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable_of_two_le ha hab
  have hjoin := intervalIntegral.integral_add_adjacent_intervals
    (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable ha) hi
  have hmono : (∫ _ in a..b, 1/Real.log (X:ℝ)) ≤ ∫ x in a..b, 1/Real.log x := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    intro x hx
    exact one_div_le_one_div_of_le (Real.log_pos (by linarith [hx.1])) (Real.log_le_log
      (by linarith [hx.1]) (hx.2.trans hX))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hmono
  change _ ≤ (_ + ∫ x in (2:ℝ)..b, 1/Real.log x) - (_ + ∫ x in (2:ℝ)..a, 1/Real.log x)
  have hlow : (t:ℝ)/(8*Real.log X) ≤ (b-a)*(1/Real.log X) := by
    field_simp [hl.ne']
    linarith
  linarith only [hjoin,hmono,hlow]

private theorem split_prime_count (t d : ℕ) [NeZero d] (a : ZMod d) :
    ((upperPrimes t).filter (fun p : ℕ => (p:ZMod d)=a)).card +
      primesInAP (t/2) d a.val = primesInAP (3*t/4) d a.val := by
  let F := fun x => (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ p ≡ a.val [MOD d])
  let P := (upperPrimes t).filter (fun p : ℕ => (p:ZMod d)=a)
  have heq (p : ℕ) : (p:ZMod d)=a ↔ p ≡ a.val [MOD d] := by
    simpa using ZMod.natCast_eq_natCast_iff p a.val d
  have memF (x p : ℕ) : p∈F x ↔ p≤x ∧ p.Prime ∧ p ≡ a.val [MOD d] := by
    simp [F, Nat.lt_succ_iff]
  have memP (p : ℕ) : p∈P ↔
      p<t ∧ p.Prime ∧ t<2*p ∧ p≤3*t/4 ∧ p ≡ a.val [MOD d] := by
    simp only [P, upperPrimes, Finset.mem_filter, Finset.mem_range, heq]
    tauto
  have hsplit : P ∪ F (t/2) = F (3*t/4) := by
    ext p
    simp only [Finset.mem_union,memP,memF]
    by_cases hp : p.Prime <;> by_cases hc : p ≡ a.val [MOD d] <;>
      simp [hp,hc] <;> omega
  have hd : Disjoint P (F (t/2)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hl
    have hhi := ((memP p).mp hp).2.2.1
    have hlo := ((memF _ _).mp hl).1
    omega
  change P.card + (F _).card = (F _).card
  rw [←Finset.card_union_of_disjoint hd,hsplit]

private theorem prefix_bound (X y d l : ℕ) (hy : y≤X)
    (hl : l∈AnalyticNumberTheory.Sieve.unitResidues d) :
    |standardPrimeAPError y d l| ≤ standardPrimeAPPrefixMaxError X d := by
  apply (abs_standardPrimeAPError_le_max hl).trans
  unfold standardPrimeAPPrefixMaxError
  exact Finset.le_max' ((Finset.range (X+1)).image (fun n => standardPrimeAPMaxError n d)) _
    (Finset.mem_image.mpr ⟨y,Finset.mem_range.mpr (by omega),rfl⟩)

/-- A common unconditional maximal AP error controls both moving endpoints,
    for every target through X and every reduced residue. -/
theorem upper_interval_ap (X t d : ℕ) [NeZero d] (ht : t≤X) (a : ZMod d) (ha : IsUnit a) :
    |(((upperPrimes t).filter (fun p : ℕ => (p:ZMod d)=a)).card:ℝ)
      -intervalMass t/d.totient| ≤ 2*standardPrimeAPPrefixMaxError X d := by
  have hl : a.val∈AnalyticNumberTheory.Sieve.unitResidues d := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr a.val_lt, (ZMod.isUnit_iff_coprime _ _).1 (by simpa using ha)⟩
  have hsplit := split_prime_count t d a
  have hreal : ((((upperPrimes t).filter (fun p : ℕ => (p:ZMod d)=a)).card):ℝ) +
      (primesInAP (t/2) d a.val:ℝ) = primesInAP (3*t/4) d a.val := by exact_mod_cast hsplit
  have heq : (((upperPrimes t).filter (fun p : ℕ => (p:ZMod d)=a)).card:ℝ) -
      intervalMass t/d.totient = standardPrimeAPError (3*t/4) d a.val -
      standardPrimeAPError (t/2) d a.val := by
    unfold intervalMass standardPrimeAPError
    rw [sub_div]
    linarith
  rw [heq]
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := (add_le_add (prefix_bound X (3*t/4) d _ (by omega) hl)
      (prefix_bound X (t/2) d _ (by omega) hl)).trans_eq (by ring)

/-- The quadratic lower bound with the actual logarithmic-integral mass
    and the actual error from maximal Bombieri–Vinogradov. -/
theorem quadratic_rosser_prefix_lower (X t z D : ℕ) (ht : t≤X) (hz : z≤D) :
    let S := quadraticSieve t z (upperPrimes t) (intervalMass t)
    let mu := lowerRosserWeight S.prodPrimes D
    intervalMass t*S.mainSum mu -
      ∑ d ∈ S.prodPrimes.divisors.filter (fun d => d<D),
        (rho t d:ℝ)*(2*standardPrimeAPPrefixMaxError X d) ≤ S.siftedSum := by
  have hle (p : ℕ) (hp : p∈upperPrimes t) : p≤t :=
    (Finset.mem_range.mp (Finset.mem_filter.mp hp).1).le
  apply quadratic_rosser_lower t z D hz (upperPrimes t) hle (intervalMass t)
    (fun d => 2*standardPrimeAPPrefixMaxError X d)
  intro d hd a ha
  have : NeZero d := ⟨(Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'⟩
  exact upper_interval_ap X t d ht a ha

theorem bv40 : ∃ B : ℝ, 0≤B ∧ ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, 2≤X →
    ∑ d ∈ Finset.Icc 1 (MathlibNt.SieveTheory.LiuWeight.panModulusCutoff X B),
      standardPrimeAPPrefixMaxError X d ≤ C*X/(Real.log X)^(40:ℝ) :=
  AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418.standardBombieriVinogradov 40 (by norm_num)

theorem rounded_cutoff (k : ℕ) :
    ⌈((blockLevel k):ℝ)^(1/(97/46):ℝ)⌉₊ = blockCutoff k := by
  have h (n : ℕ) : ((2^n:ℕ):ℝ)=(2:ℝ)^(n:ℝ) := by simp
  suffices hh : ((blockLevel k):ℝ)^(1/(97/46):ℝ) = (blockCutoff k:ℝ) by
    rw [hh,Nat.ceil_natCast]
  unfold blockLevel blockCutoff
  rw [h,h,←Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

private theorem level_le_source (k : ℕ) (hk : 5000≤k) :
    blockLevel k ≤ MathlibNt.SieveTheory.LiuWeight.liuSourceDEpsilon (16^k) (1/100) := by
  apply Nat.le_floor
  have h1 (n : ℕ) : ((2^n:ℕ):ℝ)=(2:ℝ)^(n:ℝ) := by simp
  unfold blockLevel
  rw [show (16:ℕ)=2^4 by decide,←pow_mul,h1,h1,←Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : 100*(97*(k/50+1)) ≤ 49*(4*k) := by omega
  have h' : (100:ℝ)*((97*(k/50+1):ℕ):ℝ) ≤ 49*((4*k:ℕ):ℝ) := by exact_mod_cast h
  linarith only [h']

/-- The ordinary prefix-maximal error at our actual sieve level, uniformly
    for all subsets of the positive moduli below that level. -/
theorem block_bv40 : ∃ C : ℝ, 0<C ∧ ∀ᶠ k : ℕ in atTop, ∀ T : Finset ℕ,
    T ⊆ Finset.Icc 1 (blockLevel k) →
    ∑ d ∈ T, standardPrimeAPPrefixMaxError (16^k) d ≤
      C*((16^k:ℕ):ℝ) / (Real.log ((16^k:ℕ):ℝ))^(40:ℝ) := by
  obtain ⟨B,hB,C,hC,hBV⟩ := bv40
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBV
  obtain ⟨M,hM⟩ := MathlibNt.SieveTheory.LiuWeight.exists_liuSourceDEpsilon_le_panModulusCutoff
    (1/100) B (by norm_num) hB
  refine ⟨C,hC,eventually_atTop.mpr ⟨max 5000 (max N M),?_⟩⟩
  intro k hk T hT
  have hpow : k≤16^k := (Nat.lt_pow_self (by decide : 1<16)).le
  have hk' : 5000≤k := (le_max_left _ _).trans hk
  have hN' : N≤16^k := (le_max_left _ _).trans ((le_max_right _ _).trans (hk.trans hpow))
  have hM' : M≤16^k := (le_max_right _ _).trans ((le_max_right _ _).trans (hk.trans hpow))
  apply le_trans _ (hN _ hN' (by omega))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (hT hd)
    exact Finset.mem_Icc.mpr ⟨hlo,hhi.trans ((level_le_source k hk').trans (hM _ hM'))⟩
  · intro d _ _
    exact standardPrimeAPPrefixMaxError_nonneg _ _

end Kourovka2051

#print axioms Kourovka2051.quadratic_rosser_prefix_lower
#print axioms Kourovka2051.bv40
#print axioms Kourovka2051.block_bv40
#print axioms Kourovka2051.rounded_cutoff
