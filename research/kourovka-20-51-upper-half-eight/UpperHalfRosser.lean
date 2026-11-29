import UpperHalfDensity
import MathlibNt.SieveTheory.LinearSieve.FiniteWeights

namespace Kourovka2051

open Distribution MathlibNt.SieveTheory.LinearSieve

/-- Finite lower Rosser estimate for the actual quadratic sequence. The error
    on the right is the ordinary maximum over reduced progressions, weighted
    by the exact number of roots at each squarefree modulus. -/
theorem quadratic_rosser_lower (t z D : ℕ) (hz : z≤D) (P : Finset ℕ)
    (hP : ∀ p∈P, p≤t) (mass : ℝ) (E : ℕ → ℝ) :
    let S := quadraticSieve t z P mass
    let mods := S.prodPrimes.divisors.filter (fun d => d<D)
    let mu := lowerRosserWeight S.prodPrimes D
    (∀ d ∈ mods, ∀ a : ZMod d, IsUnit a →
      |((P.filter (fun p : ℕ => (p:ZMod d)=a)).card:ℝ)-mass/d.totient| ≤ E d) →
    mass*S.mainSum mu - ∑ d ∈ mods, (rho t d:ℝ)*E d ≤ S.siftedSum := by
  intro S mods mu hap
  have hp (q : ℕ) (hq : q ∈ activePrimes t z) : q<z ∧ q.Prime := by
    unfold activePrimes at hq
    simpa only [Finset.mem_filter,Finset.mem_range] using (Finset.mem_filter.mp hq).1
  have hpf : S.prodPrimes.primeFactors = activePrimes t z :=
    Nat.primeFactors_prod (fun q hq => (hp q hq).2)
  have hcert : IsLowerRosserCertificate S.prodPrimes D :=
    lowerRosserWeight_certificate S.prodPrimes_squarefree S.prodPrimes_squarefree.ne_zero
      (fun q hq => (hp q (hpf ▸ hq)).1.trans_le hz)
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S:=S) D mu hcert
    (lowerRosserWeight_hasLowerLevelSupport S.prodPrimes D)
  have herr : lowerErrSum S D mu ≤ ∑ d ∈ mods, (rho t d:ℝ)*E d := by
    apply Finset.sum_le_sum
    intro d hd
    have hdpos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    letI : NeZero d := ⟨hdpos.ne'⟩
    have h := modulus_error t d P hP (mass/d.totient) (E d) (hap d hd)
    have hr : rho t d = (rootSet d t).card := by simp [rho,hdpos.ne']
    have hmain : S.nu d * S.totalMass = ((rootSet d t).card:ℝ) * (mass/d.totient) := by
      change ((rho t d:ℝ)/d.totient)*mass = _
      rw [hr]; ring
    have hrem : |S.rem d| ≤ (rho t d:ℝ)*E d := by
      rw [BoundingSieve.rem,hmain,hr,show S.multSum d = _ from quadraticSieve_multSum t z d P mass]
      exact h
    calc
      |mu d| * |S.rem d| ≤ 1*|S.rem d| :=
        mul_le_mul_of_nonneg_right (abs_lowerRosserWeight_le_one _ _ _) (abs_nonneg _)
      _ ≤ _ := by simpa using hrem
  exact (sub_le_sub_left herr _).trans hfinite

def upperPrimes (t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun p => p.Prime ∧ t<2*p ∧ p≤3*t/4)

def blockLevel (k : ℕ) := 2^(97*(k/50+1))
def blockCutoff (k : ℕ) := 2^(46*(k/50+1))

private theorem block_params (k : ℕ) :
    (16^k)^23 ≤ (blockCutoff k)^100 ∧ blockCutoff k ≤ blockLevel k := by
  constructor
  · rw [show (16:ℕ)=2^4 by decide,←pow_mul,←pow_mul,blockCutoff,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · unfold blockCutoff blockLevel
    apply Nat.pow_le_pow_right (by decide)
    omega

/-- Explicit bad set for the binary root-density tests. -/
noncomputable def failedRootTests (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (k+1)).biUnion (fun j => (Finset.range (16^k)).filter
    (fun t => 1/(k:ℝ) ≤ |∑ q ∈ Variance.primesBetween (k^12) (min (2^k) (2^j)),
      Variance.sample q t|))

/-- The remaining analytic comparison has no existential prime witness in
    its statement. All carriers and Rosser weights are those of the quadratic. -/
def finiteRosserGap (t z D : ℕ) (P : Finset ℕ) (mass : ℝ) : Prop :=
  let S := quadraticSieve t z P mass
  let mu := lowerRosserWeight S.prodPrimes D
  lowerErrSum S D mu < mass*S.mainSum mu

def RosserGap (k t : ℕ) (mass : ℝ) : Prop :=
  finiteRosserGap t (blockCutoff k) (blockLevel k) (upperPrimes t) mass

private theorem target_interval {k t : ℕ} (hk128 : 128≤k) (ht : t≤16^k)
    (hprime : t.Prime) (hlarge : 16^k/k^3≤t) : 3<t ∧ t<16^k := by
  have hkpos : 0<k := by omega
  have htlt : t<16^k := by
    apply lt_of_le_of_ne ht
    intro he
    subst t
    have hd : 2 ∣ 16^k := dvd_trans (by decide : 2∣16) (dvd_pow_self _ hkpos.ne')
    rcases (Nat.dvd_prime hprime).1 hd with h1|h2
    · omega
    · have : 16≤16^k := by simpa using Nat.pow_le_pow_right (n:=16) (by decide) hkpos
      omega
  have ht3 : 3<t := by
    have hp : k^3 * 4 ≤ 16^k := by
      have hsmall : 4*k^3 ≤ 2^k := by
        have hbig : k^12 ≤ 2^k := by
          exact Variance.polylog_cutoff k hk128
        have : 4≤k^9 := by exact (by decide : 4≤128^9).trans (Nat.pow_le_pow_left hk128 9)
        calc
          _ ≤ k^9*k^3 := Nat.mul_le_mul_right _ this
          _ = k^12 := by ring
          _ ≤ _ := hbig
      exact (show k^3*4 ≤ 2^k by simpa [Nat.mul_comm] using hsmall).trans
        (Nat.pow_le_pow_left (by decide) k)
    have h₄ : 4≤16^k/k^3 := (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa [Nat.mul_comm] using hp)
    omega
  exact ⟨ht3,htlt⟩

private theorem positive_of_finite_gap (t z D : ℕ) (hz : z≤D) (P : Finset ℕ) (mass : ℝ)
    (gap : finiteRosserGap t z D P mass) : 0<(quadraticSieve t z P mass).siftedSum := by
  let S := quadraticSieve t z P mass
  let mu := lowerRosserWeight S.prodPrimes D
  have hprimes (q : ℕ) (hq : q∈activePrimes t z) : q<z ∧ q.Prime := by
    unfold activePrimes at hq
    simpa only [Finset.mem_filter,Finset.mem_range] using (Finset.mem_filter.mp hq).1
  have hpf : S.prodPrimes.primeFactors = activePrimes t z :=
    Nat.primeFactors_prod (fun q hq => (hprimes q hq).2)
  have hcert : IsLowerRosserCertificate S.prodPrimes D := lowerRosserWeight_certificate
    S.prodPrimes_squarefree S.prodPrimes_squarefree.ne_zero (fun q hq => (hprimes q (hpf ▸ hq)).1.trans_le hz)
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S:=S) D mu hcert
    (lowerRosserWeight_hasLowerLevelSupport S.prodPrimes D)
  have hg : lowerErrSum S D mu < S.totalMass*S.mainSum mu :=
    gap
  exact (sub_pos.mpr hg).trans_le hfinite

private theorem witness_of_gap {k t : ℕ} (hkpos : 0<k) (ht : t≤16^k)
    (hprime : t.Prime) (ht3 : 3<t) (mass : ℝ) (gap : RosserGap k t mass) :
    HasEightWitness t := by
  have hX : 1<16^k := Nat.one_lt_pow hkpos.ne' (by decide)
  have htX : t≤2*16^k := ht.trans (by omega)
  exact eight_of_positive_upper_half_sieve (X:=16^k) (t:=t) (z:=blockCutoff k) hX hprime ht3 htX (block_params k).1
    (upperPrimes t) mass (by
      intro p hp
      unfold upperPrimes at hp
      obtain ⟨hr,hprime',hhalf,_⟩ := Finset.mem_filter.mp hp
      exact ⟨hprime',Finset.mem_range.mp hr,hhalf⟩)
    (positive_of_finite_gap t (blockCutoff k) (blockLevel k) (block_params k).2 (upperPrimes t) mass gap)

/-- Reduction of the actual relative density limit to one explicit analytic
    inequality for typical targets. The inequality is a hypothesis here. -/
theorem almost_all_eight_of_rosser_gap (K : ℕ) (mass : ℕ → ℝ)
    (hgap : ∀ k≥K, ∀ t<16^k, t.Prime → 3<t → 16^k/k^3≤t →
      t∉failedRootTests k → RosserGap k t (mass t)) : AlmostAllPrimeEight := by
  apply density_of_block_counts 25 (max 128 K)
  intro k hk
  have hk128 : 128≤k := (le_max_left _ _).trans hk
  have hkK : K≤k := (le_max_right _ _).trans hk
  have hkpos : 0<k := by omega
  have hE : (failedRootTests k).card*k^9≤24*16^k :=
    Variance.exponential_block k hk128 (fun j => 2^j)
  apply count_of_typical_witnesses (16^k) k (failedRootTests k) hkpos hE
  intro t ht hprime hlarge hout
  obtain ⟨ht3,htlt⟩ := target_interval hk128 ht hprime hlarge
  exact witness_of_gap hkpos ht hprime ht3 (mass t) (hgap k hkK t htlt hprime ht3 hlarge hout)

end Kourovka2051

#print axioms Kourovka2051.quadratic_rosser_lower
#print axioms Kourovka2051.almost_all_eight_of_rosser_gap
