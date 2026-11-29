import UpperHalfVariance
import UpperHalfWitness

namespace Kourovka2051

open Filter
open scoped Topology

def HasEightWitness (t : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ t<2*p ∧ p<t ∧ (1+p*(t-p)).primeFactorsList.length≤8

noncomputable def badThrough (Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (Y+1)).filter (fun t => t.Prime ∧ ¬ HasEightWitness t)

/-- The exceptional proportion is taken among the primes up to the same endpoint. -/
def AlmostAllPrimeEight : Prop :=
  Tendsto (fun Y : ℕ => ((badThrough Y).card : ℝ) / Y.primeCounting) atTop (𝓝 0)

/-- Count the actual failures when the finite positivity argument covers all
    targets outside a small exceptional set and an initial segment. -/
theorem count_of_typical_witnesses (N k : ℕ) (E : Finset ℕ) (hk : 1≤k)
    (hE : E.card*k^9≤24*N)
    (hgood : ∀ t≤N, t.Prime → N/k^3≤t → t∉E → HasEightWitness t) :
    (badThrough N).card*k^3 ≤ 25*N := by
  classical
  have hsub : badThrough N ⊆ E ∪ Finset.range (N/k^3) := by
    intro t ht
    obtain ⟨hN,hp,hn⟩ := Finset.mem_filter.mp ht
    by_cases he : t∈E
    · exact Finset.mem_union_left _ he
    · apply Finset.mem_union_right
      apply Finset.mem_range.mpr
      by_contra! h
      exact hn (hgood t (by simpa using hN) hp h he)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Finset.card_range] at hc
  have he := (Nat.mul_le_mul_left E.card
    (Nat.pow_le_pow_right hk (show 3≤9 by decide))).trans hE
  have hdiv := Nat.div_mul_le_self N (k^3)
  calc
    _ ≤ (E.card+N/k^3)*k^3 := Nat.mul_le_mul_right _ hc
    _ ≤ _ := by rw [add_mul]; omega

private theorem badThrough_mono {x y : ℕ} (h : x≤y) :
    (badThrough x).card ≤ (badThrough y).card := by
  classical
  apply Finset.card_le_card
  intro t ht
  obtain ⟨htx,hr⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp htx).trans_le (Nat.succ_le_succ h)),hr⟩

/-- A cubic saving for the true failure counts along 16^k implies the
    required relative density limit along every natural endpoint. -/
theorem density_of_block_counts (C K : ℕ)
    (h : ∀ k≥K, (badThrough (16^k)).card*k^3 ≤ C*16^k) : AlmostAllPrimeEight := by
  have rate (n : ℕ) : ∃ Y₀ : ℕ, ∀ Y≥Y₀, n*(badThrough Y).card≤Y.primeCounting := by
    let L := max (max K 1) (128*(C+1)*n)
    refine ⟨16^L,?_⟩
    intro Y hY
    let k := Nat.log 16 Y
    have hL : L≤k := Nat.le_log_of_pow_le (by decide) hY
    have hk₁ : 1≤k := (le_trans (le_max_right K 1) (le_max_left _ _)).trans hL
    have hkK : K≤k := (le_trans (le_max_left K 1) (le_max_left _ _)).trans hL
    have hkN : 128*(C+1)*n≤k := (le_max_right _ _).trans hL
    have hY0 : Y≠0 := by
      have : 0<16^L := by positivity
      omega
    have hlo : 16^k≤Y := Nat.pow_log_le_self 16 hY0
    have hhi : Y≤16^(k+1) := (Nat.lt_pow_succ_log_self (by decide) Y).le
    have hp := (Variance.block_prime_count k hk₁).trans
      (Nat.mul_le_mul_left _ (Nat.monotone_primeCounting hlo))
    let M := 128*(C+1)*k
    have hM : 0<M := by dsimp [M]; positivity
    have hnM : n*M ≤ (k+1)^3 := by
      calc
        _ = (128*(C+1)*n)*k := by dsimp [M]; ring
        _ ≤ k*k := Nat.mul_le_mul_right _ hkN
        _ ≤ _ := by nlinarith [Nat.zero_le (k^3)]
    apply Nat.le_of_mul_le_mul_right _ hM
    calc
      (n*(badThrough Y).card)*M = (badThrough Y).card*(n*M) := by ring
      _ ≤ (badThrough (16^(k+1))).card*(k+1)^3 := Nat.mul_le_mul (badThrough_mono hhi) hnM
      _ ≤ C*16^(k+1) := h (k+1) (by omega)
      _ ≤ (C+1)*16*((8*k)*Y.primeCounting) := by
        rw [pow_succ]
        calc
          _ = (C*16)*(16^k) := by ring
          _ ≤ _ := Nat.mul_le_mul (by omega) hp
      _ = Y.primeCounting*M := by dsimp [M]; ring
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  obtain ⟨Y₀,hY₀⟩ := rate n
  refine ⟨max Y₀ 2,?_⟩
  intro Y hY
  have hn' : (0:ℝ)<n := (by positivity : 0<1/ε).trans hn
  have hπ : 0<Y.primeCounting := lt_of_lt_of_le (by decide : 0<Nat.primeCounting 2)
    (Nat.monotone_primeCounting ((le_max_right _ _).trans hY))
  have hbound := hY₀ Y ((le_max_left _ _).trans hY)
  have hr : ((badThrough Y).card:ℝ)/Y.primeCounting ≤ 1/(n:ℝ) := by
    apply (div_le_div_iff₀ (by exact_mod_cast hπ) hn').2
    simpa [mul_comm] using (show (n:ℝ)*(badThrough Y).card ≤ Y.primeCounting by exact_mod_cast hbound)
  have he : 1/(n:ℝ)<ε := (div_lt_iff₀ hn').2 (by linarith [(div_lt_iff₀ hε).mp hn])
  simpa [Real.dist_eq,abs_of_nonneg (show 0≤((badThrough Y).card:ℝ)/Y.primeCounting by positivity)]
    using hr.trans_lt he

end Kourovka2051

#print axioms Kourovka2051.count_of_typical_witnesses
#print axioms Kourovka2051.density_of_block_counts
