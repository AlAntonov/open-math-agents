import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Kourovka2051.Variance

/-- Number of roots of 1+p(t-p) among residues p, as a real weight. -/
noncomputable def roots (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : ℝ :=
  ∑ p : K, if 1+p*(t-p)=0 then 1 else 0

private theorem incidence {K : Type*} [Field K] (t p : K) (hp : p ≠ 0) :
    1+p*(t-p)=0 ↔ t = p-1/p := by
  field_simp [hp]
  constructor <;> intro h <;> linear_combination h

theorem roots_total (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∑ t : K, roots K t = (Fintype.card K : ℝ) - 1 := by
  classical
  unfold roots
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : K, (if p = 0 then (0:ℝ) else 1) := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p=0
      · simp [hp]
      · simp [incidence _ p hp, hp]
    _ = _ := by
      have hc : 1 ≤ Fintype.card K := Fintype.card_pos
      simp [Finset.sum_ite, Finset.filter_ne', Finset.card_erase_of_mem, Nat.cast_sub hc]

theorem roots_le_two (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    roots K t ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun p : K => 1+p*(t-p)=0)
  have hcard : roots K t = (S.card : ℝ) := by simp [roots, S, Finset.sum_ite]
  rw [hcard]
  suffices S.card ≤ 2 by exact_mod_cast this
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hx' := (Finset.mem_filter.mp hx).2
    have hsub : S ⊆ {x,t-x} := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      have hh : (y-x)*(t-y-x)=0 := by linear_combination hy' - hx'
      rcases mul_eq_zero.mp hh with h | h
      · simp [sub_eq_zero.mp h]
      · have : y=t-x := by linear_combination -h
        simp [this]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Center the root number over the whole residue field, including zero. -/
noncomputable def centered (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) : ℝ :=
  roots K t - ((Fintype.card K : ℝ)-1)/Fintype.card K

theorem centered_total (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    ∑ t : K, centered K t = 0 := by
  have hc : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [centered, Finset.sum_sub_distrib, roots_total, hc, div_eq_mul_inv, mul_comm,
    mul_left_comm, mul_assoc]

theorem abs_centered_le (K : Type*) [Field K] [Fintype K] [DecidableEq K] (t : K) :
    |centered K t| ≤ 2 := by
  have h1 : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have h0 : 0 ≤ roots K t := Finset.sum_nonneg (by intro a _; split <;> norm_num)
  have hr := roots_le_two K t
  have hp : 0 < (Fintype.card K : ℝ) := by linarith
  have ha : 0 ≤ ((Fintype.card K : ℝ)-1)/Fintype.card K := div_nonneg (by linarith) hp.le
  have hb : ((Fintype.card K : ℝ)-1)/Fintype.card K ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  unfold centered
  rw [abs_le]
  constructor <;> linarith

private theorem sum_cast (n : ℕ) [NeZero n] (f : ZMod n → ℝ) :
    ∑ i ∈ Finset.range n, f i = ∑ a : ZMod n, f a := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg f (ZMod.natCast_zmod_val (n := n+1) (show ZMod (n+1) from i))

private theorem pair_total (q r : ℕ) [Fact q.Prime] [Fact r.Prime] (hne : q ≠ r) :
    ∑ i ∈ Finset.range (q*r), centered (ZMod q) i * centered (ZMod r) i = 0 := by
  let e := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).2 hne)
  let f := fun a : ZMod q × ZMod r => centered (ZMod q) a.1 * centered (ZMod r) a.2
  calc
    _ = ∑ i ∈ Finset.range (q*r), f (e (i : ZMod (q*r))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [f, map_natCast]
    _ = ∑ a : ZMod (q*r), f (e a) := sum_cast (q*r) (fun a => f (e a))
    _ = ∑ a : ZMod q × ZMod r, f a := e.toEquiv.sum_comp f
    _ = 0 := by simp [f, Fintype.sum_prod_type, ← Finset.mul_sum, centered_total]

/-- A centered periodic sum has at most one incomplete block, regardless of length. -/
private theorem partial_period {m : ℕ} (hm : 0<m) (f : ℕ → ℝ) (C : ℝ)
    (hper : ∀ n, f (n+m)=f n) (hzero : ∑ n ∈ Finset.range m, f n = 0)
    (hbd : ∀ n, |f n| ≤ C) (N : ℕ) :
    |∑ n ∈ Finset.range N, f n| ≤ m*C := by
  have hc := (abs_nonneg (f 0)).trans (hbd 0)
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N<m
    · calc
        _ ≤ ∑ n ∈ Finset.range N, |f n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range N, C := Finset.sum_le_sum fun n _ => hbd n
        _ ≤ m*C := by simpa using mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ m by exact_mod_cast h.le) hc
    · have hN : N=m+(N-m) := by omega
      conv_lhs => rw [hN, Finset.sum_range_add, hzero, zero_add]
      simp_rw [Nat.add_comm m, hper]
      exact ih (N-m) (by omega)

noncomputable def sample (q t : ℕ) : ℝ := if h : q.Prime then
  letI : Fact q.Prime := ⟨h⟩
  centered (ZMod q) t / q
  else 0

private theorem sample_eq (q t : ℕ) [h : Fact q.Prime] :
    sample q t = centered (ZMod q) t / q := by simp [sample, h.out]

private theorem sample_pair_le (N q r : ℕ) [hq : Fact q.Prime] [hr : Fact r.Prime]
    (hne : q ≠ r) :
    ∑ i ∈ Finset.range N, sample q i * sample r i ≤ 4 := by
  let f := fun i : ℕ => centered (ZMod q) i * centered (ZMod r) i
  have hper (n : ℕ) : f (n+q*r) = f n := by simp [f, Nat.cast_add, Nat.cast_mul]
  have h := partial_period (Nat.mul_pos hq.out.pos hr.out.pos) f 4 hper (pair_total q r hne)
    (fun i => by
      dsimp [f]; rw [abs_mul]
      calc
        _ ≤ (2:ℝ)*2 := mul_le_mul (abs_centered_le (ZMod q) (i:ZMod q))
          (abs_centered_le (ZMod r) (i:ZMod r)) (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num) N
  have hp : 0 < (q:ℝ)*(r:ℝ) := by exact_mod_cast Nat.mul_pos hq.out.pos hr.out.pos
  simp_rw [sample_eq, div_mul_div_comm, ← Finset.sum_div]
  apply (div_le_iff₀ hp).2
  simpa [f, Nat.cast_mul, mul_comm] using (le_abs_self _).trans h

/-- Finite second moment for the actual quadratic, over all t<N and any prime set. -/
theorem second_moment (N : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ i ∈ Finset.range N, (∑ q ∈ S, sample q i)^2 ≤
      ∑ q ∈ S, (N:ℝ)*(2/(q:ℝ))^2 + (S.card:ℝ)^2*4 := by
  let B := fun q r : ℕ => ∑ i ∈ Finset.range N, sample q i * sample r i
  have hexp : ∑ i ∈ Finset.range N, (∑ q ∈ S, sample q i)^2 =
      ∑ q ∈ S, ∑ r ∈ S, B q r := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum, B]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  rw [hexp]
  have hdiag (q) (hq : q ∈ S) : B q q ≤ (N:ℝ)*(2/(q:ℝ))^2 := by
    letI : Fact q.Prime := ⟨hS q hq⟩
    have hp : (0:ℝ) ≤ q := by positivity
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (2/(q:ℝ))^2 := by
        apply Finset.sum_le_sum; intro i _
        rw [sample_eq, ← sq, ← sq_abs, abs_div, abs_of_nonneg hp]
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (abs_centered_le _ _) hp) _
      _ = _ := by simp
  calc
    _ ≤ ∑ q ∈ S, ∑ r ∈ S, ((if r=q then (N:ℝ)*(2/(q:ℝ))^2 else 0)+4) := by
      apply Finset.sum_le_sum; intro q hq; apply Finset.sum_le_sum; intro r hr
      split_ifs with he
      · subst r; linarith [hdiag q hq]
      · letI : Fact q.Prime := ⟨hS q hq⟩
        letI : Fact r.Prime := ⟨hS r hr⟩
        simpa using sample_pair_le N q r (Ne.symm he)
    _ = _ := by simp [Finset.sum_add_distrib, sq, mul_assoc]

/-- Chebyshev's inequality for the actual exceptional set of targets. -/
theorem exceptional_count (N : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (((Finset.range N).filter (fun i => δ ≤ |∑ q ∈ S, sample q i|)).card : ℝ) * δ^2 ≤
      ∑ q ∈ S, (N:ℝ)*(2/(q:ℝ))^2 + (S.card:ℝ)^2*4 := by
  let A := (Finset.range N).filter (fun i => δ ≤ |∑ q ∈ S, sample q i|)
  calc
    _ = ∑ _ ∈ A, δ^2 := by simp [A]
    _ ≤ ∑ i ∈ A, (∑ q ∈ S, sample q i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact (pow_le_pow_left₀ hδ h 2).trans_eq (sq_abs _)
    _ ≤ ∑ i ∈ Finset.range N, (∑ q ∈ S, sample q i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := second_moment N S hS

private theorem reciprocal_squares (W z : ℕ) (hW : 0<W) (hz : W≤z)
    (S : Finset ℕ) (hsub : S ⊆ Finset.Ico W z) :
    ∑ q ∈ S, (2/(q:ℝ))^2 ≤ (8:ℝ)/W := by
  let f := fun n : ℕ => -(8/(n:ℝ))
  have step (q : ℕ) (hq : 0<q) : (2/(q:ℝ))^2 ≤ f (q+1)-f q := by
    have h : (1:ℝ) ≤ q := by exact_mod_cast hq
    dsimp [f]
    push_cast
    field_simp <;> nlinarith
  have tel (n : ℕ) : ∑ k ∈ Finset.range n, (f (k+1)-f k) = f n-f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  calc
      _ ≤ ∑ q ∈ Finset.Ico W z, (2/(q:ℝ))^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ q ∈ Finset.Ico W z, (f (q+1)-f q) :=
        Finset.sum_le_sum (fun q hq => step q (hW.trans_le (Finset.mem_Ico.mp hq).1))
      _ = f z-f W := by rw [Finset.sum_Ico_eq_sub _ hz, tel, tel]; ring
      _ ≤ _ := by dsimp [f]; linarith [show (0:ℝ) ≤ 8/z by positivity]

/-- Uniform bound for every subset of the primes in [W,z). -/
theorem window_exceptional_count (N W z : ℕ) (hW : 0<W) (hz : W≤z)
    (S : Finset ℕ) (hsub : S ⊆ Finset.Ico W z) (hS : ∀ q ∈ S, q.Prime)
    {δ : ℝ} (hδ : 0≤δ) :
    (((Finset.range N).filter (fun i => δ ≤ |∑ q ∈ S, sample q i|)).card : ℝ) * δ^2 ≤
      (N:ℝ)*(8/W) + (z:ℝ)^2*4 := by
  have hs := reciprocal_squares W z hW hz S hsub
  have hc : S.card ≤ z := (Finset.card_le_card hsub).trans (by simp)
  apply (exceptional_count N S hS hδ).trans
  rw [← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc) 2) (by norm_num))

/-- Simultaneously control any fixed family of prime prefixes, including dyadic endpoints. -/
theorem exceptional_family {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (N W z : ℕ) (hW : 0<W) (hz : W≤z) (S : ι → Finset ℕ)
    (hsub : ∀ j ∈ J, S j ⊆ Finset.Ico W z) (hS : ∀ j ∈ J, ∀ q ∈ S j, q.Prime)
    {δ : ℝ} (hδ : 0≤δ) :
    ((J.biUnion (fun j => (Finset.range N).filter
      (fun i => δ ≤ |∑ q ∈ S j, sample q i|))).card : ℝ) * δ^2 ≤
      (J.card:ℝ)*((N:ℝ)*(8/W)+(z:ℝ)^2*4) := by
  let E := fun j => (Finset.range N).filter (fun i => δ ≤ |∑ q ∈ S j, sample q i|)
  have h : ((J.biUnion E).card : ℝ) ≤ ∑ j ∈ J, ((E j).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le : (J.biUnion E).card ≤ ∑ j ∈ J, (E j).card)
  calc
    _ ≤ (∑ j ∈ J, ((E j).card:ℝ))*δ^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = ∑ j ∈ J, ((E j).card:ℝ)*δ^2 := Finset.sum_mul _ _ _
    _ ≤ ∑ _ ∈ J, ((N:ℝ)*(8/W)+(z:ℝ)^2*4) :=
      Finset.sum_le_sum (fun j hj => window_exceptional_count N W z hW hz (S j) (hsub j hj) (hS j hj) hδ)
    _ = _ := by simp [mul_add]

theorem polylog_cutoff (k : ℕ) (hk : 128 ≤ k) : k^12 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h := Nat.pow_le_pow_left (show 128*(k+1) ≤ 129*k by omega) 12
    rw [mul_pow, mul_pow] at h
    norm_num1 at h
    have hs : (k+1)^12 ≤ 2*k^12 := by omega
    exact hs.trans (by simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

/-- For X=16^k, at most 24 X/k^9 targets fail one of k+1 chosen prefix tests. -/
theorem exponential_block (k : ℕ) (hk : 128≤k) (b : ℕ → ℕ) :
    let S := fun j => (Finset.Ico (k^12) (min (2^k) (b j))).filter Nat.Prime
    let E := (Finset.range (k+1)).biUnion (fun j => (Finset.range (16^k)).filter
      (fun i => 1/(k:ℝ) ≤ |∑ q ∈ S j, sample q i|))
    E.card * k^9 ≤ 24*16^k := by
  dsimp only
  let S := fun j => (Finset.Ico (k^12) (min (2^k) (b j))).filter Nat.Prime
  let E := (Finset.range (k+1)).biUnion (fun j => (Finset.range (16^k)).filter
    (fun i => 1/(k:ℝ) ≤ |∑ q ∈ S j, sample q i|))
  change E.card * k^9 ≤ 24*16^k
  have hw := polylog_cutoff k hk
  have hkpos : 0<k := by omega
  have h := exceptional_family (Finset.range (k+1)) (16^k) (k^12) (2^k)
    (by positivity) hw S (by
      intro j _ q hq
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Ico.mpr ⟨lo,hi.trans_le (min_le_left _ _)⟩)
    (fun _ _ _ hq => (Finset.mem_filter.mp hq).2) (show 0 ≤ 1/(k:ℝ) by positivity)
  change (E.card:ℝ)*(1/(k:ℝ))^2 ≤ _ at h
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
  have kr : 0<(k:ℝ) := by exact_mod_cast hkpos
  have kr1 : 1≤(k:ℝ) := by exact_mod_cast hkpos
  have hw' : (k:ℝ)^12 ≤ (2:ℝ)^k := by exact_mod_cast hw
  have hsmall : ((2:ℝ)^k)^2 * (k:ℝ)^12 ≤ 16^k := by
    calc
      _ ≤ ((2:ℝ)^k)^2 * (2:ℝ)^k := by gcongr
      _ = (8:ℝ)^k := by rw [sq, ← mul_pow, ← mul_pow]; norm_num
      _ ≤ _ := by gcongr <;> norm_num
  have hs : ((2:ℝ)^k)^2*4 ≤ 4*16^k/(k:ℝ)^12 := by
    apply (le_div_iff₀ (by positivity)).2
    linarith [mul_le_mul_of_nonneg_left hsmall (by norm_num : (0:ℝ)≤4)]
  have hh : (E.card:ℝ)*(1/(k:ℝ))^2 ≤ (2*(k:ℝ))*(12*16^k/(k:ℝ)^12) := by
    apply h.trans
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    calc
      _ ≤ (16:ℝ)^k*(8/(k:ℝ)^12) + 4*(16:ℝ)^k/(k:ℝ)^12 :=
        add_le_add (le_refl _) hs
      _ = _ := by ring
  have hf : (E.card:ℝ)*(k:ℝ)^9 ≤ 24*(16:ℝ)^k := by
    have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ (k:ℝ)^11 by positivity)
    calc
      _ = (E.card:ℝ)*(1/(k:ℝ))^2*(k:ℝ)^11 := by field_simp <;> ring
      _ ≤ _ := hh'
      _ = _ := by field_simp <;> ring
  exact_mod_cast hf

theorem block_prime_count (k : ℕ) (hk : 1≤k) :
    16^k ≤ (8*k)*(16^k).primeCounting := by
  have hg : 8*k+2 ≤ 16^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  let n : ℕ := 16^k
  have hn : 1<n := by dsimp [n]; omega
  have hnr : (1:ℝ)<n := by exact_mod_cast hn
  have hl := (div_le_iff₀ (Real.log_pos hnr)).1 (Chebyshev.pi_ge n)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (n:ℝ) = (4*k)*Real.log 2 := by
    have hl16 : Real.log (16:ℝ) = 4*Real.log 2 := by
      rw [show (16:ℝ)=2^4 by norm_num, Real.log_pow]; norm_num
    dsimp [n]; push_cast; rw [Real.log_pow, hl16]; ring
  have hnp : (0:ℝ)<n := by linarith
  have hu : Real.log ((n:ℝ)+1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hnp.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hlog] at hu hl
  have hg' : (8:ℝ)*k+2 ≤ n := by exact_mod_cast hg
  have hf : (n:ℝ)*Real.log 2 ≤ ((8*k)*(n.primeCounting:ℝ))*Real.log 2 := by
    nlinarith only [hl,hu,mul_le_mul_of_nonneg_right hg' hlog2.le]
  exact_mod_cast (le_of_mul_le_mul_right hf hlog2)

/-- The exceptional proportion among primes up to X is at most 192/k^8. -/
theorem relative_exceptional_block (k : ℕ) (hk : 128≤k) (b : ℕ → ℕ) :
    let S := fun j => (Finset.Ico (k^12) (min (2^k) (b j))).filter Nat.Prime
    let E := (Finset.range (k+1)).biUnion (fun j => (Finset.range (16^k)).filter
      (fun i => 1/(k:ℝ) ≤ |∑ q ∈ S j, sample q i|))
    (E.filter Nat.Prime).card * k^8 ≤ 192*(16^k).primeCounting := by
  dsimp only
  have h := exponential_block k hk b
  dsimp only at h
  have hp := block_prime_count k (by omega)
  have hh := h.trans (Nat.mul_le_mul_left 24 hp)
  have hpos : 0<k := by omega
  rw [show k^9=k^8*k by ring] at hh
  have rearrange (v : ℕ) : 24*(8*k*v) = (192*v)*k := by ring
  rw [← Nat.mul_assoc, rearrange] at hh
  have h' := Nat.le_of_mul_le_mul_right hh hpos
  exact (Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans h'

private theorem perturb_factor {a c : ℝ} (ha : 0<a) (ha8 : a≤1/8) (hc : |c|≤2) :
    let x := c*a/(1-a)^2
    0 < 1-x ∧ 1/(1-x) ≤ Real.exp (c*a+40*a^2) := by
  let u := (1-a)^2
  let x := c*a/u
  have hu : 1/2 ≤ u := by
    dsimp [u]; nlinarith [sq_nonneg a]
  have hu0 : 0<u := by linarith
  have hx : |x| ≤ 4*a := by
    dsimp [x]; rw [abs_div,abs_mul,abs_of_pos ha,abs_of_pos hu0,div_le_iff₀ hu0]
    nlinarith [mul_le_mul_of_nonneg_right hc ha.le, mul_le_mul_of_nonneg_right hu ha.le]
  have hxs := abs_le.mp hx
  have hxid : x*u=c*a := div_mul_cancel₀ _ hu0.ne'
  have hxu : x-c*a = x*(2*a-a^2) := by rw [←hxid]; dsimp [u]; ring
  have hdiff : x ≤ c*a+8*a^2 := by
    have hs : 0 ≤ 2*a-a^2 := by nlinarith [mul_nonneg ha.le (show 0≤2-a by linarith)]
    nlinarith [hxu, mul_le_mul_of_nonneg_right hxs.2 hs,
      mul_nonneg ha.le (sq_nonneg a)]
  have hsq : x^2 ≤ 16*a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxs.2) (show 0≤4*a+x by linarith)]
  have hd : 0<1-x := by linarith [hxs.2]
  change 0<1-x ∧ 1/(1-x) ≤ _
  refine ⟨hd,?_⟩
  calc
    _ ≤ 1+x+2*x^2 := by
      apply (div_le_iff₀ hd).2
      nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1-2*x by linarith [hxs.2])]
    _ ≤ (c*a+40*a^2)+1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

/-- The quadratic local density, whose numerator counts roots among residues. -/
noncomputable def density (q t : ℕ) : ℝ := if h : q.Prime then
  letI : Fact q.Prime := ⟨h⟩
  roots (ZMod q) t / ((q:ℝ)-1)
  else 0

/-- Comparison to the ordinary prime Euler product, retaining the signed fluctuation. -/
theorem euler_comparison (S : Finset ℕ) (t : ℕ)
    (hp : ∀ q ∈ S, q.Prime) (hq8 : ∀ q ∈ S, 8≤q) :
    (∏ q ∈ S, (1-density q t)⁻¹) ≤ (∏ q ∈ S, (1-1/(q:ℝ))⁻¹) *
      Real.exp ((∑ q ∈ S, sample q t) + ∑ q ∈ S, 40/(q:ℝ)^2) := by
  have localBound (q : ℕ) (hq : q∈S) :
      0 ≤ (1-density q t)⁻¹ ∧ (1-density q t)⁻¹ ≤
      (1-1/(q:ℝ))⁻¹ * Real.exp (sample q t + 40/(q:ℝ)^2) := by
    letI : Fact q.Prime := ⟨hp q hq⟩
    let c := centered (ZMod q) (t:ZMod q)
    let a : ℝ := 1/q
    have hq' : (8:ℝ)≤q := by exact_mod_cast hq8 q hq
    have hpos : (0:ℝ)<q := by linarith
    have ha : 0<a := by dsimp [a]; positivity
    have ha8 : a≤1/8 := by dsimp [a]; apply (div_le_div_iff₀ hpos (by norm_num)).2; linarith
    have hc := perturb_factor ha ha8 (abs_centered_le (ZMod q) (t:ZMod q))
    change 0<1-c*a/(1-a)^2 ∧ _ at hc
    have hu : 0<1-a := by linarith
    have hden : 1-density q t = (1-a)*(1-c*a/(1-a)^2) := by
      simp only [density, dif_pos (hp q hq), c, centered, ZMod.card, a]
      field_simp [show (q:ℝ)-1 ≠ 0 by linarith, hpos.ne'] <;> ring
    have hs : sample q t = c*a := by rw [sample_eq]; dsimp [a,c]; ring
    have h40 : 40/(q:ℝ)^2=40*a^2 := by dsimp [a]; ring
    rw [hden, hs, h40]
    refine ⟨inv_nonneg.mpr (mul_nonneg hu.le hc.1.le),?_⟩
    rw [mul_inv_rev, mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hc.2) (inv_nonneg.mpr hu.le)
  calc
    _ ≤ ∏ q ∈ S, ((1-1/(q:ℝ))⁻¹ * Real.exp (sample q t+40/(q:ℝ)^2)) :=
      Finset.prod_le_prod (fun q hq => (localBound q hq).1) (fun q hq => (localBound q hq).2)
    _ = _ := by rw [Finset.prod_mul_distrib, ←Real.exp_sum, Finset.sum_add_distrib]

/-- For small primes, a deterministic dimension-two bound applies to every target. -/
theorem crude_euler_comparison (u v t : ℕ) (hu : 5≤u) (hv : u≤v) (S : Finset ℕ)
    (hsub : S ⊆ Finset.Ico u v) (hp : ∀ q∈S, q.Prime) :
    (∏ q ∈ S, (1-density q t)⁻¹) ≤
      (∏ q ∈ S, (1-1/(q:ℝ))⁻¹)^2 * Real.exp (14/(u:ℝ)) := by
  have bound (q : ℕ) (hq : q∈S) :
      0 ≤ (1-density q t)⁻¹ ∧ (1-density q t)⁻¹ ≤
        ((1-1/(q:ℝ))⁻¹)^2 * Real.exp (7/(q:ℝ)^2) := by
    letI : Fact q.Prime := ⟨hp q hq⟩
    have h5 : (5:ℝ)≤q := by exact_mod_cast hu.trans (Finset.mem_Ico.mp (hsub hq)).1
    have hq0 : 0<(q:ℝ) := by linarith
    have hq1 : 0<(q:ℝ)-1 := by linarith
    have hq3 : 0<(q:ℝ)-3 := by linarith
    have hd : density q t ≤ 2/((q:ℝ)-1) := by
      simp only [density,dif_pos (hp q hq)]
      exact div_le_div_of_nonneg_right (roots_le_two _ _) hq1.le
    have hpos : 0<1-2/((q:ℝ)-1) := by
      rw [sub_pos,div_lt_one hq1]; linarith
    have hratio : (1-2/((q:ℝ)-1))⁻¹ ≤
        ((1-1/(q:ℝ))⁻¹)^2 * (1+7/(q:ℝ)^2) := by
      have hre : (1-2/((q:ℝ)-1))⁻¹ = ((q:ℝ)-1)/((q:ℝ)-3) := by
        rw [show 1-2/((q:ℝ)-1) = ((q:ℝ)-3)/((q:ℝ)-1) by field_simp <;> ring, inv_div]
      have hre' : (1-1/(q:ℝ))⁻¹ = (q:ℝ)/((q:ℝ)-1) := by
        rw [show 1-1/(q:ℝ) = ((q:ℝ)-1)/(q:ℝ) by field_simp <;> ring, inv_div]
      rw [hre,hre']
      rw [show ((q:ℝ)/((q:ℝ)-1))^2*(1+7/(q:ℝ)^2) =
        ((q:ℝ)^2+7)/((q:ℝ)-1)^2 by field_simp <;> ring]
      apply (div_le_div_iff₀ hq3 (sq_pos_of_pos hq1)).2
      nlinarith
    refine ⟨inv_nonneg.mpr (by linarith),?_⟩
    calc
      _ ≤ (1-2/((q:ℝ)-1))⁻¹ := by
        apply inv_anti₀ hpos
        linarith
      _ ≤ _ := hratio.trans (mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (7/(q:ℝ)^2)]) (sq_nonneg _))
  have hs : ∑ q ∈ S, 7/(q:ℝ)^2 ≤ 14/(u:ℝ) := by
    calc
      _ = (7/4) * ∑ q ∈ S, (2/(q:ℝ))^2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ (7/4)*(8/(u:ℝ)) := by
        gcongr; exact reciprocal_squares u v (by omega) hv S hsub
      _ = _ := by ring
  calc
    _ ≤ ∏ q ∈ S, (((1-1/(q:ℝ))⁻¹)^2 * Real.exp (7/(q:ℝ)^2)) :=
      Finset.prod_le_prod (fun q hq => (bound q hq).1) (fun q hq => (bound q hq).2)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, ←Finset.prod_pow, ←Real.exp_sum]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs)
        (Finset.prod_nonneg (fun _ _ => sq_nonneg _))

private theorem dyadic_card (a : ℕ) (ha : 2≤a) (S : Finset ℕ)
    (hb : S ⊆ Finset.Ico a (2*a)) (hp : ∀ q ∈ S, q.Prime) :
    (S.card:ℝ)*Real.log a ≤ Real.log 4 * (2*a) := by
  have ha' : (1:ℝ)<a := by exact_mod_cast ha
  calc
      _ = ∑ _ ∈ S, Real.log a := by simp
      _ ≤ ∑ q ∈ S, Real.log q := Finset.sum_le_sum (by
        intro q hq
        exact Real.log_le_log (by linarith) (by exact_mod_cast (Finset.mem_Ico.mp (hb hq)).1))
      _ ≤ ∑ q ∈ Nat.primesLE (2*a), Real.log q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ico.mp (hb hq)).2.le,hp q hq⟩
        · intro q hq _
          exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le)
      _ = Chebyshev.theta ((2*a:ℕ):ℝ) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ _ := by simpa using Chebyshev.theta_le_log4_mul_x (x := ((2*a:ℕ):ℝ)) (by positivity)

private theorem dyadic_weight (a t : ℕ) (ha : 2≤a) (S : Finset ℕ)
    (hb : S ⊆ Finset.Ico a (2*a)) (hp : ∀ q ∈ S, q.Prime) :
    |∑ q ∈ S, sample q t| ≤ 4*Real.log 4 / Real.log a := by
  have ha' : (1:ℝ)<a := by exact_mod_cast ha
  have hl := Real.log_pos ha'
  have hθ := dyadic_card a ha S hb hp
  calc
    _ ≤ ∑ q ∈ S, |sample q t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, (2:ℝ)/a := Finset.sum_le_sum (by
      intro q hq
      letI : Fact q.Prime := ⟨hp q hq⟩
      have hqa : (a:ℝ)≤q := by exact_mod_cast (Finset.mem_Ico.mp (hb hq)).1
      rw [sample_eq,abs_div, show |(q:ℝ)|=(q:ℝ) from abs_of_nonneg (Nat.cast_nonneg q)]
      exact div_le_div₀ (by norm_num) (abs_centered_le _ _) (by linarith) hqa)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply (le_div_iff₀ hl).2
      apply (le_of_mul_le_mul_left (a := (a:ℝ)) _ (by linarith))
      calc
        _ = 2*((S.card:ℝ)*Real.log a) := by field_simp <;> ring
        _ ≤ 2*(Real.log 4 * (2*a)) := by linarith
        _ = _ := by ring

def primesBetween (a b : ℕ) := (Finset.Ico a b).filter Nat.Prime

/-- A polylogarithmic upper bound for the Euler product paying for the
    quadratic root multiplicities. This only uses Chebyshev's theta estimate. -/
theorem ordinary_root_product (k : ℕ) (hk : 1 ≤ k) :
    (∏ q ∈ primesBetween 2 (2^(k+1)), (1+4/(q:ℝ))) ≤ Real.exp 16 * (k:ℝ)^16 := by
  let A := fun j : ℕ => ∑ q ∈ primesBetween 2 (2^(j+1)), (4:ℝ)/q
  have block (j : ℕ) (hj : 1 ≤ j) :
      ∑ q ∈ primesBetween (2^j) (2^(j+1)), (4:ℝ)/q ≤ 16/(j:ℝ) := by
    let a : ℕ := 2^j
    let S := primesBetween a (2^(j+1))
    have ha : 2 ≤ a := by simpa [a] using Nat.pow_le_pow_right (n:=2) (by decide) hj
    have hb : S ⊆ Finset.Ico a (2*a) := by
      simpa [S,a,primesBetween,pow_succ,Nat.mul_comm] using
        (Finset.filter_subset Nat.Prime (Finset.Ico (2^j) (2^(j+1))))
    have hc := dyadic_card a ha S hb (fun q hq => (Finset.mem_filter.mp hq).2)
    have hlog4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
    have hloga : Real.log (a:ℝ) = (j:ℝ)*Real.log 2 := by simp [a,Real.log_pow]
    rw [hlog4,hloga] at hc
    have hc' : (S.card:ℝ)*j ≤ 4*(a:ℝ) := by
      apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
      linarith only [hc]
    have ha' : 0<(a:ℝ) := by exact_mod_cast (show 0<a by omega)
    have hj' : 0<(j:ℝ) := by exact_mod_cast hj
    calc
      _ ≤ ∑ _ ∈ S, (4:ℝ)/a := Finset.sum_le_sum (by
        intro q hq
        exact div_le_div_of_nonneg_left (by norm_num) ha' (by exact_mod_cast (Finset.mem_Ico.mp (hb hq)).1))
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        apply (le_div_iff₀ hj').2
        field_simp
        linarith
  have hsum (j : ℕ) : A j ≤ 16 * (harmonic j : ℝ) := by
    induction j with
    | zero => simp [A,primesBetween,harmonic]
    | succ j ih =>
      let a : ℕ := 2^(j+1)
      let b : ℕ := 2^(j+1+1)
      have ha : 2≤a := by dsimp [a]; rw [pow_succ]; have := Nat.two_pow_pos j; omega
      have hab : a≤b := by dsimp [a,b]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have he : primesBetween 2 b = primesBetween 2 a ∪ primesBetween a b := by
        ext q
        simp only [primesBetween,Finset.mem_union,Finset.mem_filter,Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hlo,hhi⟩,hp⟩
          by_cases h : q<a
          · exact Or.inl ⟨⟨hlo,h⟩,hp⟩
          · exact Or.inr ⟨⟨le_of_not_gt h,hhi⟩,hp⟩
        · rintro (⟨⟨hlo,hhi⟩,hp⟩|⟨⟨hlo,hhi⟩,hp⟩)
          · exact ⟨⟨hlo,hhi.trans_le hab⟩,hp⟩
          · exact ⟨⟨ha.trans hlo,hhi⟩,hp⟩
      have hd : Disjoint (primesBetween 2 a) (primesBetween a b) := by
        apply Finset.disjoint_left.mpr
        intro q h₁ h₂
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1).2
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1).1
        omega
      change (∑ q ∈ primesBetween 2 b, (4:ℝ)/q) ≤ _
      rw [he,Finset.sum_union hd,harmonic_succ]
      push_cast
      calc
        _ ≤ 16*(harmonic j:ℝ) + 16/((j:ℝ)+1) :=
          add_le_add ih (by simpa [a,b] using block (j+1) (by omega))
        _ = _ := by ring
  have hle := (hsum k).trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by norm_num))
  apply (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans
  calc
    _ ≤ Real.exp (16*(1+Real.log k)) := Real.exp_le_exp.mpr hle
    _ = _ := by
      rw [mul_add,mul_one,Real.exp_add,show (16:ℝ)*Real.log k = 16 • Real.log (k:ℝ) by simp]
      rw [Real.exp_nsmul,Real.exp_log (by exact_mod_cast hk : 0 < (k:ℝ))]

private theorem prefix_add (W u v t : ℕ) (hw : W≤u) (hu : u≤v) :
    (∑ q ∈ primesBetween W u, sample q t) + (∑ q ∈ primesBetween u v, sample q t)
      = ∑ q ∈ primesBetween W v, sample q t := by
  have dis : Disjoint (primesBetween W u) (primesBetween u v) := by
    apply Finset.disjoint_left.mpr
    intro q h h'
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h').1).1
    omega
  rw [← Finset.sum_union dis]
  congr 1
  ext q
  simp only [primesBetween,Finset.mem_union,Finset.mem_filter,Finset.mem_Ico]
  grind

/-- Interpolation from binary checkpoints to *all* subintervals in the sifting range. -/
theorem interval_fluctuation (k W u v t : ℕ) (hk : 1≤k) (hW : 4≤W)
    (hWu : W≤u) (huv : u≤v) (hvz : v≤2^k)
    (hg : ∀ j : ℕ, j≤k →
      |∑ q ∈ primesBetween W (2^j), sample q t| ≤ 1/(k:ℝ)) :
    |∑ q ∈ primesBetween u v, sample q t| ≤ (2*Real.log 2+16*Real.log 4)/Real.log u := by
  have hu : (1:ℝ)<u := by exact_mod_cast (show 1<u by omega)
  have hlog := Real.log_pos hu
  have prefixBound (n : ℕ) (hun : u≤n) (hn : n≤2^k) :
      |∑ q ∈ primesBetween W n, sample q t| ≤ (Real.log 2+8*Real.log 4)/Real.log u := by
    let j := n.log2
    let a := 2^j
    have hnpos : n≠0 := by omega
    have hlow : a≤n := Nat.log2_self_le hnpos
    have hhigh : n<2*a := by simpa [a,j,pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n := n)
    have hj : j≤k := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      exact hlow.trans hn
    have ha : 2≤a := by omega
    let b := max W a
    have hab : a≤b := le_max_right _ _
    have hbn : b≤n := max_le (hWu.trans hun) hlow
    have hbase : |∑ q ∈ primesBetween W b, sample q t| ≤ 1/(k:ℝ) := by
      by_cases h : W≤a
      · simpa [b,max_eq_right h,a] using hg j hj
      · simp [b,max_eq_left (by omega : a≤W),primesBetween]
    have htail := dyadic_weight a t ha (primesBetween b n) (by
      intro q hq
      have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Ico.mpr ⟨hab.trans h.1,h.2.trans hhigh⟩)
      (fun _ hq => (Finset.mem_filter.mp hq).2)
    have ha1 : (1:ℝ)<a := by exact_mod_cast ha
    have hal := Real.log_pos ha1
    have hln : Real.log (u:ℝ) ≤ 2*Real.log a := by
      have hua : (u:ℝ)≤(a:ℝ)^2 := by
        exact_mod_cast (show u≤a^2 by nlinarith [Nat.mul_le_mul_right a ha])
      simpa [Real.log_pow] using Real.log_le_log (by linarith : 0<(u:ℝ)) hua
    have hku : Real.log (u:ℝ) ≤ (k:ℝ)*Real.log 2 := by
      simpa [Real.log_pow] using Real.log_le_log (by linarith : 0<(u:ℝ))
        (show (u:ℝ)≤(2:ℝ)^k by exact_mod_cast hun.trans hn)
    have h₁ : 1/(k:ℝ) ≤ Real.log 2/Real.log u := by
      apply (div_le_div_iff₀ (by exact_mod_cast hk) hlog).2
      linarith
    have h₂ : 4*Real.log 4/Real.log a ≤ 8*Real.log 4/Real.log u := by
      apply (div_le_div_iff₀ hal hlog).2
      nlinarith [mul_le_mul_of_nonneg_left hln (by positivity : 0≤Real.log 4)]
    rw [← prefix_add W b n t (le_max_left _ _) hbn]
    exact (abs_add_le _ _).trans ((add_le_add (hbase.trans h₁) (htail.trans h₂)).trans_eq (by ring))
  have h1 := prefixBound u le_rfl (huv.trans hvz)
  have h2 := prefixBound v huv hvz
  have he := prefix_add W u v t hWu huv
  rw [show (∑ q ∈ primesBetween u v, sample q t) =
    (∑ q ∈ primesBetween W v, sample q t) - (∑ q ∈ primesBetween W u, sample q t) by linarith]
  exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (by ring))

/-- Outside a single, explicitly bounded set of prime targets, the comparison
    of quadratic and ordinary Euler products holds on every sifting interval. -/
theorem typical_euler_products (k : ℕ) (hk : 128 ≤ k) :
    ∃ E : Finset ℕ, E.card * k^8 ≤ 192*(16^k).primeCounting ∧
      ∀ t < 16^k, t.Prime → t ∉ E → ∀ u v : ℕ, k^12 ≤ u → u ≤ v → v ≤ 2^k →
      (∏ q ∈ primesBetween u v, (1-density q t)⁻¹) ≤
        (∏ q ∈ primesBetween u v, (1-1/(q:ℝ))⁻¹) *
        Real.exp ((2*Real.log 2+16*Real.log 4)/Real.log u + 80/(u:ℝ)) := by
  let S := fun j : ℕ => primesBetween (k^12) (min (2^k) (2^j))
  let B := (Finset.range (k+1)).biUnion (fun j => (Finset.range (16^k)).filter
    (fun t => 1/(k:ℝ) ≤ |∑ q ∈ S j, sample q t|))
  refine ⟨B.filter Nat.Prime, relative_exceptional_block k hk (fun j => 2^j), ?_⟩
  intro t ht hprime hout u v hWu huv hvz
  have hW : 8 ≤ k^12 := by
    exact (by decide : 8 ≤ 128^12).trans (Nat.pow_le_pow_left hk 12)
  have hg (j : ℕ) (hj : j ≤ k) :
      |∑ q ∈ primesBetween (k^12) (2^j), sample q t| ≤ 1/(k:ℝ) := by
    have hmin : min (2^k) (2^j) = 2^j :=
      min_eq_right (Nat.pow_le_pow_right (by decide) hj)
    apply le_of_lt
    by_contra! h
    apply hout
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,
      Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,
      by simpa [S,hmin] using h⟩⟩, hprime⟩
  let T := primesBetween u v
  have hT : T ⊆ Finset.Ico u v := Finset.filter_subset _ _
  have h8 (q : ℕ) (hq : q∈T) : 8≤q := hW.trans (hWu.trans (Finset.mem_Ico.mp (hT hq)).1)
  have he := euler_comparison T t (fun _ hq => (Finset.mem_filter.mp hq).2) h8
  have hs := interval_fluctuation k (k^12) u v t (by omega) (by omega) hWu huv hvz hg
  have hr : ∑ q ∈ T, 40/(q:ℝ)^2 ≤ 80/(u:ℝ) := by
    calc
      _ = 10 * ∑ q ∈ T, (2/(q:ℝ))^2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ 10 * (8/(u:ℝ)) := by
        gcongr; exact reciprocal_squares u v (by omega) huv T hT
      _ = _ := by ring
  apply he.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ((le_abs_self _).trans hs) hr))
  apply Finset.prod_nonneg
  intro q hq
  have hq' : (8:ℝ)≤q := by exact_mod_cast h8 q hq
  exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ)<q)).2 (by linarith)))

end Kourovka2051.Variance

#print axioms Kourovka2051.Variance.second_moment
#print axioms Kourovka2051.Variance.exceptional_count
#print axioms Kourovka2051.Variance.window_exceptional_count
#print axioms Kourovka2051.Variance.exceptional_family
#print axioms Kourovka2051.Variance.exponential_block
#print axioms Kourovka2051.Variance.relative_exceptional_block
#print axioms Kourovka2051.Variance.euler_comparison
#print axioms Kourovka2051.Variance.crude_euler_comparison
#print axioms Kourovka2051.Variance.interval_fluctuation
#print axioms Kourovka2051.Variance.typical_euler_products
#print axioms Kourovka2051.Variance.ordinary_root_product
