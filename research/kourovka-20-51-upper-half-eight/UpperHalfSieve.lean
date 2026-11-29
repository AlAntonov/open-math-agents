import Mathlib.Data.Nat.Factors
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace Kourovka2051.UpperHalf

private theorem product_bound (A : ℕ) (l : List ℕ) (h : ∀ r ∈ l, A ≤ r^100) :
    A^l.length ≤ l.prod^100 := by
  induction l with
  | nil => simp
  | cons r l ih =>
    change A^(l.length+1) ≤ (r*l.prod)^100
    rw [pow_succ, mul_pow, Nat.mul_comm (A^l.length) A]
    exact Nat.mul_le_mul (h r List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- The roughness threshold X^(23/100) written without any rounding. -/
theorem eight_factors {X t p : ℕ} (hX : 1 < X) (ht : t ≤ 2*X)
    (hp : p < t) (hu : t < 2*p)
    (hr : ∀ r : ℕ, r.Prime → r ∣ 1+p*(t-p) → X^23 ≤ r^100) :
    (1+p*(t-p)).primeFactorsList.length ≤ 8 := by
  let d := t-p
  have hd : p+d=t := by dsimp [d]; omega
  have hdp : d < p := by omega
  have hbound : 1+p*d ≤ X^2 := by
    have hsum : (p+d)^2 ≤ (2*X)^2 := Nat.pow_le_pow_left (by omega) 2
    zify at hsum hdp ⊢
    nlinarith [mul_nonneg (show (0:ℤ) ≤ p-d-1 by omega)
      (show (0:ℤ) ≤ p-d+1 by omega)]
  let n := 1+p*d
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h := product_bound (X^23) n.primeFactorsList (by
    intro r hmem
    exact hr r (Nat.prime_of_mem_primeFactorsList hmem)
      (Nat.dvd_of_mem_primeFactorsList hmem))
  rw [Nat.prod_primeFactorsList hn] at h
  change n.primeFactorsList.length ≤ 8
  by_contra! hlen
  have hh : (X^23)^9 ≤ (X^23)^n.primeFactorsList.length :=
    Nat.pow_le_pow_right (by positivity) (by omega)
  have he := hh.trans (h.trans (Nat.pow_le_pow_left hbound 100))
  rw [← pow_mul, ← pow_mul] at he
  exact (not_le_of_gt (Nat.pow_lt_pow_right hX (by decide : 2*100 < 23*9))) he

/-- Parametrization responsible for the complete quadratic-character mean. -/
def hyperbolaEquiv (K : Type*) [Field K] (h2 : (2:K) ≠ 0) :
    {z : K × K // z.2^2 = z.1^2 + 4} ≃ {a : K // a ≠ 0} where
  toFun z := ⟨z.val.2 - z.val.1, by
    intro h
    have hz := z.property
    rw [sub_eq_zero.mp h] at hz
    have h4 : (4:K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1 <;> ring
    exact h4 (by linear_combination -hz)⟩
  invFun a := ⟨((4/a.val-a.val)/2, (4/a.val+a.val)/2), by
    dsimp; field_simp [h2, a.property] <;> ring⟩
  left_inv z := by
    obtain ⟨⟨a,b⟩, hz⟩ := z
    change b^2=a^2+4 at hz
    have hh : b-a ≠ 0 := by
      intro hab
      rw [sub_eq_zero.mp hab] at hz
      apply mul_ne_zero h2 h2
      linear_combination -hz
    have hquo : 4/(b-a) = b+a := (div_eq_iff hh).2 (by linear_combination -hz)
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> rw [hquo] <;> field_simp [h2] <;> ring
  right_inv a := by
    apply Subtype.ext
    dsimp
    field_simp [h2, a.property] <;> ring

/-- Exact total of the square-root counts, before centering in the variance. -/
theorem total_roots (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2:K) ≠ 0) :
    (∑ a : K, Fintype.card {b : K // b^2 = a^2+4}) = Fintype.card K - 1 := by
  classical
  let e : (Σ a : K, {b : K // b^2 = a^2+4}) ≃ {z : K × K // z.2^2 = z.1^2+4} :=
    { toFun := fun ⟨a,b⟩ => ⟨(a,b.val), b.property⟩
      invFun := fun ⟨z,h⟩ => ⟨z.1, z.2, h⟩
      left_inv := by rintro ⟨a,b,h⟩; rfl
      right_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl }
  rw [← Fintype.card_sigma, Fintype.card_congr (e.trans (hyperbolaEquiv K h2))]
  simpa using (Fintype.card_of_subtype (Finset.univ.erase (0:K))
    (fun x => by simp : ∀ x : K, x ∈ Finset.univ.erase (0:K) ↔ x ≠ 0))

/-- Local roots for the quadratic sieve are square roots of t²+4. -/
theorem local_root_iff {K : Type*} [Field K] (h2 : (2:K) ≠ 0) (t p : K) :
    1+p*(t-p)=0 ↔ (2*p-t)^2=t^2+4 := by
  have h4 : (4:K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1 <;> ring
  constructor
  · intro h; linear_combination -4*h
  · intro h
    apply (mul_eq_zero.mp (show (4:K)*(1+p*(t-p))=0 by linear_combination -h)).resolve_left h4

/-- Finite union bound for witnesses with a small gap d=t-p. -/
theorem short_gap_count (X H : ℕ) :
    ((Finset.Ioc X (2*X)).filter fun t => t.Prime ∧
      ∃ p ∈ Finset.range t, p.Prime ∧ t-p ≤ H ∧ (1+p*(t-p)).Prime).card ≤
    ∑ d ∈ Finset.Icc 1 H, ((Finset.Ioc X (2*X)).filter fun t =>
      d < t ∧ (t-d).Prime ∧ t.Prime ∧ (1+d*(t-d)).Prime).card := by
  classical
  apply le_trans _ (Finset.card_biUnion_le)
  apply Finset.card_le_card
  intro t ht
  obtain ⟨htI, hprime, p, hp, hpp, hd, hq⟩ := Finset.mem_filter.mp ht
  have hpt := Finset.mem_range.mp hp
  have hpos := hpp.pos
  apply Finset.mem_biUnion.mpr
  refine ⟨t-p, Finset.mem_Icc.mpr ⟨by omega, hd⟩, Finset.mem_filter.mpr ⟨htI, by omega, ?_, hprime, ?_⟩⟩
  · simpa [show t-(t-p)=p by omega] using hpp
  · simpa [show t-(t-p)=p by omega, Nat.mul_comm] using hq

end Kourovka2051.UpperHalf

#print axioms Kourovka2051.UpperHalf.eight_factors
#print axioms Kourovka2051.UpperHalf.hyperbolaEquiv
#print axioms Kourovka2051.UpperHalf.total_roots
#print axioms Kourovka2051.UpperHalf.local_root_iff
#print axioms Kourovka2051.UpperHalf.short_gap_count
