import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic

open Finset
namespace Kourovka2051.Distribution

def rootSet (m : ℕ) [NeZero m] (t : ℕ) : Finset (ZMod m) :=
  univ.filter fun a => 1+a*((t:ZMod m)-a)=0

private theorem mem_roots {m : ℕ} [NeZero m] {t : ℕ} {a : ZMod m} :
    a ∈ rootSet m t ↔ 1+a*((t:ZMod m)-a)=0 := by simp [rootSet]

theorem unit_of_root {m t : ℕ} [NeZero m] {a : ZMod m} (ha : a ∈ rootSet m t) :
    IsUnit a := by
  have h := mem_roots.mp ha
  have h' : a*(a-t)=1 := by linear_combination -h
  exact ⟨⟨a,a-t,h',by simpa [mul_comm] using h'⟩,rfl⟩

theorem root_count_mul (t m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    (rootSet (m*n) t).card = (rootSet m t).card * (rootSet n t).card := by
  let e := ZMod.chineseRemainder h
  have he (a : ZMod (m*n)) : a ∈ rootSet (m*n) t ↔
      e a ∈ (rootSet m t) ×ˢ (rootSet n t) := by
    simp only [Finset.mem_product, mem_roots]
    have hz : 1+a*((t:ZMod (m*n))-a)=0 ↔ e (1+a*((t:ZMod (m*n))-a))=0 := by
      rw [map_eq_zero_iff e e.injective]
    rw [hz]
    simp only [map_add, map_one, map_mul, map_sub, map_natCast, Prod.ext_iff]
    rfl
  let ee := e.toEquiv.subtypeEquiv he
  simpa only [Fintype.card_coe, Finset.card_product] using Fintype.card_congr ee

theorem prime_root_bound (t q : ℕ) [Fact q.Prime] : (rootSet q t).card ≤ 2 := by
  by_cases h : (rootSet q t).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hx' := mem_roots.mp hx
    have hsub : rootSet q t ⊆ {x,(t:ZMod q)-x} := by
      intro y hy
      have hy' := mem_roots.mp hy
      have hh : (y-x)*((t:ZMod q)-y-x)=0 := by linear_combination hy'-hx'
      rcases mul_eq_zero.mp hh with h | h
      · simp [sub_eq_zero.mp h]
      · have h' : y=(t:ZMod q)-x := by linear_combination -h
        simp [h']
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Transfer an arithmetic-progression error to the actual quadratic sieve sequence.
For instance P can be the primes in a chosen subinterval of the upper half. -/
theorem modulus_error (t m : ℕ) [NeZero m] (P : Finset ℕ) (hp : ∀ p ∈ P, p ≤ t)
    (M E : ℝ) (hap : ∀ a : ZMod m, IsUnit a →
      |(((P.filter (fun p : ℕ => (p:ZMod m)=a)).card:ℕ):ℝ)-M| ≤ E) :
    |(((P.filter (fun p => m ∣ 1+p*(t-p))).card:ℕ):ℝ) - (rootSet m t).card*M| ≤
      (rootSet m t).card*E := by
  classical
  let R := rootSet m t
  let C := fun a : ZMod m => P.filter (fun p : ℕ => (p:ZMod m)=a)
  have hc : ((P.filter (fun p => m ∣ 1+p*(t-p))).card:ℝ) = ∑ a ∈ R, ((C a).card:ℝ) := by
    have hfin : (P.filter (fun p => m ∣ 1+p*(t-p))).card = ∑ a ∈ R, (C a).card := by
      have hpart : P.filter (fun p => m ∣ 1+p*(t-p)) = R.biUnion C := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hP,hd⟩
          refine ⟨(p:ZMod m),mem_roots.mpr ?_,Finset.mem_filter.mpr ⟨hP,rfl⟩⟩
          have h0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
          simpa [Nat.cast_sub (hp p hP)] using h0
        · rintro ⟨a,ha,hc'⟩
          obtain ⟨hP,he⟩ := Finset.mem_filter.mp hc'
          subst a
          refine ⟨hP,(ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
          simpa [Nat.cast_sub (hp p hP)] using mem_roots.mp ha
      rw [hpart,Finset.card_biUnion]
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro p hpa hpb
      exact hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
    exact_mod_cast hfin
  rw [hc]
  change |(∑ a ∈ R, ((C a).card:ℝ)) - R.card*M| ≤ R.card*E
  calc
    _ = |∑ a ∈ R, (((C a).card:ℝ)-M)| := by simp [Finset.sum_sub_distrib]
    _ ≤ ∑ a ∈ R, |((C a).card:ℝ)-M| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ R, E := Finset.sum_le_sum (fun a ha => hap a (unit_of_root ha))
    _ = _ := by simp

/-- Number of root classes at a positive modulus, extended by zero at modulus zero. -/
noncomputable def rho (t m : ℕ) : ℕ :=
  if h : m=0 then 0 else
    letI : NeZero m := ⟨h⟩
    (rootSet m t).card

private theorem rho_eq (t m : ℕ) [h : NeZero m] : rho t m = (rootSet m t).card := by
  simp [rho,h.out]

private theorem rho_prime_prod (t : ℕ) (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime) :
    rho t (∏ q ∈ D, q) ≤ 2^D.card := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.card_empty,pow_zero,rho_eq]
    exact (Finset.card_le_univ _).trans (by simp)
  | @insert q D hq ih =>
    have hD (r) (hr : r ∈ D) : r.Prime := hp r (Finset.mem_insert_of_mem hr)
    have hprime := hp q (Finset.mem_insert_self _ _)
    letI : Fact q.Prime := ⟨hprime⟩
    letI : NeZero (∏ r ∈ D, r) := ⟨Finset.prod_ne_zero_iff.mpr (fun r hr => (hD r hr).ne_zero)⟩
    have hcop : q.Coprime (∏ r ∈ D, r) := by
      exact Nat.Coprime.prod_right (fun r hr =>
        (Nat.coprime_primes hprime (hD r hr)).2 (fun he => hq (he ▸ hr)))
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, rho_eq,
      root_count_mul t _ _ hcop, pow_succ, mul_comm (2^D.card) 2]
    exact Nat.mul_le_mul (prime_root_bound t q) (by simpa only [rho_eq] using ih hD)

/-- Squarefree root multiplicity, in the form needed to sum distribution errors. -/
theorem prime_product_roots (t : ℕ) (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime)
    [NeZero (∏ q ∈ D, q)] : (rootSet (∏ q ∈ D, q) t).card ≤ 2^D.card := by
  simpa only [rho_eq] using rho_prime_prod t D hp

/-- Error after summing arbitrary signed sieve coefficients against the quadratic sequence. -/
theorem weighted_error (t : ℕ) (P D : Finset ℕ) (hp : ∀ p ∈ P, p≤t)
    (lam M E : ℕ → ℝ) (hD : ∀ m ∈ D, m≠0)
    (hap : ∀ m ∈ D, ∀ a : ZMod m, IsUnit a →
      |((P.filter (fun p : ℕ => (p:ZMod m)=a)).card:ℝ)-M m| ≤ E m) :
    |(∑ p ∈ P, ∑ m ∈ D, if m ∣ 1+p*(t-p) then lam m else 0) -
      ∑ m ∈ D, lam m * (rho t m * M m)| ≤
      ∑ m ∈ D, |lam m| * (rho t m * E m) := by
  rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  letI : NeZero m := ⟨hD m hm⟩
  have he := modulus_error t m P hp (M m) (E m) (hap m hm)
  rw [rho_eq]
  have hfactor : (∑ p ∈ P, if m ∣ 1+p*(t-p) then lam m else 0) =
      lam m * ((P.filter (fun p => m ∣ 1+p*(t-p))).card : ℝ) := by
    simp [Finset.sum_ite, mul_comm]
  rw [hfactor, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

/-- The second moment of root multiplicities costs a single ordinary Euler
    product. The estimate is uniform in the target and the set of moduli. -/
theorem root_mass (t : ℕ) (D S : Finset ℕ) (hsq : ∀ m ∈ D, Squarefree m)
    (hs : ∀ m ∈ D, m.primeFactors ⊆ S) :
    ∑ m ∈ D, (rho t m : ℝ)^2 / m ≤ ∏ q ∈ S, (1+4/(q:ℝ)) := by
  classical
  let g (T : Finset ℕ) := ∏ q ∈ T, (4/(q:ℝ))
  have inj : Set.InjOn Nat.primeFactors (D : Set ℕ) := by
    intro a ha b hb heq
    calc
      a = ∏ q ∈ a.primeFactors, q := (Nat.prod_primeFactors_of_squarefree (hsq a ha)).symm
      _ = ∏ q ∈ b.primeFactors, q := by rw [heq]
      _ = b := Nat.prod_primeFactors_of_squarefree (hsq b hb)
  have point (m : ℕ) (hm : m ∈ D) : (rho t m : ℝ)^2 / m ≤ g m.primeFactors := by
    have hprod := Nat.prod_primeFactors_of_squarefree (hsq m hm)
    have hb := rho_prime_prod t m.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq)
    rw [hprod] at hb
    have hb' : (rho t m : ℝ) ≤ (2:ℝ)^m.primeFactors.card := by exact_mod_cast hb
    have hprod' : ∏ q ∈ m.primeFactors, (q:ℝ) = (m:ℝ) := by
      simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) hprod
    unfold g
    rw [Finset.prod_div_distrib, hprod', Finset.prod_const]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    calc
      _ ≤ ((2:ℝ)^m.primeFactors.card)^2 := pow_le_pow_left₀ (by positivity) hb' _
      _ = _ := by rw [sq, ←mul_pow]; norm_num
  rw [Finset.prod_one_add]
  calc
    _ ≤ ∑ m ∈ D, g m.primeFactors := Finset.sum_le_sum point
    _ = ∑ T ∈ D.image Nat.primeFactors, g T := (Finset.sum_image inj).symm
    _ ≤ ∑ T ∈ S.powerset, g T := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro T hT
        obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hT
        exact Finset.mem_powerset.mpr (hs m hm)
      · intro T _ _
        exact Finset.prod_nonneg (fun q _ => by positivity)

/-- Pass from the ordinary distribution error to the error weighted by the
    number of quadratic roots, using only a pointwise envelope and Cauchy. -/
theorem root_weighted_error_sq (t : ℕ) (D S : Finset ℕ) (E : ℕ → ℝ) (U : ℝ)
    (hsq : ∀ m ∈ D, Squarefree m) (hs : ∀ m ∈ D, m.primeFactors ⊆ S)
    (hE : ∀ m ∈ D, 0 ≤ E m) (hU : 0 ≤ U) (henv : ∀ m ∈ D, (m:ℝ)*E m ≤ U) :
    (∑ m ∈ D, (rho t m : ℝ)*E m)^2 ≤
      (∏ q ∈ S, (1+4/(q:ℝ))) * (U * ∑ m ∈ D, E m) := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul D
    (r := fun m => (rho t m:ℝ)*E m)
    (f := fun m => (rho t m:ℝ)^2 / m) (g := fun m => U * E m)
    (fun m _ => by positivity) (fun m hm => mul_nonneg hU (hE m hm)) (by
      intro m hm
      have hm0 : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (hsq m hm).ne_zero
      calc
        _ = ((rho t m : ℝ)^2 / m) * (((m:ℝ)*E m)*E m) := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (henv m hm) (hE m hm)) (by positivity))
  rw [←Finset.mul_sum] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (root_mass t D S hsq hs)
    (mul_nonneg hU (Finset.sum_nonneg hE)))

noncomputable def rootDensity (t : ℕ) : ArithmeticFunction ℝ where
  toFun m := (rho t m : ℝ) / m.totient
  map_zero' := by simp

theorem rootDensity_mult (t : ℕ) : (rootDensity t).IsMultiplicative := by
  constructor
  · change (rho t 1:ℝ) / (Nat.totient 1:ℝ) = 1
    have h : rootSet 1 t = Finset.univ :=
      Finset.eq_univ_of_forall (fun a => mem_roots.mpr (Subsingleton.elim _ _))
    simp [rho_eq,h]
  · intro m n hmn
    by_cases hm : m=0
    · subst m; simp
    by_cases hn : n=0
    · subst n; simp
    letI : NeZero m := ⟨hm⟩
    letI : NeZero n := ⟨hn⟩
    change (rho t (m*n):ℝ) / ((m*n).totient:ℝ) = _ * _
    change _ = ((rho t m:ℝ)/m.totient) * ((rho t n:ℝ)/n.totient)
    simp only [rho_eq,root_count_mul t m n hmn,Nat.totient_mul hmn,Nat.cast_mul]
    ring

def quadratic (t p : ℕ) := 1+p*(t-p)

noncomputable def activePrimes (t z : ℕ) : Finset ℕ :=
  ((Finset.range z).filter Nat.Prime).filter (fun q => 0 < rho t q ∧ rho t q < q.totient)

private theorem prime_product_squarefree (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih =>
    have hp := hS q (Finset.mem_insert_self _ _)
    have hs (r) (hr : r∈S) := hS r (Finset.mem_insert_of_mem hr)
    have hc : q.Coprime (∏ r ∈ S, r) := Nat.Coprime.prod_right (fun r hr =>
      (Nat.coprime_primes hp (hs r hr)).2 (fun he => hq (he ▸ hr)))
    rw [Finset.prod_insert hq,Nat.squarefree_mul hc]
    exact ⟨hp.squarefree,ih hs⟩

/-- The actual Mathlib sieve for the quadratic values, including the
    multiplicities of the map from candidate primes to natural numbers. -/
noncomputable def quadraticSieve (t z : ℕ) (P : Finset ℕ) (mass : ℝ) : BoundingSieve := by
  let S := activePrimes t z
  have spec (q : ℕ) (hq : q∈S) :
      (q<z ∧ q.Prime) ∧ (0<rho t q ∧ rho t q<q.totient) := by
    simpa only [S,activePrimes,Finset.mem_filter,Finset.mem_range] using hq
  have hp (q) (hq : q∈S) : q.Prime := (spec q hq).1.2
  have hn : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have mem (q : ℕ) (h : q.Prime) (hd : q ∣ ∏ r ∈ S, r) : q∈S := by
    rw [←Nat.primeFactors_prod hp]
    exact Nat.mem_primeFactors.mpr ⟨h,hd,hn⟩
  exact {
    support := P.image (quadratic t)
    prodPrimes := ∏ q ∈ S, q
    prodPrimes_squarefree := prime_product_squarefree S hp
    weights := fun n => ((P.filter (fun p => quadratic t p=n)).card : ℝ)
    weights_nonneg := fun _ => Nat.cast_nonneg _
    totalMass := mass
    nu := rootDensity t
    nu_mult := rootDensity_mult t
    nu_pos_of_prime := fun q h hd => by
      have hq := (spec q (mem q h hd)).2.1
      change 0 < (rho t q:ℝ)/q.totient
      exact div_pos (by exact_mod_cast hq) (by exact_mod_cast Nat.totient_pos.mpr h.pos)
    nu_lt_one_of_prime := fun q h hd => by
      have hq := (spec q (mem q h hd)).2.2
      change (rho t q:ℝ)/q.totient < 1
      apply (div_lt_one (by exact_mod_cast Nat.totient_pos.mpr h.pos)).mpr
      exact_mod_cast hq }

private theorem weighted_values (t : ℕ) (P : Finset ℕ) (F : ℕ → Prop) [DecidablePred F] :
    (∑ n ∈ P.image (quadratic t), if F n then
      ((P.filter (fun p => quadratic t p=n)).card:ℝ) else 0) =
      ((P.filter (fun p => F (quadratic t p))).card:ℝ) := by
  rw [←Finset.sum_filter]
  let T := (P.image (quadratic t)).filter F
  have he : P.filter (fun p => quadratic t p∈T) = P.filter (fun p => F (quadratic t p)) := by
    ext p
    simp only [T,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Finset.mem_image_of_mem _ h.1,h.2⟩⟩
  exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter P T (quadratic t)).trans (congrArg Finset.card he)

theorem quadraticSieve_sifted (t z : ℕ) (P : Finset ℕ) (mass : ℝ) :
    (quadraticSieve t z P mass).siftedSum =
      ((P.filter (fun p => (quadraticSieve t z P mass).prodPrimes.Coprime (quadratic t p))).card:ℝ) :=
  weighted_values t P _

theorem quadraticSieve_multSum (t z m : ℕ) (P : Finset ℕ) (mass : ℝ) :
    (quadraticSieve t z P mass).multSum m = ((P.filter (fun p => m ∣ quadratic t p)).card:ℝ) :=
  weighted_values t P _

private theorem nonzero_mod_two :
    ∀ a b : ZMod 2, b≠0 → 1+a*(b-a)≠0 := by decide

private theorem nonzero_mod_three :
    ∀ a b : ZMod 3, b≠0 → 1+a*(b-a)≠0 := by decide

/-- Every small prime divisor of an actual value is present in the sifting
    product. For prime targets above three the moduli two and three have no roots. -/
theorem active_of_dvd (t z p q : ℕ) (ht : t.Prime) (ht3 : 3<t) (hp : p≤t)
    (hq : q.Prime) (hz : q<z) (hd : q ∣ quadratic t p) : q∈activePrimes t z := by
  letI : Fact q.Prime := ⟨hq⟩
  have hroot : (p:ZMod q) ∈ rootSet q t := by
    rw [mem_roots]
    have he := (ZMod.natCast_eq_zero_iff (quadratic t p) q).2 hd
    simpa [quadratic,Nat.cast_sub hp] using he
  have hsmall : 4≤q := by
    by_contra! h
    have hn : (t:ZMod q) ≠ 0 := by
      intro he
      rcases (Nat.dvd_prime ht).1 ((ZMod.natCast_eq_zero_iff t q).1 he) with h1|h2
      · exact hq.ne_one h1
      · omega
    have hr := mem_roots.mp hroot
    have h2 := hq.two_le
    rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
    · exact nonzero_mod_two _ _ hn hr
    · exact nonzero_mod_three _ _ hn hr
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz,hq⟩, ?_, ?_⟩
  · rw [rho_eq]; exact Finset.card_pos.mpr ⟨_,hroot⟩
  · rw [rho_eq,Nat.totient_prime hq]
    have := prime_root_bound t q
    omega

/-- Positive sifted weight gives a genuine candidate with no prime divisor
    below the cutoff, including at the two small primes. -/
theorem rough_witness_of_positive_sieve (t z : ℕ) (P : Finset ℕ) (mass : ℝ)
    (ht : t.Prime) (ht3 : 3<t) (hP : ∀ p∈P, p≤t)
    (hpos : 0 < (quadraticSieve t z P mass).siftedSum) :
    ∃ p ∈ P, ∀ q : ℕ, q.Prime → q ∣ quadratic t p → z≤q := by
  rw [quadraticSieve_sifted] at hpos
  have hcard : 0 < (P.filter (fun p =>
      (quadraticSieve t z P mass).prodPrimes.Coprime (quadratic t p))).card := by
    exact_mod_cast hpos
  obtain ⟨p,h⟩ := Finset.card_pos.mp hcard
  obtain ⟨hp,hcop⟩ := Finset.mem_filter.mp h
  refine ⟨p,hp,?_⟩
  intro q hq hd
  by_contra! hz
  have hmem := active_of_dvd t z p q ht ht3 (hP p hp) hq hz hd
  have hd' : q ∣ (quadraticSieve t z P mass).prodPrimes :=
    Finset.dvd_prod_of_mem (fun r : ℕ => r) hmem
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hd',hd⟩) hcop

end Kourovka2051.Distribution

#print axioms Kourovka2051.Distribution.unit_of_root
#print axioms Kourovka2051.Distribution.root_count_mul
#print axioms Kourovka2051.Distribution.prime_root_bound
#print axioms Kourovka2051.Distribution.modulus_error
#print axioms Kourovka2051.Distribution.prime_product_roots
#print axioms Kourovka2051.Distribution.weighted_error
#print axioms Kourovka2051.Distribution.root_mass
#print axioms Kourovka2051.Distribution.root_weighted_error_sq
#print axioms Kourovka2051.Distribution.quadraticSieve
#print axioms Kourovka2051.Distribution.quadraticSieve_sifted
#print axioms Kourovka2051.Distribution.quadraticSieve_multSum
#print axioms Kourovka2051.Distribution.rough_witness_of_positive_sieve
