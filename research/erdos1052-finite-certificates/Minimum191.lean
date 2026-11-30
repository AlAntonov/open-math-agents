import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1

 /-!
Minimum 191 in the 71, 73, 127 residual equation.
The generic census, row checker, and normalization are from kaleidoKurt's
PR 107144 and its credited predecessors. JinhyeokYun reported the numerical
minimum-191 search in PR 101329. Here each branch is generated from the
certified catalogue after removing 191, with one factor of three remaining.
-/


/-!
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := rapid_smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenParentRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenParentRapid

namespace OMA.ElevenParentRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [rapid_smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (rapid_tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [rapid_fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.rapid_smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

end OMA.ElevenParentRapid

/-! Checked dyadic rows used in the 71, 73 and 127 branch.
The row algorithm and the range and completeness proofs are taken from the
credited 23-and-31 certificate. The 2,000 row witnesses are specific to this branch. -/
namespace OMA.ResidualRows
open ElevenCensusReplay Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  simp only [baseline,ElevenCensusReplay.choices,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

/-- Bit j marks a surviving dyadic candidate 2*d*2^j-1. -/
private def survivors : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, z, m =>
    if m == 0 then [] else
    let xs := survivors n (2*z) (m/2)
    if m%2 == 1 then (z-1)::xs else xs
private def r (d v : Nat) (left right : Cache) : Cache :=
  .node d (((2*d) <<< (v%64))-2) (survivors (v%64) (2*d) (v/64)) left right
private def l (d v : Nat) : Cache := r d v .nil .nil

def rr32 : Cache := (r 3337 17507 (r 743 134226591 (r 127 1073741870 (r 47 524848 (r 3 8461266 (l 1 68740716028) (l 31 5772704814189)) (r 73 16846892 (l 71 524466) (l 93 4873))) (r 281 8796093022379 (r 213 520 (l 191 52) (l 219 4107)) (r 381 86219 (l 283 65576) (l 383 8329)))) (r 1523 138 (r 849 330 (r 761 19 (l 751 268) (l 843 6791)) (r 1123 16781348 (l 991 65822) (l 1457 33440))) (r 2251 1048 (r 1697 532501 (l 1531 1140921452) (l 2201 2147485859)) (r 2971 5389 (l 2263 13) (l 3061 78))))) (r 6791 16 (r 5921 31 (r 3937 262239 (r 3371 12 (l 3369 328) (l 3431 163)) (r 5183 2204 (l 3967 4211811) (l 5827 13))) (r 6121 16846943 (r 6007 262170 (l 5969 8589934622) (l 6091 66575)) (r 6673 12 (l 6143 663710) (l 6737 655)))) (r 9271 1048925 (r 8191 4398046516328 (r 7927 1140850717 (l 7873 65816) (l 7933 4387)) (r 8977 39 (l 8803 285) (l 9017 2130591))) (r 13561 4378857502 (r 11887 1110 (l 9343 1048623) (l 12241 21239137)) (r 13943 8522277 (l 13723 24) .nil)))))
def rr33 : Cache := (r 79733 8396827 (r 47461 65567 (r 24257 549755945511 (r 20659 67387416 (r 19951 268436571 (l 18541 21748797473) (l 20513 2130068)) (r 23311 1047 (l 20731 65570) (l 23773 69644))) (r 35687 534 (r 24571 268436570 (l 24481 1327139) (l 26947 67125274)) (r 36067 274945294372 (l 35941 273944667) (l 39901 16777304)))) (r 70361 22 (r 54031 4171 (r 48991 17592253169705 (l 47533 11) (l 49141 1358959645)) (r 63463 32 (l 62983 18) (l 63487 23))) (r 72031 93 (r 71881 16406 (l 70423 4120) (l 71957 34896619556)) (r 74167 67371035 (l 72343 1114134) (l 79523 522))))) (r 142621 4294967581 (r 107791 69645 (r 94361 14 (r 81979 67125271 (l 79801 16782360) (l 82051 275)) (r 103447 24 (l 97927 67125280) (l 106783 1048858))) (r 125857 4194325 (r 108701 2147483812 (l 108061 67108885) (l 111763 21)) (r 131071 285230122 (l 126943 1118238) (l 140863 16777243)))) (r 189281 13 (r 149503 268435490 (r 144061 23 (l 143743 4294967582) (l 144271 16777241)) (r 164323 4104 (l 159821 13) (l 185039 532))) (r 208783 10 (r 194911 4115 (l 194437 16415) (l 195967 31)) (r 223087 4210706 (l 215519 7) .nil)))))
def rr16 : Cache := (r 16381 65574 rr32 rr33)
def rr34 : Cache := (r 507901 16777243 (r 391711 4299227229 (r 289633 26 (r 278471 2184 (r 262111 68786585696 (l 253951 5372908639) (l 278287 83)) (r 281657 661 (l 279527 526871) (l 289591 4120))) (r 331711 277 (r 292421 162 (l 290701 267281) (l 317809 1048914)) (r 384977 539107357 (l 370031 16) (l 388111 17181000030)))) (r 434591 20 (r 425413 13 (r 420391 268701719 (l 413741 32920) (l 423799 68158744)) (r 429941 139 (l 426497 16) (l 434431 9))) (r 446833 1048595 (r 435737 654 (l 434803 285212699) (l 439121 8388769)) (r 503809 1043 (l 448439 2228244) (l 507811 16778260))))) (r 642619 262226 (r 574771 262168 (r 558983 40971 (r 524287 17179870313 (l 524221 4311744544) (l 556573 4113)) (r 563243 2097171 (l 562817 2138128) (l 570991 262163))) (r 581561 32 (r 579109 16722 (l 578671 4179) (l 579583 65815)) (r 635617 4195345 (l 597943 22) (l 637367 8388631)))) (r 769907 36315294 (r 658241 17 (r 655321 1064986 (l 642661 262167) (l 656407 278609)) (r 745951 81943 (l 663353 2078) (l 751967 167911958))) (r 780161 2192 (r 776221 4294987806 (l 770047 71303209) (l 777367 16466)) (r 783487 27 (l 783421 1090519321) .nil)))))
def rr35 : Cache := (r 1285237 10 (r 1117981 17 (r 989953 268 (r 892351 4116 (r 869111 2069 (l 854263 268435479) (l 871427 8396823)) (r 974333 139 (l 893593 26) (l 974357 557075))) (r 1040257 4194337 (r 1007491 4115 (l 1006729 4214866) (l 1015423 283)) (r 1048573 268501024 (l 1048447 4456543) (l 1112893 4108)))) (r 1157341 13 (r 1140079 22 (r 1122661 1043 (l 1118077 16459) (l 1126627 86)) (r 1147337 32784 (l 1140967 67125269) (l 1149943 4296016156))) (r 1169683 1048603 (r 1163051 23 (l 1158217 16) (l 1163263 4132)) (r 1195813 268439577 (l 1186561 1346633756) .nil)))) (r 1681373 8337 (r 1554607 83 (r 1503743 144 (r 1316411 559124 (l 1312813 65557) (l 1491967 26)) (r 1517221 4172 (l 1514057 8206) (l 1518721 1037))) (r 1572511 5145 (r 1564481 134217760 (l 1554733 4112) (l 1566847 26)) (r 1654963 4363 (l 1572607 262162) (l 1655081 11)))) (r 1738469 521 (r 1719313 65551 (r 1701703 69899 (l 1695149 23) (l 1708543 24)) (r 1735807 89 (l 1722247 16405) (l 1738151 18))) (r 1787113 65809 (r 1770761 14 (l 1756483 268435490) (l 1784513 545259554)) (r 1967131 65868 (l 1793683 65804) .nil)))))
def rr17 : Cache := (r 786271 4259859 rr34 rr35)
def rr8 : Cache := (r 253921 268435483 rr16 rr17)
def rr36 : Cache := (r 3120643 20 (r 2621093 43025 (r 2245039 66582 (r 2096893 38 (r 2031103 278 (l 2029567 1041) (l 2080387 263192)) (r 2230667 40976 (l 2227487 8208) (l 2236153 15))) (r 2318053 21 (r 2301671 2147516446 (l 2253253 1052689) (l 2302577 537526298)) (r 2373247 85 (l 2325613 10) (l 2542471 20)))) (r 2960623 17 (r 2632891 262168 (r 2625383 2630289 (l 2623693 1048591) (l 2632837 1050)) (r 2653687 263249 (l 2644069 4194322) (l 2960497 1040))) (r 3104887 103 (r 3034441 11 (l 2983889 9) (l 3079627 16)) (r 3109213 15 (l 3109087 18) (l 3120517 83))))) (r 3959621 17 (r 3422269 65811 (r 3310273 17 (r 3135487 1052 (l 3128771 27) (l 3309881 32781)) (r 3369731 18 (l 3364303 273) (l 3390391 1049627))) (r 3576343 16777239 (r 3478361 8 (l 3471613 23) (l 3541331 23)) (r 3897331 275 (l 3587293 10) (l 3934261 278606)))) (r 4505873 146 (r 4454941 65615 (r 4194271 1048861 (l 4063201 81) (l 4452401 16)) (r 4472401 268 (l 4471793 2060) (l 4472431 1035))) (r 4603061 14 (r 4507577 9 (l 4506511 16408) (l 4600447 1046)) (r 4632799 22 (l 4605247 26) .nil)))))
def rr37 : Cache := (r 6879161 2063 (r 5952937 1032 (r 5247103 6 (r 5067553 69648 (r 4636663 4125 (l 4635823 17) (l 4746493 4114)) (r 5114201 10 (l 5108947 1044) (l 5136353 654))) (r 5265857 15 (r 5252861 15 (l 5247313 15) (l 5258263 14)) (r 5820509 10 (l 5307373 14) (l 5825473 4114)))) (r 6241033 16 (r 6160337 8223 (r 6027547 21 (l 6014971 1042) (l 6074977 4194327)) (r 6221857 12 (l 6209773 1048604) (l 6240907 4194321))) (r 6725491 65551 (r 6290047 84 (l 6267367 1045) (l 6620561 6)) (r 6873883 12 (l 6780737 2695) .nil)))) (r 8943721 12 (r 8062849 16654 (r 7026641 13 (r 6915697 1098 (l 6888797 8945686) (l 6952817 19)) (r 7868521 15 (l 7626001 65547) (l 8059801 21))) (r 8126431 1095763290 (r 8125441 23 (l 8123383 21) (l 8126401 83)) (r 8909881 14 (l 8908759 13) (l 8935847 131215)))) (r 9210449 33554453 (r 9147937 1036 (r 9065051 2064 (l 9012953 35684501) (l 9138539 17)) (r 9198493 19 (l 9187561 269) (l 9199543 26))) (r 9306041 152 (r 9265741 1310993 (l 9233407 23) (l 9266839 4109)) (r 9492991 1048595 (l 9357281 549890556066) .nil)))))
def rr18 : Cache := (r 4632871 333 rr36 rr37)
def rr38 : Cache := (r 13478893 16777235 (r 12031441 16400 (r 10493239 4194322 (r 10205753 33555093 (r 10134727 15 (l 10126091 2188) (l 10134827 2147483675)) (r 10411333 16 (l 10228331 7) (l 10492189 1102))) (r 10577407 80 (r 10516453 8 (l 10501531 4194321) (l 10531783 275)) (r 11934287 654 (l 10614713 131093) (l 11935697 23)))) (r 12534271 4456471 (r 12171083 7 (r 12053563 269 (l 12031471 65807) (l 12126017 14)) (r 12436729 11 (l 12319217 8211) (l 12474367 13))) (r 13137769 5129 (r 12540421 1311000 (l 12535807 16403) (l 12580093 25)) (r 13450793 12 (l 13239703 12) (l 13477393 1048592))))) (r 16121761 16405 (r 13805027 141 (r 13743787 262236 (r 13561567 16 (l 13561441 262223) (l 13612751 144)) (r 13757921 13 (l 13746643 69645) (l 13796863 22))) (r 14193901 9 (r 13913657 8389142 (l 13906903 10) (l 14165897 2182)) (r 14305591 1314832 (l 14304133 269549596) (l 15737047 12)))) (r 16252861 28 (r 16248823 26 (r 16123903 12 (l 16121887 278612) (l 16248703 4122)) (r 16250851 4194327 (l 16249951 8) (l 16252801 4194327))) (r 17843677 8 (r 16646017 16469 (l 16252897 88) (l 16777183 27)) (r 17889727 16465 (l 17889601 16781332) .nil)))))
def rr39 : Cache := (r 24638387 17 (r 20395553 34834 (r 18420991 16778263 (r 18241217 527 (r 18028391 2189 (l 18023491 75) (l 18030521 20)) (r 18295747 73 (l 18255361 1131542) (l 18395863 65550))) (r 18986881 278 (r 18538423 69647 (l 18466303 281) (l 18609881 2069)) (r 19758377 12 (l 19134103 4104) (l 20339743 272)))) (r 20989261 15 (r 20563943 33292 (r 20435741 17 (l 20411647 15) (l 20560961 11)) (r 20821543 16 (l 20761891 1118223) (l 20984377 76))) (r 23871347 523 (r 21346733 8 (l 21154813 4112) (l 23867117 13)) (r 24062851 13 (l 23871457 20) .nil)))) (r 27555761 11 (r 27014237 2056 (r 25079311 268697623 (r 24887809 1048848 (l 24641489 29) (l 25034561 8388643)) (r 25161727 18 (l 25083391 1045) (l 26904833 15))) (r 27487573 69651 (r 27333367 22 (l 27122947 16400) (l 27378151 4103)) (r 27515651 32784 (l 27492163 18) (l 27517487 8209)))) (r 28594903 8 (r 28332049 8 (r 27593233 7 (l 27555881 2070) (l 27811481 12)) (r 28386271 7 (l 28332103 262) (l 28555073 32780))) (r 31178647 1099 (r 30205067 10250 (l 30203093 13) (l 31177591 4194322)) (r 32243773 1052688 (l 31739161 11) .nil)))))
def rr19 : Cache := (r 17960029 339 rr38 rr39)
def rr9 : Cache := (r 9568183 19 rr18 rr19)
def rr4 : Cache := (r 2013457 278547 rr8 rr9)
def rr40 : Cache := (r 37219691 2073 (r 36046981 16653 (r 33292033 21 (r 32505727 23 (r 32251903 23 (l 32251777 262161) (l 32501857 83)) (r 32505793 24 (l 32505763 16777241) (l 33288097 17))) (r 35770439 11 (r 33554167 1056 (l 33548287 32) (l 35342449 73)) (r 35920057 17 (l 35779207 262221) (l 35925151 1099)))) (r 36778057 72 (r 36061153 17 (r 36054581 140 (l 36051811 1294) (l 36060971 12)) (r 36482387 2073 (l 36260173 5) (l 36591493 69643))) (r 37067647 262228 (r 36803071 18 (l 36783391 1100) (l 37063681 16)) (r 37137467 152 (l 37093093 14) (l 37209727 16397))))) (r 41973247 13 (r 40361743 267 (r 37429697 2065 (r 37224377 2097177 (l 37224163 1048857) (l 37429123 20)) (r 38272951 1053716 (l 38268133 17) (l 38273023 285212695))) (r 40808741 13 (r 40504363 12 (l 40503241 262416) (l 40679269 4113)) (r 41085641 7 (l 40823011 1310993) (l 41940497 12)))) (r 48504641 8390677 (r 42309559 8 (r 42127297 78 (l 42010343 663568) (l 42309349 267)) (r 42457087 1050 (l 42454591 16412) (l 48498911 12))) (r 49277009 19 (r 48892079 8204 (l 48560047 21) (l 49209343 9)) (r 49747297 262157 (l 49282931 8388627) .nil)))))
def rr41 : Cache := (r 56747791 12 (r 54673361 524314 (r 53389657 16 (r 50320351 82960 (r 50137111 1376530 (l 50063201 8388632) (l 50138623 24)) (r 52962521 34956 (l 52545107 11) (l 52964833 12))) (r 54451003 7 (r 53810047 15 (l 53810017 76) (l 54450973 21)) (r 54663397 1038 (l 54454423 1048591) (l 54673337 2621464)))) (r 55623103 18 (r 55219981 1065044 (r 55111691 526357 (l 54975101 146) (l 55185343 11)) (r 55319903 13 (l 55220107 1042) (l 55622891 11))) (r 56203211 12 (r 55768367 532625 (l 55627577 138) (l 56123401 13)) (r 56663587 73 (l 56213431 73) .nil)))) (r 66576067 1043 (r 64503427 262225 (r 61871317 1038 (r 57188503 4109 (l 57110527 262164) (l 57194551 10)) (r 63445103 13 (l 62357293 266) (l 64502791 11))) (r 65003683 269 (r 64946143 10 (l 64930057 1104) (l 64983427 262161)) (r 65011447 274877924386 (l 65003713 4113) (l 66572383 15)))) (r 72095033 2105360 (r 71268949 65552 (r 67108351 1048863 (l 66584449 268435480) (l 70684897 10)) (r 71558413 20 (l 71477759 6) (l 71841247 262159))) (r 73552147 16396 (r 73491217 11 (l 72105373 11) (l 73530607 1035)) (r 73566781 80 (l 73557439 9) .nil)))))
def rr20 : Cache := (r 49930303 12 rr40 rr41)
def rr42 : Cache := (r 84918199 282895 (r 81582929 13 (r 75938761 16399 (r 74135293 65547 (r 74125879 4364 (l 73858247 14) (l 74125927 1035)) (r 74439737 32913 (l 74177413 14) (l 74448683 8724))) (r 79024531 1036 (r 76536631 16395 (l 76528513 16777494) (l 76545829 1048850)) (r 80945609 8208 (l 80723359 74) (l 81008657 12)))) (r 83872111 25 (r 83047493 131089 (r 81645953 16 (l 81612613 8) (l 83047373 528)) (r 83290591 12 (l 83289541 81935) (l 83363689 1034))) (r 84250783 15 (r 84245831 524432 (l 83945839 4112) (l 84250303 65804)) (r 84902723 32906 (l 84254593 19) (l 84917983 1048595))))) (r 99494467 9 (r 97200097 14 (r 96991901 34828 (r 94735777 10 (l 93209723 9) (l 96251497 24)) (r 97034407 13 (l 97009091 8388627) (l 97116127 73))) (r 98553971 134742043 (r 97795969 1052756 (l 97200127 15) (l 98400667 12)) (r 99356287 19 (l 98554111 17490) (l 99356671 4115)))) (r 100335583 65560 (r 100138817 136445980 (r 99551743 23 (l 99502849 263182) (l 100126211 32913)) (r 100278271 16402 (l 100266031 15) (l 100323367 67108886))) (r 105929657 32780 (r 100646911 4110 (l 100628483 12) (l 105102121 1302)) (r 107620033 9 (l 107620003 65547) .nil)))))
def rr43 : Cache := (r 142762657 76 (r 123743339 9 (r 112426861 1099 (r 110377097 12 (r 109781261 16 (l 108492511 11) (l 109972021 16403)) (r 111078151 10 (l 110439961 15) (l 111246137 34833))) (r 114220927 16393 (r 113486311 70 (l 113328577 10) (l 114220543 270)) (r 114793303 14 (l 114379831 8) (l 122740229 8202)))) (r 129950473 268 (r 128861311 65551 (r 124710293 147 (l 123745877 650) (l 126700423 4110)) (r 129006853 14 (l 128958721 1099) (l 129852187 11))) (r 142450303 4105 (r 133152769 66581 (l 130022401 5138) (l 133168771 65557)) (r 142556989 4113 (l 142476641 11) .nil)))) (r 147734401 67372053 (r 147078977 147 (r 144208313 2064 (r 143680231 79 (l 142955447 10) (l 144081151 14)) (r 146042761 16401 (l 145929689 15) (l 147052237 1042))) (r 147324647 32907 (r 147192733 4112 (l 147085753 8) (l 147214303 16)) (r 147707477 8 (l 147367889 22) (l 147730423 23)))) (r 151868251 9 (r 148549741 13 (r 148354543 13 (l 148270519 10) (l 148373221 13)) (r 148879403 40979 (l 148549867 16401) (l 148897663 23))) (r 153047683 14 (r 151887871 77 (l 151869331 14) (l 151895047 19)) (r 153073189 1039 (l 153064063 1118482) .nil)))))
def rr21 : Cache := (r 107817613 4107 rr42 rr43)
def rr10 : Cache := (r 73607041 12 rr20 rr21)
def rr44 : Cache := (r 200523871 1052692 (r 192502963 4110 (r 168500537 2060 (r 166442557 15 (r 163165811 7 (l 163164233 524431) (l 163292047 11)) (r 167891869 19 (l 166727251 78) (l 168088121 32779))) (r 189479809 9 (r 169807621 1048592 (l 169217869 9) (l 186102187 8)) (r 190970447 140 (l 190493983 4106) (l 192479071 13)))) (r 198689087 25 (r 195591937 82 (r 194060887 16396 (l 192503551 267) (l 194203297 74)) (r 197108221 18 (l 197096191 1064978) (l 197130737 15))) (r 199708897 262162 (r 198989569 20491 (l 198712831 85) (l 199102471 65616)) (r 200277443 534 (l 200253377 18) (l 200519821 1114130))))) (r 222183233 2097176 (r 216984961 16649 (r 201281407 1045 (r 200555743 275 (l 200548351 16777235) (l 200669701 268435483)) (r 213534371 9 (l 211850083 12) (l 213770551 11))) (r 220745177 8 (r 220446977 25 (l 219900403 265) (l 220447489 266575)) (r 220878901 4103 (l 220766107 15) (l 222142741 12)))) (r 226633151 17 (r 222619577 131603 (r 222514693 9 (l 222510307 1035) (l 222618511 14)) (r 223073467 19 (l 223073341 4176) (l 224853721 74))) (r 226972621 19 (r 226960381 13 (l 226656751 4365) (l 226963351 8)) (r 228889093 9 (l 228400283 10) .nil)))))
def rr45 : Cache := (r 297758947 1043 (r 287360461 262414 (r 260045791 4277268 (r 257755009 9 (r 251434501 16396 (l 229566853 7) (l 253768171 16649)) (r 257950081 13 (l 257917441 5259282) (l 259979263 16781336))) (r 285525313 12 (r 266305411 79 (l 260046847 22) (l 285523919 9)) (r 286163131 265 (l 285903109 13) (l 286194751 11)))) (r 294392731 14 (r 288487271 8 (r 288414487 11 (l 287364709 267) (l 288416383 12)) (r 294282721 1035 (l 291859331 15) (l 294350653 17))) (r 295460863 29 (r 294649013 151 (l 294428671 1036) (l 295424797 262167)) (r 296746159 13 (l 296710501 76) .nil)))) (r 329023087 10 (r 316295227 11 (r 303775741 4264212 (r 297793303 272 (l 297793241 143) (l 303720121 11)) (r 306151423 23 (l 303792127 16) (l 306181783 16))) (r 325433869 5132 (r 322893817 13 (l 322893661 4107) (l 323773459 20559)) (r 326584087 14 (l 326331713 144) (l 326972537 11)))) (r 336983323 11 (r 335750047 8 (r 335488253 15 (l 333454501 4107) (l 335524351 14)) (r 336080383 13 (l 335832631 262224) (l 336973981 18))) (r 338476399 262159 (r 337018249 4169 (l 337001003 2186) (l 338474791 1032)) (r 339594511 13 (l 338477053 10) .nil)))))
def rr22 : Cache := (r 228890551 72 rr44 rr45)
def rr46 : Cache := (r 443428123 266 (r 398206849 78 (r 388798981 65548 (r 381942257 19 (r 381926911 12 (l 381895727 10) (l 381941551 1354)) (r 388476409 1114129 (l 388457023 268) (l 388753051 9))) (r 397425151 66837 (r 391183873 21 (l 389853209 10) (l 397353917 521)) (r 398011903 16 (l 397425661 262161) (l 398204941 16)))) (r 433970129 10 (r 401291941 18 (r 400506563 8590068255 (l 400504843 20) (l 401096887 13)) (r 402513931 14 (l 402497551 66572) (l 431323367 2236433))) (r 440893883 2574 (r 439792207 263187 (l 437383927 78) (l 439891453 12)) (r 440894977 12 (l 440894851 11) (l 441418807 10))))) (r 519958657 74 (r 494983507 12 (r 446170577 2055 (r 445020613 15 (l 444983057 32906) (l 446146681 12)) (r 449707441 1097 (l 449704601 137) (l 459173431 11))) (r 502882181 524304 (r 498858343 264 (l 498841171 16398) (l 502871867 7)) (r 516026527 72 (l 515445247 12) (l 519825433 4111)))) (r 565477727 10 (r 520092673 1048850 (r 520022017 1034 (l 519962623 65804) (l 520029463 11)) (r 532672417 13 (l 532610821 4457494) (l 536866807 4194325))) (r 572245871 11 (r 570989737 73 (l 570228481 8) (l 571050721 16398)) (r 572326897 7 (l 572323057 13) .nil)))))
def rr47 : Cache := (r 632262143 9 (r 590938111 5199 (r 588700183 14 (r 584866369 65811 (r 584171551 17 (l 576976601 32786) (l 584175103 9)) (r 588365473 13 (l 588315907 25) (l 588366811 11))) (r 588856201 4109 (r 588774301 13 (l 588749521 16713) (l 588775423 19)) (r 590005921 80 (l 589471711 1310994) (l 590813527 80)))) (r 598878017 8519698 (r 593229463 4107 (r 593007031 1031 (l 593006959 5) (l 593078401 10)) (r 593492863 15 (l 593420719 65806) (l 594197941 7))) (r 607576063 270 (r 607551103 4109 (l 607501897 12) (l 607551487 18)) (r 612366631 8 (l 612228103 4294967323) .nil)))) (r 739835071 72 (r 671489989 329 (r 647546917 11 (r 633437471 10 (l 632582527 11) (l 633507971 10)) (r 653167553 8203 (l 647564681 15) (l 653941879 75))) (r 674002423 268 (r 672294251 20 (l 671566639 4107) (l 674002361 10)) (r 679345591 263181 (l 674038711 4168) (l 683081513 16)))) (r 777018103 14 (r 763884467 131087 (r 763789997 10249 (l 745660543 13) (l 763883101 264)) (r 771522079 327 (l 763886159 9) (l 776071391 7))) (r 794851327 16402 (r 782362799 8203 (l 777596431 10) (l 788527601 142)) (r 798835969 1036 (l 796413697 262159) .nil)))))
def rr23 : Cache := (r 576906311 2056 rr46 rr47)
def rr11 : Cache := (r 372511453 8 rr22 rr23)
def rr5 : Cache := (r 162016333 4104 rr10 rr11)
def rr2 : Cache := (r 32247967 8 rr4 rr5)
def rr48 : Cache := (r 1038999817 8 (r 881790463 13 (r 867916241 11 (r 802582351 276 (r 802224127 12 (l 802193407 16) (l 802521571 277)) (r 802683397 262169 (l 802668511 1041) (l 847434487 10))) (r 879602177 533007 (r 874664407 76 (l 871305881 8) (l 874767853 4110)) (r 879850903 14 (l 879781783 7) (l 879855901 13)))) (r 915113911 1035 (r 889933241 524302 (r 882982333 8 (l 882956227 13) (l 883013249 521)) (r 890369891 138 (l 890042297 139) (l 915107863 4106))) (r 1007170999 70 (r 997673569 65549 (l 918346789 1032) (l 997741567 12)) (r 1031931007 7 (l 1015593443 8212) (l 1032056737 82))))) (r 1142050981 7 (r 1039996897 262157 (r 1039786243 12 (r 1039587403 15 (l 1039135843 10) (l 1039603783 11)) (r 1039794337 15 (l 1039790113 13) (l 1039917313 6))) (r 1130953997 135 (r 1073602561 82 (l 1040179177 262160) (l 1073733343 1048598)) (r 1140320029 76 (l 1140313219 72) (l 1141971547 1034)))) (r 1153953131 14 (r 1153657951 272 (r 1149604831 264 (l 1144645031 14) (l 1153657913 11)) (r 1153810421 11 (l 1153666433 8200) (l 1153948871 17))) (r 1176624367 262165 (r 1168341961 4364 (l 1160320607 8200) (l 1169727023 2056)) (r 1177405981 16 (l 1177398913 16) .nil)))))
def rr49 : Cache := (r 1307890361 141 (r 1191032383 10 (r 1181876221 9 (r 1178919377 131085 (r 1178590151 21 (l 1177714687 19) (l 1178727617 8206)) (r 1181627053 4107 (l 1178941957 20) (l 1181867207 2062))) (r 1186458853 267 (r 1186007299 18 (l 1185110281 332) (l 1186028449 9)) (r 1186985983 4108 (l 1186978693 13) (l 1188394351 16393)))) (r 1224596353 25 (r 1214929627 8 (r 1191178927 18 (l 1191172963 17) (l 1191179993 32785)) (r 1224512503 14 (l 1215159241 16396) (l 1224579073 268))) (r 1305326851 16653 (r 1224734431 20 (l 1224734359 20) (l 1296130631 14)) (r 1307883757 8 (l 1306344349 272) .nil)))) (r 1527770861 140 (r 1348004011 7 (r 1316169697 8 (r 1315897537 6 (l 1311082117 8) (l 1316092321 4366)) (r 1332641353 4103 (l 1328757967 8) (l 1342990849 1034))) (r 1358626783 65555 (r 1348040119 6 (l 1348004863 7) (l 1348068551 14)) (r 1527707647 12 (l 1527587279 8204) (l 1527769169 8207)))) (r 1576865791 1035 (r 1553909263 265 (r 1551959231 13 (l 1527772271 11) (l 1552148321 14)) (r 1564725551 12 (l 1564540559 12) (l 1576769489 16))) (r 1592047489 16394 (r 1577046271 5200 (l 1577045849 19) (l 1591852417 13)) (r 1604142187 8 (l 1592633467 17) .nil)))))
def rr24 : Cache := (r 1177547479 16398 rr48 rr49)
def rr50 : Cache := (r 1813161281 8 (r 1752201601 4104 (r 1694873447 518 (r 1605172357 17419 (r 1604452351 14 (l 1604445943 18) (l 1605165697 16465)) (r 1610251231 1037 (l 1605365263 16) (l 1610283007 11))) (r 1749325477 1034 (r 1745460949 72 (l 1735879687 8) (l 1749228703 4109)) (r 1749535661 7 (l 1749328813 4104) (l 1749545719 1100)))) (r 1765929853 15 (r 1759569181 13 (r 1759195759 4105 (l 1759168781 10) (l 1759558063 15)) (r 1763579911 15 (l 1763576383 7) (l 1763580737 2063))) (r 1780083301 11 (r 1767043423 11 (l 1766958397 14) (l 1777453831 9)) (r 1798828697 524302 (l 1780955653 4115) (l 1798832081 2188))))) (r 2064113473 9 (r 1953608281 72 (r 1827522953 8201 (r 1815682327 17419 (l 1815664507 7) (l 1816624891 65803)) (r 1830919681 16 (l 1830066223 7) (l 1831087543 9))) (r 2063585281 77 (r 1995483089 14 (l 1995365777 11) (l 2030124637 6)) (r 2063858077 1036 (l 2063600521 11) (l 2064113347 13)))) (r 2080366303 4117 (r 2079833983 65553 (r 2079453283 10 (l 2077761823 7) (l 2079584707 16)) (r 2080112641 267 (l 2079846529 11) (l 2080358881 4112))) (r 2147205121 4109 (r 2130702241 15 (l 2130434143 13) (l 2147074051 77)) (r 2147483647 29 (l 2147477503 1048597) .nil)))))
def rr51 : Cache := (r 2430187411 14 (r 2353650163 7 (r 2307333631 4109 (r 2284201477 8 (r 2280923683 11 (l 2279718127 14) (l 2280928669 1034)) (r 2298883687 19 (l 2289885113 8330) (l 2298917389 4104))) (r 2307911303 9 (r 2307906617 15 (l 2307631847 9) (l 2307909173 9)) (r 2339465857 73 (l 2334872767 4194324) (l 2352970447 75)))) (r 2372664193 14 (r 2363454887 523 (r 2354810839 4108 (l 2354654083 4111) (l 2363303251 4107)) (r 2370220561 20 (l 2363734343 6) (l 2372383903 13))) (r 2382346423 17 (r 2382060223 274 (l 2381928377 32778) (l 2382345857 525)) (r 2395500607 17424 (l 2395220411 16) .nil)))) (r 2686661251 9 (r 2590249477 16 (r 2449008643 11 (r 2430205951 82 (l 2430205927 15) (l 2448903073 15)) (r 2449454191 262222 (l 2449024951 83) (l 2583147361 9))) (r 2657508487 17418 (r 2615779333 4107 (l 2603470669 16652) (l 2631655333 12)) (r 2665138963 9 (l 2657520517 1039) (l 2684194769 9)))) (r 3103912541 10 (r 2732089403 18 (r 2717232901 266 (l 2689175473 13) (l 2717384633 10)) (r 3055538009 18 (l 2732325979 262158) (l 3080044897 13))) (r 3107267617 6 (r 3104297023 1048591 (l 3104296451 14) (l 3104303327 9)) (r 3107691583 9 (l 3107656183 9) .nil)))))
def rr25 : Cache := (r 2226791443 7 rr50 rr51)
def rr12 : Cache := (r 1604440111 74 rr24 rr25)
def rr52 : Cache := (r 3522130151 14 (r 3204439087 16 (r 3153731551 278799 (r 3119137057 1032 (r 3110403073 17 (l 3110291617 7) (l 3118635283 8)) (r 3153539071 270 (l 3129469103 11) (l 3153719551 14))) (r 3179017201 66576 (r 3154092541 16666 (l 3154092497 8207) (l 3154110403 4110)) (r 3179401207 262160 (l 3179389247 136) (l 3195539329 8)))) (r 3210739711 1302 (r 3209160727 9 (r 3208749151 65616 (l 3204441953 2129939) (l 3208880221 78)) (r 3210331393 265 (l 3209166847 1105) (l 3210343183 4114))) (r 3499088101 11 (r 3490921771 10 (l 3443843071 265) (l 3498667639 11)) (r 3518409281 14 (l 3499091437 262158) (l 3518972383 7))))) (r 4062364429 9 (r 3626121073 4110 (r 3544883431 20490 (r 3527148223 269 (l 3527063873 8388626) (l 3540838793 7)) (r 3561913231 262477 (l 3554487271 10) (l 3596840111 13))) (r 3866019083 9 (r 3655073791 11 (l 3644640547 7) (l 3659982943 7)) (r 3903232171 10 (l 3903226531 9) (l 3959554057 1034)))) (r 4159689091 1039 (r 4156023049 73 (r 4128227329 16400 (l 4127170561 11) (l 4155499867 1032)) (r 4159168771 4364 (l 4158645193 16) (l 4159668223 17))) (r 4160716831 13 (r 4159971331 20497 (l 4159700983 14) (l 4160217091 278542)) (r 4260632449 12 (l 4160741383 65548) .nil)))))
def rr53 : Cache := (r 4790927681 11 (r 4710166333 10 (r 4615812737 8519698 (r 4294434817 16 (r 4261412863 24 (l 4261379209 65615) (l 4294148101 1035)) (r 4568404559 9 (l 4561823881 10) (l 4614664321 6))) (r 4678930951 73 (r 4669745489 14 (l 4615827553 4107) (l 4669763537 12)) (r 4705931917 9 (l 4678931921 2059) (l 4706524399 65620)))) (r 4745319043 4110 (r 4727337757 16394 (r 4726639193 7 (l 4715772401 2061) (l 4726900757 41612)) (r 4727495879 11 (l 4727468701 65548) (l 4727500831 82194))) (r 4753571519 8 (r 4747364353 10 (l 4745835631 4104) (l 4747942789 8)) (r 4764692921 24 (l 4753581997 4456468) .nil)))) (r 5206972549 8 (r 4897796803 273 (r 4860411901 13 (r 4859800051 1030 (l 4859783959 9) (l 4860052891 10)) (r 4860664777 9 (l 4860608503 15) (l 4860673921 81932))) (r 4898908381 1035 (r 4898342047 10 (l 4898049901 79) (l 4898413441 71303196)) (r 4898937727 14 (l 4898909623 14) (l 5184378781 11)))) (r 6111083443 8 (r 5392124701 7 (r 5391733057 21 (l 5231561443 4106) (l 5392050049 1093)) (r 5954919881 9 (l 5433524423 43660) (l 6111052847 2055))) (r 6208600733 11 (r 6160113473 9 (l 6160089407 8330) (l 6208593857 11)) (r 6258932237 138 (l 6258180143 7) .nil)))))
def rr26 : Cache := (r 4260888607 8 rr52 rr53)
def rr54 : Cache := (r 7109815133 11 (r 6421299361 73 (r 6408845897 33587224 (r 6367605121 1033 (r 6358026527 9 (l 6358026211 4367) (l 6358778303 2061)) (r 6407722817 8396818 (l 6390684577 5) (l 6408105007 16))) (r 6417809407 14 (r 6417544087 1032 (l 6416989261 14) (l 6417797167 13)) (r 6418333693 4111 (l 6418315333 11) (l 6420658807 8)))) (r 6943516847 7 (r 6833856287 13 (r 6440960011 12 (l 6421428901 74) (l 6441005023 12)) (r 6915273571 11 (l 6901206887 8) (l 6943329881 14))) (r 7054296377 35339 (r 6997341881 10 (l 6997331941 1037) (l 6998190161 2059)) (r 7063674763 10 (l 7054323641 136) (l 7108960981 9))))) (r 8256453769 20 (r 7194549121 4194331 (r 7120332823 7 (r 7119752767 262157 (l 7109869567 80) (l 7119757241 9)) (r 7123826393 18 (l 7122959057 16) (l 7123826461 82))) (r 7346129953 5 (r 7310133641 12 (l 7252232803 65550) (l 7310147393 14)) (r 8108826881 148 (l 7346726923 65548) (l 8109303617 12)))) (r 8522760577 20 (r 8318329609 15 (r 8317329793 10 (l 8312038171 263) (l 8318158873 15)) (r 8320475263 19 (l 8318374531 1094) (l 8321465311 333))) (r 8588877823 17 (r 8588345347 16 (l 8522760703 18) (l 8588861443 18)) (r 9122362009 15 (l 9116747113 6) .nil)))))
def rr55 : Cache := (r 10463070017 8 (r 9528286303 14 (r 9419183113 15 (r 9413039821 16458 (r 9230527357 70 (l 9122559109 71) (l 9411908719 17418)) (r 9414670849 9 (l 9413048797 18) (l 9414981481 265))) (r 9487908889 271 (r 9431475947 15 (l 9431355391 1048592) (l 9454982741 11)) (r 9495829261 16399 (l 9490694113 271) (l 9507162463 7)))) (r 9796099801 267 (r 9719581561 5 (r 9580873453 263 (l 9528287233 1048591) (l 9719121151 4111)) (r 9720805267 1029 (l 9720307711 14) (l 9795640321 1048591))) (r 10442614807 75 (r 10400135843 10 (l 9796817539 1036) (l 10442611951 18)) (r 10450754791 1103 (l 10450684043 521) .nil)))) (r 12222201809 16 (r 10784320879 13 (r 10651758097 73 (r 10547016371 9 (l 10463120119 17417) (l 10547040437 34954)) (r 10743917449 5198 (l 10660987081 264) (l 10784034367 13))) (r 10928348269 9 (r 10868366209 65554 (l 10831265509 79) (l 10868993797 15)) (r 12220701697 8 (l 12126700063 13) (l 12222152177 11)))) (r 12516372097 71 (r 12417186377 20 (r 12344353171 9 (l 12320179681 9) (l 12415650133 1114127)) (r 12441565861 13 (l 12441313441 16399) (l 12516354317 9))) (r 12716028797 8 (r 12614156287 1036 (l 12517884031 4103) (l 12614909953 16)) (r 12717621247 78 (l 12717604831 15) .nil)))))
def rr27 : Cache := (r 9122497819 10 rr54 rr55)
def rr13 : Cache := (r 6307454977 79 rr26 rr27)
def rr6 : Cache := (r 3110024377 1034 rr12 rr13)
def rr56 : Cache := (r 16624123903 12 (r 14108611001 15 (r 12835582093 13 (r 12742619041 73 (r 12735340417 12 (l 12717653887 79) (l 12741067609 17674)) (r 12833454301 9 (l 12817695041 20) (l 12835070047 16))) (r 13939447681 12 (r 12879905251 5 (l 12842857801 14) (l 13886660561 143)) (r 14073634831 81935 (l 13994670509 518) (l 14076452263 8)))) (r 14388021943 11 (r 14247548771 137 (r 14219698453 264 (l 14217989767 8) (l 14219739133 14)) (r 14276701951 12 (l 14247652921 66572) (l 14387352253 4105))) (r 14616945983 12 (r 14532999127 17485 (l 14389116881 32784) (l 14533769221 264)) (r 14640380281 16394 (l 14637946933 4108) (l 16494239743 15))))) (r 18823835201 8 (r 18247293469 1033 (r 16642930621 14 (r 16638545953 4109 (l 16634652169 10) (l 16642867327 13)) (r 17176674313 65547 (l 17043546271 12) (l 18247167649 11))) (r 18678982097 15 (r 18463251161 8 (l 18458527673 523) (l 18463326137 12)) (r 18715721903 2056 (l 18679030079 8202) (l 18823808461 1105)))) (r 18910003201 14 (r 18840776509 332 (r 18840538753 11 (l 18837216283 9) (l 18840669823 10)) (r 18907684181 9 (l 18843434941 78) (l 18909459229 267))) (r 19055411203 268 (r 18978359329 16397 (l 18910019551 265) (l 19014382913 10)) (r 19058862847 262158 (l 19056481783 65550) .nil)))))
def rr57 : Cache := (r 25685344417 20 (r 24883130191 9 (r 21568642999 1040 (r 19592200063 4111 (r 19441591993 6 (l 19164096353 140) (l 19591271299 4117)) (r 21490009729 10 (l 19595507713 17) (l 21568059283 5))) (r 21736751033 131088 (r 21734097691 4107 (l 21568643071 11) (l 21736750591 17825816)) (r 23839468333 14 (l 23819665963 7) (l 24883038331 13)))) (r 25435235261 13 (r 25232739929 8205 (r 25229852407 10 (l 25228312567 10) (l 25229852671 72)) (r 25432129417 11 (l 25232740327 11) (l 25432178879 10))) (r 25667743897 11 (r 25435307773 4113 (l 25435242493 16) (l 25632420031 262157)) (r 25682774017 12 (l 25670115613 6) .nil)))) (r 28774720841 7 (r 28216510793 131088 (r 25764036607 75 (r 25685867173 13 (l 25685392351 65551) (l 25685917687 16)) (r 27774091217 9 (l 27117900247 1036) (l 28147266799 1032))) (r 28439478271 12 (r 28217270591 136 (l 28217185721 12) (l 28439453633 8202)) (r 28495305847 79 (l 28491727811 137) (l 28553387647 13)))) (r 33268637323 9 (r 29294864383 19 (r 29050916527 1030 (l 29008959241 1078198297) (l 29294855041 81933)) (r 33025815457 11 (l 32435307523 1048591) (l 33247986217 6))) (r 33285860863 277 (r 33277345663 11 (l 33272825881 4109) (l 33285733633 4107)) (r 34355150881 9 (l 33285865471 65557) .nil)))))
def rr28 : Cache := (r 19161763097 6 rr56 rr57)
def rr58 : Cache := (r 49668947777 8332 (r 38113127167 9 (r 37681332223 1048592 (r 37431443759 9 (r 37358059967 10 (l 36782647579 5133) (l 37386979327 16397)) (r 37647616921 15 (l 37645372481 10) (l 37681329541 263))) (r 37726119659 139281 (r 37718513837 139 (l 37681553017 1035) (l 37721578177 1033)) (r 37820006647 24 (l 37818882391 4112) (l 37966690303 14)))) (r 41474994181 262157 (r 38879898907 7 (r 38327912891 13 (l 38117543297 140) (l 38328172543 11)) (r 38883294847 1035 (l 38881230721 1036) (l 39187073953 4365))) (r 43026822721 65548 (r 42188161747 1038 (l 41803055033 40970) (l 42520339207 7)) (r 43477864447 16395 (l 43468195313 33554453) (l 49668746081 8))))) (r 56434444217 139276 (r 51342474751 1038 (r 50465480671 266 (r 50459705341 8 (l 49766268037 10) (l 50465467121 14)) (r 50870096881 16395 (l 50864333501 7) (l 51342344191 1035))) (r 51371835391 1048656 (r 51365515423 9 (l 51362427397 6) (l 51371429677 11)) (r 56294549503 65547 (l 54235797157 6) (l 56433024833 143)))) (r 58594801303 7 (r 57562518257 2061 (r 56990611693 12 (l 56878520873 9) (l 57556028591 144)) (r 58135064467 1035 (l 58017909139 10) (l 58474921793 10))) (r 66537591961 1031 (r 65001800197 16395 (l 64997978821 4107) (l 66017829991 8)) (r 66545588299 9 (l 66537655423 13) .nil)))))
def rr59 : Cache := (r 99532525357 278541 (r 75362586241 1035 (r 68718821377 16404 (r 66571993057 14 (r 66571722487 16402 (l 66563596321 1035) (l 66571802593 269)) (r 68706353251 10 (l 68182084489 9) (l 68710170691 262159))) (r 74716119743 142 (r 72978832609 7 (l 68718952447 17) (l 72979974619 12)) (r 75353099203 9 (l 74716120189 12) (l 75359922307 8)))) (r 77752969081 9 (r 75925244833 12 (r 75637981183 4107 (l 75362678173 10) (l 75640078207 13)) (r 76226290687 71 (l 76056948337 11) (l 76235067353 10))) (r 83704915691 11 (r 78372612163 15 (l 77766541183 9) (l 83704878947 141)) (r 97777216241 15 (l 86267721601 4106) .nil)))) (r 102742885381 16 (r 101928540871 17 (r 100931442641 9 (r 100913249791 269 (l 99532931041 10) (l 100930830337 1099)) (r 100931731409 8209 (l 100931600383 272) (l 101728666811 8))) (r 102680748031 13 (r 102541560137 10 (l 101940791419 12) (l 102671761921 10)) (r 102731128831 10 (l 102693339103 65547) (l 102741573631 14)))) (r 115112935423 14 (r 108471610999 9 (r 102743670751 65552 (l 102742950529 266) (l 102743670781 4112)) (r 113966764487 9 (l 111709476479 8) (l 115104172697 10))) (r 129995297351 8 (r 116935567673 518 (l 115125253183 14) (l 128408201941 65548)) (r 133109002339 73 (l 133093126273 266) .nil)))))
def rr29 : Cache := (r 66546186403 11 rr58 rr59)
def rr14 : Cache := (r 34355273761 16 rr28 rr29)
def rr60 : Cache := (r 153312528827 131215 (r 150725028739 72 (r 137422045183 269 (r 136348565503 14 (r 133143207937 16396 (l 133127184451 8) (l 133143444991 65549)) (r 137412739231 1098 (l 136364134561 16395) (l 137421905953 11))) (r 145959948289 1033 (r 137437872127 262165 (l 137437511683 270) (l 145901933197 5)) (r 149431856729 8 (l 147706007513 8) (l 150608771791 6)))) (r 152452508671 1094 (r 150904766417 9 (r 150886129601 12 (l 150726212071 1033) (l 150903800449 8)) (r 151280156407 13 (l 151274772157 14) (l 151850480323 8))) (r 152470902713 8331 (r 152470044673 4115 (l 152452581373 12) (l 152470173187 1033)) (r 153309685601 8 (l 152471338937 14) (l 153311520493 4106))))) (r 205487273983 17 (r 167409921857 8 (r 156749220769 11 (r 155533180927 11 (l 155524923391 11) (l 156745971841 1033)) (r 156766306231 72 (l 156764809219 14) (l 167212075549 8))) (r 201861922687 73 (r 200286404561 14 (l 172107318913 9) (l 201837789217 9)) (r 205083068513 523 (l 203481841663 12) (l 205485705091 7)))) (r 233924262569 139277 (r 227962323583 4109 (r 225177913787 8712 (l 222192539057 12) (l 225178157311 329)) (r 230225431727 663566 (l 230224114363 11) (l 233897903423 2577))) (r 266286886783 65556 (r 266218004677 11 (l 266181020473 7) (l 266254409857 10)) (r 266286891007 1034 (l 266286886903 274) .nil)))))
def rr61 : Cache := (r 403677257681 6 (r 302560313273 11 (r 274842779647 12 (r 274841862403 21 (r 272730423169 9 (l 272729642881 4105) (l 274827034723 7)) (r 274842255427 278541 (l 274842181897 1033) (l 274842517603 12))) (r 298864478971 12 (r 298862580241 1029 (l 295336443833 11) (l 298863711217 5)) (r 301215837761 6 (l 301180935329 10) (l 301450057477 72)))) (r 340162529723 32778 (r 313496582281 8 (r 304904028193 4108 (l 304903119133 12) (l 306624765233 9)) (r 313532612461 72 (l 313498161247 11) (l 337504321787 8206))) (r 391108907263 11 (r 347745554881 16399 (l 347743573013 11) (l 347787354311 2059)) (r 403674808387 17419 (l 397349963873 32780) .nil)))) (r 468717828613 8 (r 410923927423 4368 (r 407763943297 1039 (r 406961811391 72 (l 403725631489 327702) (l 406963879423 16)) (r 410168594431 262161 (l 410168203073 8840) (l 410169376577 21))) (r 460450424333 2054 (r 450356314621 72 (l 410971416577 8) (l 451474968127 77)) (r 467763765641 12 (l 464143497343 10) (l 467799375871 4113)))) (r 549686607871 11 (r 532508762377 1038 (r 510812987591 11 (l 468717830143 69647) (l 510813211823 131596)) (r 549683986633 12 (l 532573779967 1037) (l 549684503041 4110))) (r 602900165641 9 (r 583607759719 11 (l 549687132289 74) (l 602897096353 7)) (r 607401949321 277 (l 605102659261 73) .nil)))))
def rr30 : Cache := (r 266287972351 11 rr60 rr61)
def rr62 : Cache := (r 1065151889407 1036 (r 807450492931 332 (r 626993323393 9 (r 613175547953 10 (r 609883610851 10 (l 608457906181 4104) (l 609883668481 16)) (r 613251284801 14 (l 613249591021 264) (l 622098507007 9))) (r 693195028489 16460 (r 666031977641 11 (l 627065224921 16405) (l 673839268321 11)) (r 807305998327 20 (l 695489542147 12) (l 807353467009 330)))) (r 920789751053 12 (r 902949943001 8 (r 813929856833 14 (l 807452803063 270) (l 895768346623 14)) (r 902953425977 9 (l 902952658721 8) (l 920785274743 11))) (r 937321225693 13 (r 928285789441 5 (l 920901202621 15) (l 935596967231 2063)) (r 1029821013887 141 (l 937435351969 9) (l 1064730364729 8))))) (r 1576982669879 8205 (r 1207238131711 1037 (r 1099373740291 262159 (r 1090787483521 10 (l 1090785403261 8) (l 1099373216131 72)) (r 1099503239167 14 (l 1099376361463 274) (l 1181648074091 2056))) (r 1254122061823 10 (r 1219766173699 7 (l 1210092478591 8) (l 1244265435103 4108)) (r 1391150865409 7 (l 1390979075593 10) (l 1564435460561 32781)))) (r 1643852195497 1040 (r 1627851890569 1048596 (r 1614905606143 65553 (l 1614708260863 268) (l 1627847270207 2061)) (r 1640474882047 10 (l 1640472535613 2057) (l 1640475664193 8))) (r 2130295095223 18 (r 1874857016443 10 (l 1777540312409 11) (l 2075857945919 10)) (r 2199002152993 7 (l 2199001759777 7) .nil)))))
def rr63 : Cache := (r 8796067856383 11 (r 4260574035937 8 (r 3229784604719 12 (r 2439238041859 4111 (r 2414476263377 10 (l 2390908919689 19) (l 2430636114523 10)) (r 2507686305793 10 (l 2507682726271 13) (l 2760567325057 71))) (r 3281329096207 9 (r 3255309460489 7 (l 3229790765009 8) (l 3255700676251 10)) (r 3741932818109 8205 (l 3287797463557 10) (l 4151719362881 8)))) (r 6562659958783 12 (r 4905900783647 13 (r 4260607557631 16 (l 4260590256127 16463) (l 4839944396803 264)) (r 6357600304961 557198 (l 6357599424833 5) (l 6524223093253 7))) (r 7205688854869 9 (r 6575582388223 267 (l 6562697510911 4112) (l 7166092099631 9)) (r 7499470978171 9 (l 7223621269577 2132112) .nil)))) (r 25838523240703 11 (r 13125294883007 2059 (r 12515483678801 8 (r 9812020559681 8 (l 9681661591423 273) (l 10993201460881 4104)) (r 12917567532941 10 (l 12515483684441 8) (l 12917666086903 15))) (r 17592013553929 16395 (r 13151189859967 14 (l 13125319917377 135) (l 17590038552577 7)) (r 20063939713921 272 (l 19277960699119 8) (l 21986570665937 2057)))) (r 68169452484607 1096 (r 51670565793677 8 (r 39814380379009 6 (l 34084656513289 15) (l 50860795398473 8329)) (r 52603270255903 267 (l 52494795718973 14) (l 57902430176557 8))) (r 281472829095937 11 (r 119769457959911 10 (l 77453292731383 11) (l 154195445680457 10)) (r 1125897758834689 10 (l 281474439839743 9) .nil)))))
def rr31 : Cache := (r 2199006445567 13 rr62 rr63)
def rr15 : Cache := (r 607732056073 12 rr30 rr31)
def rr7 : Cache := (r 133126447171 12 rr14 rr15)
def rr3 : Cache := (r 12717629759 15 rr6 rr7)
def rr1 : Cache := (r 801105761 32782 rr2 rr3)

def table := rr1

def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_node {d hi : Nat} {ps : List Nat} {l r : Cache}
    (ok : (0 < d && ps == scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) :
    validate (.node d hi ps l r) = true := by
  simp only [validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified32 : validate rr32=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified33 : validate rr33=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified16 : validate rr16=true := checked_node (by decide +kernel) verified32 verified33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified34 : validate rr34=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified35 : validate rr35=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified17 : validate rr17=true := checked_node (by decide +kernel) verified34 verified35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified8 : validate rr8=true := checked_node (by decide +kernel) verified16 verified17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified36 : validate rr36=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified37 : validate rr37=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified18 : validate rr18=true := checked_node (by decide +kernel) verified36 verified37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified38 : validate rr38=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified39 : validate rr39=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified19 : validate rr19=true := checked_node (by decide +kernel) verified38 verified39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified9 : validate rr9=true := checked_node (by decide +kernel) verified18 verified19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified4 : validate rr4=true := checked_node (by decide +kernel) verified8 verified9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified40 : validate rr40=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified41 : validate rr41=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified20 : validate rr20=true := checked_node (by decide +kernel) verified40 verified41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified42 : validate rr42=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified43 : validate rr43=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified21 : validate rr21=true := checked_node (by decide +kernel) verified42 verified43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified10 : validate rr10=true := checked_node (by decide +kernel) verified20 verified21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified44 : validate rr44=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified45 : validate rr45=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified22 : validate rr22=true := checked_node (by decide +kernel) verified44 verified45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified46 : validate rr46=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified47 : validate rr47=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified23 : validate rr23=true := checked_node (by decide +kernel) verified46 verified47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified11 : validate rr11=true := checked_node (by decide +kernel) verified22 verified23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified5 : validate rr5=true := checked_node (by decide +kernel) verified10 verified11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified2 : validate rr2=true := checked_node (by decide +kernel) verified4 verified5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified48 : validate rr48=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified49 : validate rr49=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified24 : validate rr24=true := checked_node (by decide +kernel) verified48 verified49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified50 : validate rr50=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified51 : validate rr51=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified25 : validate rr25=true := checked_node (by decide +kernel) verified50 verified51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified12 : validate rr12=true := checked_node (by decide +kernel) verified24 verified25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified52 : validate rr52=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified53 : validate rr53=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified26 : validate rr26=true := checked_node (by decide +kernel) verified52 verified53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified54 : validate rr54=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified55 : validate rr55=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified27 : validate rr27=true := checked_node (by decide +kernel) verified54 verified55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified13 : validate rr13=true := checked_node (by decide +kernel) verified26 verified27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified6 : validate rr6=true := checked_node (by decide +kernel) verified12 verified13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified56 : validate rr56=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified57 : validate rr57=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified28 : validate rr28=true := checked_node (by decide +kernel) verified56 verified57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified58 : validate rr58=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified59 : validate rr59=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified29 : validate rr29=true := checked_node (by decide +kernel) verified58 verified59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified14 : validate rr14=true := checked_node (by decide +kernel) verified28 verified29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified60 : validate rr60=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified61 : validate rr61=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified30 : validate rr30=true := checked_node (by decide +kernel) verified60 verified61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified62 : validate rr62=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified63 : validate rr63=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified31 : validate rr31=true := checked_node (by decide +kernel) verified62 verified63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified15 : validate rr15=true := checked_node (by decide +kernel) verified30 verified31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified7 : validate rr7=true := checked_node (by decide +kernel) verified14 verified15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified3 : validate rr3=true := checked_node (by decide +kernel) verified6 verified7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified1 : validate rr1=true := checked_node (by decide +kernel) verified2 verified3
theorem all_checked : validate table=true := verified1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]


end OMA.ResidualRows

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/


namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-- A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
            (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks

/- The 71, 73 and 127 balance is the third residual balance classified by
RGerhardt-Pressmind. If the least prime consumes one of the two remaining
factors of three, exactly two successors have valuation one. This supplies
the starting state for the exponent-eleven prime forest certificate. -/
namespace OMA.ElevenResidual127
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks

def start127 : Node := ⟨[31,47,71,73,127],[1,1],2218299157881,42,128⟩

private theorem two_singles {S : Finset ℕ} (total : ∑r∈S,cost r = 2)
    {m : ℕ} (hm : m∈S) (one : cost m=1) :
    ∀j, 0<j → ([1,1] : List ℕ).count j = count S j := by
  have small (r : ℕ) (hr : r∈S) : cost r ≤ 2 := by
    rw [←total]
    exact Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hr
  have eq := (partition_value S (fun q h => (small q h).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5 = 2 at eq
  have pos := count_pos hm
  rw [one] at pos
  intro j hj
  by_cases h : j=1
  · subst j
    have h1 : count S 1=2 := by omega
    rw [h1]; decide
  have no : count S j=0 := by
    by_cases h2 : j=2
    · subst j; omega
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨mem,qj⟩ := Finset.mem_filter.mp hq
      have := small q mem
      omega
  simp [no,Ne.symm h]

theorem close_at_minimum {p m fuel : ℕ} {S : Finset ℕ}
    (done : Closed true (fuel, after start127 m)) (pp : p.Prime) (large : 53≤p)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r))
    (no257 : ∀r∈S,¬257∣r+1) (total : ∑r∈S,cost r=2)
    (hm : m∈S) (least : ∀r∈S,m≤r) (one : cost m=1) (lim : m+1<2^128) : False := by
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:ℕ)^8=256 by decide]
    change (256+1:ℕ)∣256^p+1
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^42*(∏r∈S,(r+1)) =
      2^(8*p+1)*2218299157881*(∏r∈S,r) := by
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^42*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  have old_small : ∀r∈start127.openPrimes.toFinset,r≤127 := by decide
  have ds : Disjoint start127.openPrimes.toFinset S := by
    apply disjoint_left.mpr
    intro q hq hs
    exact (Nat.not_le_of_gt (pr q hs).1) (old_small q hq)
  have real : Realizes true (8*p) start127 S := by
    refine ⟨⟨(by decide),fun q hq => ⟨(pr q hq).2.1, by have := (pr q hq).1; omega⟩,
      ds,no257,total,?_⟩,(by decide),(by decide),(by decide),two_singles total hm one,
      (by decide),fun q hq => (pr q hq).1,?_,(by decide)⟩
    · exact natbal
    · apply disjoint_left.mpr
      intro q he hs
      have cover : ∀x∈(excluded true).toFinset,x≤127 ∨ x∈({257,331,661}:Finset ℕ) := by decide
      rcases cover q he with lo|hi
      · exact (Nat.not_le_of_gt (pr q hs).1) lo
      · exact (pr q hs).2.2 hi
  exact close done (8*p) (S.erase m) (by omega) (after_realizes real hm least lim)

end OMA.ElevenResidual127


namespace OMA.Minimum191
open ElevenCensusReplay ElevenGuidedFullChunks
abbrev G (x : Box) (rs : List Box) :=
  checkWith OMA.ResidualRows.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2 = true
def ticket (x : Box) (rs : List (Ticket true)) (h : G x (rs.map Subtype.val)) : Ticket true :=
  give x rs (useExact OMA.ResidualRows.choices_eq_reference h)
def x0 : Box := ⟨(72,⟨[47,191,7873,9343,131071,524287,1163263,3135487],[],42535306845078505458148055114440222127,126,3135488⟩), unpack 46 0x24612209104842401200908480242122091849024612109104802401200900488242120090048824212009004802441220910484240120090848024212009084802421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a0 : G x0 [] := by decide +kernel
def c0 := ticket x0 [] a0
def x1 : Box := ⟨(73,⟨[47,71,191,1531,7873,9343,131071,1048573],[],2535302425111570365521599673593,102,1048574⟩), unpack 28 0x920484244120090048c24412009004882421220908484240121090848024212009104842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a1 : G x1 [] := by decide +kernel
def c1 := ticket x1 [] a1
def x2 : Box := ⟨(73,⟨[47,1531,7873,9343,131071,524287,1735807],[],162259416472364677381882238435029,108,1735808⟩), unpack 25 0x124091048424012109084802441220908484242120090048024412109104842401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a2 : G x2 [] := by decide +kernel
def c2 := ticket x2 [] a2
def x3 : Box := ⟨(73,⟨[47,191,1531,7873,9343,131071,524287,1163263],[],20769199419361391661462692200671851,115,1163264⟩), unpack 24 0x928484244121090048003e1230910484240121090048824212109004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a3 : G x3 [x0] := by decide +kernel
def c3 := ticket x3 [c0] a3
def x4 : Box := ⟨(74,⟨[47,71,191,1531,7873,9343,131071,524287],[],1267652421485647534533335235667,101,524288⟩), unpack 47 0x4a0246123090848c24412009084802401200900484240123090048424012109004800be03f091048424212109004802441220908484242120090048003e12209084842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a4 : G x4 [x2,x3,x1] := by decide +kernel
def c4 := ticket x4 [c2,c3,c1] a4
def x5 : Box := ⟨(76,⟨[47,71,191,1531,7873,9343],[],18446946500015602771,65,9344⟩), unpack 46 0x24a12209084842401200938484242121090007c246122090848424212109004842401200908484240121090848024012009004842441230910480240120090048c2401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a5 : G x5 [x4] := by decide +kernel
def c5 := ticket x5 [c4] a5
def x6 : Box := ⟨(70,⟨[47,73,1531,8803,2096893,33554167,99356671],[],83076749797905666831211264752597331,117,99356672⟩), unpack 35 0x49424812109004842421210900488242120090048424012409084842421200908484242120091048424412109004802421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a6 : G x6 [] := by decide +kernel
def c6 := ticket x6 [] a6
def x7 : Box := ⟨(71,⟨[47,73,127,191,1531,8803,2096893,33554167],[],20282409822766684285594589306477,105,33554168⟩), unpack 43 0x49c03e1260930484242121090048024412009004882421200900484242120090048824012009004802401200910488242121090048024212009104802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a7 : G x7 [x6] := by decide +kernel
def c7 := ticket x7 [c6] a7
def x8 : Box := ⟨(73,⟨[47,73,127,191,1531,8803,131071,2096893],[],79228184620999593761250828101,97,2096894⟩), unpack 42 0x2481240910484242120090848003e12409084842401220908480242120090848024012109004902441210900480242121090048424012009104882421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a8 : G x8 [x7] := by decide +kernel
def c8 := ticket x8 [c7] a8
def x9 : Box := ⟨(74,⟨[47,73,127,191,1531,8803,131071,1048447],[],39614111202304152419890832279,96,1048448⟩), unpack 40 0x93848424612209004802421200908480242121090007c246122091048424212009084802421220908488242120090048024212009004882421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a9 : G x9 [x8] := by decide +kernel
def c9 := ticket x9 [c8] a9
def x10 : Box := ⟨(74,⟨[73,127,191,1531,8191,8803,131071,770047],[],5070604485398145411962950589287,103,770048⟩), unpack 34 0x24612409184802401210900484244120090048024412009084802421240908484242121090048824212209004802401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a10 : G x10 [] := by decide +kernel
def c10 := ticket x10 [] a10
def x11 : Box := ⟨(74,⟨[47,127,1531,8191,8803,131071,892351],[],19807052296475118370149937759,95,892352⟩), unpack 31 0x48c2421230920488242121090048824012009104842401210900484240120091048824212009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a11 : G x11 [] := by decide +kernel
def c11 := ticket x11 [] a11
def x12 : Box := ⟨(73,⟨[73,127,191,8191,8803,195967,524287,770047],[],2596151104024354712770802190889723,112,770048⟩), unpack 51 0x48c244125090048c24612109084802441220900480242120090048c2421220900480246121090048c246121090048824212009004842401200908480240120090048424212009084842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a12 : G x12 [] := by decide +kernel
def c12 := ticket x12 [] a12
def x13 : Box := ⟨(74,⟨[47,73,127,191,8191,8803,195967,524287],[],158456694057823316629020959723,98,524288⟩), unpack 27 0x49803e123090048024012509104842401200908484240121090848024212109004802461200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a13 : G x13 [x12] := by decide +kernel
def c13 := ticket x13 [c12] a13
def x14 : Box := ⟨(73,⟨[47,73,1531,8803,262111,388111,524287],[],633825959316283988862078455737,100,524288⟩), unpack 39 0x490242121091848824012009084882421200900480242120091048824212009084802441220910488240120090048024212209084842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a14 : G x14 [] := by decide +kernel
def c14 := ticket x14 [] a14
def x15 : Box := ⟨(72,⟨[73,127,191,1531,8803,524221,524287,770047],[],1298074747369281818532108929387509,111,770048⟩), unpack 54 0x2441220930494242120091048424012009184842401210900480246121090048424012009004882401210900488242121090048424212009104842461210908484240121090848824212009004802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a15 : G x15 [] := by decide +kernel
def c15 := ticket x15 [] a15
def x16 : Box := ⟨(74,⟨[47,73,1531,8803,262111,388111],[],1208929382792790950113351,81,388112⟩), unpack 47 0x494246121090048824212109004842421220908480240122090848024001f0918484248122090048424212009104842421210900484240121090848024012109084842401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a16 : G x16 [x14] := by decide +kernel
def c16 := ticket x16 [c14] a16
def x17 : Box := ⟨(74,⟨[47,73,127,191,1531,8803,524221],[],151116273944124165632507,78,524222⟩), unpack 38 0x24812700f848824012009284842421200908480244121090048024012009184842421200908484240120090848024012009184802421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a17 : G x17 [x15] := by decide +kernel
def c17 := ticket x17 [c15] a17
def x18 : Box := ⟨(73,⟨[73,1531,8191,8803,388111,524287,770047],[],324519707838679598118413639617097,109,770048⟩), unpack 55 0x48c2461230908490244120090848824212009004882421210908480242120090848424012009104802401210900484242120090048c24612309104802401210908480240121090848024012209084802401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a18 : G x18 [] := by decide +kernel
def c18 := ticket x18 [] a18
def x19 : Box := ⟨(75,⟨[47,73,127,191,8191,8803,195967],[],302232735234372236254229,79,195968⟩), unpack 35 0x498244121090048024c121091048024012009184842401200908480242120090848024001f091048424212009084842401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a19 : G x19 [x13] := by decide +kernel
def c19 := ticket x19 [c13] a19
def x20 : Box := ⟨(75,⟨[47,73,1531,8191,8803,388111],[],37779187346031836406631,76,388112⟩), unpack 31 0x48824601f091048c246122091048024012009084842401200900480242120091048824212109004842421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a20 : G x20 [x18] := by decide +kernel
def c20 := ticket x20 [c18] a20
def x21 : Box := ⟨(75,⟨[47,127,191,1531,8191,8803,149503],[],4835716094686658075196767,83,149504⟩), unpack 28 0x928484242120091848824212109004802421200900488244120090048024612209004802421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a21 : G x21 [] := by decide +kernel
def c21 := ticket x21 [] a21
def x22 : Box := ⟨(75,⟨[47,127,1531,8191,8803,223087],[],37779115340218618597873,76,223088⟩), unpack 28 0x920484242121090048c24412209004802421200910488242121090848024412009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a22 : G x22 [] := by decide +kernel
def c22 := ticket x22 [] a22
def x23 : Box := ⟨(75,⟨[47,73,127,191,1531,8803,262111],[],75558281106190574544137,77,262112⟩), unpack 28 0x9200fc03e125092048424012209004842401210900480242121090048c24412009004802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a23 : G x23 [x17,x16] := by decide +kernel
def c23 := ticket x23 [c17,c16] a23
def x24 : Box := ⟨(73,⟨[127,191,1531,8191,9343,253951,854263],[],158456551771120847341228939411,98,854264⟩), unpack 41 0x1220918494244121090048024a12109084802441200908480242120090848024012109084842401200900484244122090848024212109004842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a24 : G x24 [] := by decide +kernel
def c24 := ticket x24 [] a24
def x25 : Box := ⟨(74,⟨[31,127,191,8191,9343,106783,195967],[],309485454371416669576400767,89,195968⟩), unpack 56 0x9104842401210938488242120090048824212009084802461210900484242120090848424212009284902441200900480242120090048c24412209084802401200900480244121090048024212009004842421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a25 : G x25 [] := by decide +kernel
def c25 := ticket x25 [] a25
def x26 : Box := ⟨(74,⟨[31,1531,8191,9343,106783,388111],[],38685779528490404167489013,86,388112⟩), unpack 41 0x124092848424012209084842441210908484240120090048c240122090848424012009084842401210908484240120091048424412009004802421220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a26 : G x26 [] := by decide +kernel
def c26 := ticket x26 [] a26
def x27 : Box := ⟨(72,⟨[31,47,191,9343,131071,144271,1048447,3135487],[],41538377797853123993733735103388513,116,3135488⟩), unpack 45 0x12509184882461210908480242120090048424012209104882421200908480242121090048024012209104882461210908480242120090048024012109004842401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a27 : G x27 [] := by decide +kernel
def c27 := ticket x27 [] a27
def x28 : Box := ⟨(73,⟨[31,191,1531,8191,9343,131071,144271,770047],[],2596148545124751332486062286518357,112,770048⟩), unpack 35 0x48c24612309104802401210900480248123091048824012009004842401200908484240121090048024412209084802401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a28 : G x28 [] := by decide +kernel
def c28 := ticket x28 [] a28
def x29 : Box := ⟨(69,⟨[31,47,71,8191,195967,3104887,33554167,306151423],[],1361129469855313607241237183249276404921,131,306151424⟩), unpack 25 0x126092049024812009004802401200900480240121090048024212009084802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a29 : G x29 [] := by decide +kernel
def c29 := ticket x29 [] a29
def x30 : Box := ⟨(70,⟨[31,47,71,8191,9343,195967,3104887,33554167],[],41538375070228548414928905958728761,116,33554168⟩), unpack 43 0x4a824012509104802421200900480242120090007c2461230900484240120090848024012309104842401200908480240125090848024212009084802401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a30 : G x30 [x29] := by decide +kernel
def c30 := ticket x30 [c29] a30
def x31 : Box := ⟨(72,⟨[31,71,8191,131071,195967,388111,1756483],[],81129640510857651519777029467867,107,1756484⟩), unpack 55 0x48c2481250908480246120090048024812109084802441210900484240121090048024212109004882421200900488246121090848024212009004842421200910488244121090048024012109084802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a31 : G x31 [] := by decide +kernel
def c31 := ticket x31 [] a31
def x32 : Box := ⟨(72,⟨[31,47,71,8191,9343,131071,195967,3104887],[],162259321139753702402838569436593,108,3104888⟩), unpack 40 0x91849803e123091048824612109004842421200900480242120090048024212109004802401210908484242120092048824012009104802401200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a32 : G x32 [x30] := by decide +kernel
def c32 := ticket x32 [c30] a32
def x33 : Box := ⟨(68,⟨[47,71,191,9343,1048447,4194271,16777183,199102471,260046847],[],5846006570965094665263122078494039130713227565759,163,260046848⟩), unpack 30 0x24a1220908480240123091048424012009084842401200918488240120091048824212109004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a33 : G x33 [] := by decide +kernel
def c33 := ticket x33 [] a33
def x34 : Box := ⟨(68,⟨[31,47,71,191,1048447,4194271,16777183,199102471,306151423],[],22835963181056786209732053145102531851318021727,155,306151424⟩), unpack 28 0x918490246122090848424012109004802401240918480242120090048024212009084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a34 : G x34 [] := by decide +kernel
def c34 := ticket x34 [] a34
def x35 : Box := ⟨(69,⟨[31,47,71,191,9343,1048447,4194271,16777183,199102471],[],696898292713842958546452918282509355139807,140,199102472⟩), unpack 31 0x49407e1230910490246121090848024012009084802421200900484240121090848424012000f84842421200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a35 : G x35 [x34,x33] := by decide +kernel
def c35 := ticket x35 [c34,c33] a35
def x36 : Box := ⟨(69,⟨[47,71,9343,195967,1048447,4194271,16777183,192503551],[],22300745363003455462290892332423018746763209,145,192503552⟩), unpack 26 0x246122090848024012309184802421200900484240120092048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a36 : G x36 [] := by decide +kernel
def c36 := ticket x36 [] a36
def x37 : Box := ⟨(69,⟨[47,71,127,191,9343,195967,1048447,4194271,16777183,260046847],[],730750825040861605861172446389390383425813140361,160,260046848⟩), unpack 21 0x12409084882441210900480240125091048424012009084802421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a37 : G x37 [] := by decide +kernel
def c37 := ticket x37 [] a37
def x38 : Box := ⟨(68,⟨[47,71,9343,195967,1048447,32505793,33554167,99356671],[],178405961863638306529371067488800104222756463,148,99356672⟩), unpack 25 0x1230910488242120091048c2441210908480240121090048024012109004842441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a38 : G x38 [] := by decide +kernel
def c38 := ticket x38 [] a38
def x39 : Box := ⟨(70,⟨[47,71,127,191,9343,195967,1048447,4194271,32505793],[],5444518096197621141021389467139705695273,133,32505794⟩), unpack 56 0x9204a003e1230918484242120090848024012309104882441210900480240120090848024012209084802401220910484240120091048424012009084842421200908484242120091048424212009004802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a39 : G x39 [x38] := by decide +kernel
def c39 := ticket x39 [c38] a39
def x40 : Box := ⟨(70,⟨[31,47,71,127,191,9343,195967,1048447,4194271,16777183],[],87112287026755259146427358290835581198953,137,16777184⟩), unpack 49 0x12c0918484242120090848024005f01f848c2421200910490246121090048024212009104802401200900480242120091048c2441210900480242120090048003e12109004882401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a40 : G x40 [x37,x35,x36] := by decide +kernel
def c40 := ticket x40 [c37,c35,c36] a40
def x41 : Box := ⟨(70,⟨[31,47,71,127,191,9343,195967,524287,1048447,33554167],[],21778072405723338289283396342823468433009,135,33554168⟩), unpack 34 0x25212509104842401200908480242121090848024012109084802421200910484240120091848424212009004802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a41 : G x41 [] := by decide +kernel
def c41 := ticket x41 [] a41
def x42 : Box := ⟨(71,⟨[31,47,71,127,191,9343,195967,524287,1048447,4194271],[],2722259131845699874174523839683176511817,132,4194272⟩), unpack 28 0x95817c24012209184842441210900480242121090848024012001f807c24412209004802401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a42 : G x42 [x41,x39,x40] := by decide +kernel
def c42 := ticket x42 [c41,c39,c40] a42
def x43 : Box := ⟨(68,⟨[71,191,9343,195967,1048573,32251903,33554167,98554111],[],713623847305031079884635323821462682045516611,150,98554112⟩), unpack 55 0x498246124090048024212009004802401230908480240120092048c2481200910480240120090048024012109104842401200908480240124090848c2421210908480242120090848024412109004802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a43 : G x43 [] := by decide +kernel
def c43 := ticket x43 [] a43
def x44 : Box := ⟨(67,⟨[31,191,1048573,33554167,42454591,98554111,199102471],[],44601490564892729923512217397105452961823517,146,199102472⟩), unpack 35 0x49024812209084802441200900488244122090848024212109004802401220908488242120090848024012109004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a44 : G x44 [] := by decide +kernel
def c44 := ticket x44 [] a44
def x45 : Box := ⟨(68,⟨[31,127,191,195967,1048573,33554167,42454591,98554111],[],5575186348613184051467430937839227852538043,143,98554112⟩), unpack 41 0x124092048c2441210908480240121090048024412109004802421200900490246122090848024012109084802401220908480240121090048003e1210910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a45 : G x45 [x44] := by decide +kernel
def c45 := ticket x45 [c44] a45
def x46 : Box := ⟨(69,⟨[47,127,8191,9343,195967,1048573,33554167,53810047],[],43556144006996081054950382132188535801611,136,53810048⟩), unpack 32 0x910488244125090048c240121090048024412109004802421200900484240122090848c24412109084802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a46 : G x46 [] := by decide +kernel
def c46 := ticket x46 [] a46
def x47 : Box := ⟨(69,⟨[31,47,127,191,8191,195967,1048573,33554167,42454591],[],21778071895246031457599745992904673666901,135,42454592⟩), unpack 30 0x24c121090007c244123091048424012009084802401220918488242120090048424012009004842421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a47 : G x47 [x45] := by decide +kernel
def c47 := ticket x47 [c45] a47
def x48 : Box := ⟨(69,⟨[31,71,127,191,9343,195967,1048573,33554167,98554111],[],87112288748974203522372285129503787085469,137,98554112⟩), unpack 17 0x1240910488244121090848024012109004842401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a48 : G x48 [] := by decide +kernel
def c48 := ticket x48 [] a48
def x49 : Box := ⟨(70,⟨[31,47,71,127,191,8191,9343,195967,1048573,33554167],[],340282381378427145970930783519532528083,129,33554168⟩), unpack 47 0x4b00be12309104842461220908480240121090048024012009000fc24412109004802401220900480244122091048424612209084802401210900480240121090048003e1200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a49 : G x49 [x48,x46,x47] := by decide +kernel
def c49 := ticket x49 [c48,c46,c47] a49
def x50 : Box := ⟨(70,⟨[47,71,191,8191,9343,195967,1048573,4194271,32251903],[],348449158112198031204283932700511897775301,139,32251904⟩), unpack 30 0x24612300f8488248123091048424012009084802401220908480240121090048024212009004842421220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a50 : G x50 [x43] := by decide +kernel
def c50 := ticket x50 [c43] a50
def x51 : Box := ⟨(71,⟨[31,191,8191,9343,131071,195967,1048573,3390391],[],10633824133852824286372582519152138811,124,3390392⟩), unpack 50 0x2461260910484240120091848024212009004842401220900480242120090048c2481230910480240122090048024012209084842401200908484240121090048c24412109004802421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a51 : G x51 [] := by decide +kernel
def c51 := ticket x51 [] a51
def x52 : Box := ⟨(71,⟨[31,47,71,127,191,8191,9343,195967,1048573,4194271],[],42535298939964058829374063386024549979,126,4194272⟩), unpack 40 0x958484244123091048424012109004882421200900480244121090848024003f00f848c2441200900480246120090048424012009084802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a52 : G x52 [x49,x50] := by decide +kernel
def c52 := ticket x52 [c49,c50] a52
def x53 : Box := ⟨(71,⟨[31,47,127,191,8191,9343,195967,524287,1163263,4194271],[],348449201679514878418321412332600658199953,139,4194272⟩), unpack 51 0x494244123091848424012209104842401200900480244122090848024212009084802401220908480240126091048424012009284802401200908480240120090048024012109004842401240900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a53 : G x53 [] := by decide +kernel
def c53 := ticket x53 [] a53
def x54 : Box := ⟨(72,⟨[31,47,71,127,191,9343,131071,195967,524287,1048447],[],85070618152748768071478694197660005417,127,1048448⟩), unpack 55 0x4a4248121090048c242120091048424212009004802441210900484240121090007c24212209104882441220900480242120090848024212009004902441200900488240120090848424012009084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a54 : G x54 [x42] := by decide +kernel
def c54 := ticket x54 [c42] a54
def x55 : Box := ⟨(72,⟨[31,47,127,8191,9343,131071,195967,524287,1735807],[],85070650283115083326745859128697182287,127,1735808⟩), unpack 50 0x24a123091848424012109004842401200908480244121091848424012109004802421210900488248125090848424012409004802421200900480240120090848024212009184802401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a55 : G x55 [] := by decide +kernel
def c55 := ticket x55 [] a55
def x56 : Box := ⟨(72,⟨[71,127,191,8191,9343,131071,195967,524287,1491967],[],680565138186212844985192558336751953031,130,1491968⟩), unpack 29 0x1220910494244121090848024012309104802401220908480240120091048424012009084802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a56 : G x56 [] := by decide +kernel
def c56 := ticket x56 [] a56
def x57 : Box := ⟨(72,⟨[31,47,71,127,191,8191,9343,131071,195967,1048573],[],1329228408789043234169868342334013179,121,1048574⟩), unpack 21 0x12801f807c2421200918484242122091048424012009004842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a57 : G x57 [x52,x51] := by decide +kernel
def c57 := ticket x57 [c52,c51] a57
def x58 : Box := ⟨(71,⟨[31,127,191,9343,131071,195967,770047,1048447,1163263],[],43556145565045917405517722180634341485023,136,1163264⟩), unpack 50 0x24a121091048c24612209084802421200908480240121090848024012109084802441210910484242120090048024612409084842401220900480240120090048024812109004802461200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a58 : G x58 [] := by decide +kernel
def c58 := ticket x58 [] a58
def x59 : Box := ⟨(72,⟨[31,47,127,191,9343,131071,195967,1048447,1163263],[],2658459602540050306097332945248555023,122,1163264⟩), unpack 26 0x248122090048024612309104842421200910480244120090048424012009004802461210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a59 : G x59 [] := by decide +kernel
def c59 := ticket x59 [] a59
def x60 : Box := ⟨(73,⟨[31,71,127,191,8191,9343,131071,195967,770047],[],20769226337264242164144105134682023,115,770048⟩), unpack 47 0x48c24c01f091849424212109084842401210908480242122090048024212009004882421200910480240120092048c2421200908480242120090048424012009084802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a60 : G x60 [x58] := by decide +kernel
def c60 := ticket x60 [c58] a60
def x61 : Box := ⟨(73,⟨[31,47,71,127,191,8191,9343,131071,195967,524287],[],664614838221832061395074795552882601,120,524288⟩), unpack 45 0x12a04f81fc24812109184902421200908480240121090048824212009004800be121090848024003f091048424012000f848c248120090048024212009004802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a61 : G x61 [x55,x56,x53,x57,x54] := by decide +kernel
def c61 := ticket x61 [c55,c56,c53,c57,c54] a61
def x62 : Box := ⟨(73,⟨[31,47,71,8191,9343,131071,195967,388111],[],20282421674885736322535435274329,105,388112⟩), unpack 43 0x49424612409184842421200908480240122090848024212009184842401210900480242120091848c24412109004842401210900480242121090048024212001f807c240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a62 : G x62 [x32,x31] := by decide +kernel
def c62 := ticket x62 [c32,c31] a62
def x63 : Box := ⟨(67,⟨[47,71,127,191,9343,262111,3135487,16252861,536866807,2147483647],[],2993155356101843955573368799245673766034806859761747,172,2147483648⟩), unpack 28 0x92848c24612109004882421200900480242120090048c244121090848024012109084802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a63 : G x63 [] := by decide +kernel
def c63 := ticket x63 [] a63
def x64 : Box := ⟨(68,⟨[47,71,127,191,9343,262111,3135487,16252861,536866807],[],1393796576883476475466436368744871641872301,141,536866808⟩), unpack 31 0x4a024412109004802401220918480240120090048424212000f8488244121090048024212009104882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a64 : G x64 [x63] := by decide +kernel
def c64 := ticket x64 [c63] a64
def x65 : Box := ⟨(69,⟨[47,71,127,191,9343,131071,262111,16252861,100335583],[],10889035830919079453700628138117008061477,134,100335584⟩), unpack 38 0x24e122090848024012709184882421210900480242120090048424012209084802401220908480240121090048024012109004882421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a65 : G x65 [] := by decide +kernel
def c65 := ticket x65 [] a65
def x66 : Box := ⟨(70,⟨[47,71,127,191,9343,131071,262111,3135487,16252861],[],340282373107663825295612439097504254853,129,16252862⟩), unpack 45 0x1250948488240120090848007e1220910484240120090848024612109004842401210900484240121090048424012009084942421200910484240120090848024012000f8480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a66 : G x66 [x65,x64] := by decide +kernel
def c66 := ticket x66 [c65,c64] a66
def x67 : Box := ⟨(70,⟨[71,127,191,9343,262111,4194271,4605247,32505727],[],680564757910635861440345517266787853433,130,32505728⟩), unpack 56 0x91849824a12109104842421200900488240120092048c240120090048c242120090848024012009004842441200900488240120091048424012009184882421200900484240120090848424012209084802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a67 : G x67 [] := by decide +kernel
def c67 := ticket x67 [] a67
def x68 : Box := ⟨(70,⟨[47,71,127,191,1531,9343,262111,4194271,16252861],[],5316912507867844403333672150552405689,123,16252862⟩), unpack 46 0x24812209204902461220908484240120090048424012309104842421210900480242120090048824212009004842401220908480240120090848024212009104842401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a68 : G x68 [] := by decide +kernel
def c68 := ticket x68 [] a68
def x69 : Box := ⟨(72,⟨[47,71,127,191,9343,131071,253951,262111,3135487],[],5316913061218227123067506362187574423,123,3135488⟩), unpack 56 0x91849c244121090048424001f091048824212309084842401210910484242121090048024012009084802441220908484240120090048824412209084842441210900480240121090048424212009084842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a69 : G x69 [x66] := by decide +kernel
def c69 := ticket x69 [c66] a69
def x70 : Box := ⟨(72,⟨[47,71,127,191,1531,9343,253951,262111,4194271],[],83076773269982863575280030777654099,117,4194272⟩), unpack 48 0x92048c07e1220908488242120090048024012609184882401200908484246122090848824212009004802421200900480244120090007c242121090848024212109004802441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a70 : G x70 [x68,x67] := by decide +kernel
def c70 := ticket x70 [c68,c67] a70
def x71 : Box := ⟨(66,⟨[8191,131071,388111,770047,306151423,2080366303,3561913231],[],187072209628678286968362275226339506923736766029951,168,3561913232⟩), unpack 27 0x48c246120091048c24012109004802421200908484240121091048424412109084802401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a71 : G x71 [] := by decide +kernel
def c71 := ticket x71 [] a71
def x72 : Box := ⟨(67,⟨[71,8191,131071,388111,770047,3135487,65011447,306151423,2147483647],[],784637717366477161006755929764934085055498743264607659151,190,2147483648⟩), unpack 55 0x48c2461230908484240123091048424212009004882421210900480240122091048824212109084842401200908480240122091048824412209084802421200908480240121090848424012009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a72 : G x72 [] := by decide +kernel
def c72 := ticket x72 [] a72
def x73 : Box := ⟨(67,⟨[71,8191,131071,388111,770047,3135487,306151423,2080366303],[],11692013105074902178037200506315556649153773311817,164,2080366304⟩), unpack 34 0x248121091848c240120090048c24012109004802401220910484240120092048024812009084842401220900480240120090007c242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a73 : G x73 [x71] := by decide +kernel
def c73 := ticket x73 [c71] a73
def x74 : Box := ⟨(68,⟨[71,8191,131071,388111,770047,3135487,65011447,306151423],[],365375409709221017880354517905641627945536920433,159,306151424⟩), unpack 25 0x12509000fc2441220908484242120090048824412209084802401210900488242120090007c242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a74 : G x74 [x72,x73] := by decide +kernel
def c74 := ticket x74 [c72,c73] a74
def x75 : Box := ⟨(67,⟨[71,8191,9343,388111,770047,3135487,67108351,260045791,2147483647],[],49039857330575001321096510710730180207543316352327083063,186,2147483648⟩), unpack 55 0x49024a1220908480240123090848024812209104842401210900480244121090848024012109004802421200910480240122090848824412209084802401200908480242120090048824212109084802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a75 : G x75 [] := by decide +kernel
def c75 := ticket x75 [] a75
def x76 : Box := ⟨(68,⟨[71,8191,9343,388111,770047,3135487,8126431,536866807],[],5708990787464198250742839335683046949344224273,153,536866808⟩), unpack 29 0x1240920488244122091048424012009084802421200900484240121090848424012009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a76 : G x76 [] := by decide +kernel
def c76 := ticket x76 [] a76
def x77 : Box := ⟨(69,⟨[71,8191,9343,131071,388111,770047,8126431,100335583],[],44601490830237351515376329680340946478642921,146,100335584⟩), unpack 51 0x49024a12209084802421220908480240122090848024012309084842401210900480242120090048c248122090848424012109004882421200900484240120091048424012109004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a77 : G x77 [] := by decide +kernel
def c77 := ticket x77 [] a77
def x78 : Box := ⟨(69,⟨[71,8191,9343,131071,388111,770047,3135487,65011447],[],11150372647176139272937994022625887745408753,144,65011448⟩), unpack 50 0x24e01f092048c2441210910484242121090048024212009084842401200910484240120090848424012009184882421210900480242120090048c244121090048024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a78 : G x78 [x74] := by decide +kernel
def c78 := ticket x78 [c74] a78
def x79 : Box := ⟨(69,⟨[71,8191,9343,388111,770047,3135487,8126431,67108351],[],713623849762262944567620610740467587570694089,150,67108352⟩), unpack 46 0x24e124090848424212001f848824612209084842421210900484240121090048024212109004802481210900484240121090848424012000f848c24212109004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a79 : G x79 [x76,x75] := by decide +kernel
def c79 := ticket x79 [c76,c75] a79
def x80 : Box := ⟨(68,⟨[71,1531,8191,9343,388111,770047,16252861,33554167],[],348449146813519610058218000945555887641439,139,33554168⟩), unpack 53 0x123092848c24612009084842401200908480240122091048c244121091048424412109084802401200900488242120090048024012209004802441210908480240121090048024412209084802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a80 : G x80 [] := by decide +kernel
def c80 := ticket x80 [] a80
def x81 : Box := ⟨(71,⟨[71,1531,8191,9343,131071,253951,770047,3104887],[],170141207210606591111950546133145636229,128,3104888⟩), unpack 49 0x123092049024812009104882401200900480240122090048024412009004802441240910484242120090048c24012209004842401200908480240121090048824212009084802421200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a81 : G x81 [] := by decide +kernel
def c81 := ticket x81 [] a81
def x82 : Box := ⟨(67,⟨[71,131071,776221,3135487,65011447,98554111,306151423],[],11417981555495941883667989344470256451593239709,154,306151424⟩), unpack 47 0x49424812009104842421200910484242120090048024212009184882441220908484240120090848024612009104882441210908480240120090048424012009084802441200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a82 : G x82 [] := by decide +kernel
def c82 := ticket x82 [] a82
def x83 : Box := ⟨(67,⟨[47,71,8191,131071,3135487,65011447,99356287,306151423],[],5708990778215661824121481366054101708305252561,153,306151424⟩), unpack 52 0x938480246120090048424212009204802401210918480242120090048424012309084842421210900484244122090848024012209084842401200908480244121091048824212009004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a83 : G x83 [] := by decide +kernel
def c83 := ticket x83 [] a83
def x84 : Box := ⟨(67,⟨[47,71,8191,131071,776221,65011447,100335583,306151423],[],1427247694694120292320807418521227866873775667,151,306151424⟩), unpack 53 0x127090048c240121090848024012409004842441210900480242122090848424012009004902441210908484240120091048824212109084802401210908480240120091848824212009084802401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a84 : G x84 [] := by decide +kernel
def c84 := ticket x84 [] a84
def x85 : Box := ⟨(67,⟨[47,71,8191,9343,131071,65011447,100335583,397425151],[],22300745246324766427592524166192268294447857,145,397425152⟩), unpack 51 0x49c246121091048424012009104882421210900484240120090048824412009004842401220908484240121090048c24412209084842401200908480244121090048024012209084842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a85 : G x85 [] := by decide +kernel
def c85 := ticket x85 [] a85
def x86 : Box := ⟨(68,⟨[71,9343,131071,776221,3135487,65011447,98554111],[],348449145287815908727982703008326719511069,139,98554112⟩), unpack 48 0x91807c24812409184882421220908488240120090848024212109084802421210900484240122090848424012009084802401230910484242120090048424012009104842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a86 : G x86 [x82] := by decide +kernel
def c86 := ticket x86 [c82] a86
def x87 : Box := ⟨(68,⟨[47,71,8191,9343,131071,3135487,65011447,99356287],[],174224572658180747449169950136222206162001,138,99356288⟩), unpack 40 0x94007c248122090848024012209104882421200900484240121090848024212009004882421200900488242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a87 : G x87 [x83] := by decide +kernel
def c87 := ticket x87 [c83] a87
def x88 : Box := ⟨(67,⟨[71,9343,776221,3135487,67108351,98554111,260045791],[],713623847148213218404487040935339307570628117,150,260045792⟩), unpack 52 0x920490246122090848424012209084882441200900484240120091048424012109004842401210900488242122091048424212109004802421200908484240120091048424012209084842421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a88 : G x88 [] := by decide +kernel
def c88 := ticket x88 [] a88
def x89 : Box := ⟨(67,⟨[47,71,8191,9343,3135487,67108351,99356287,260045791],[],356811923603337289342332577277947293944228393,149,260045792⟩), unpack 41 0x1230918484240122091048824212009004842401220910484242120090048024012209104882461220908480242120090848024012109004882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a89 : G x89 [] := by decide +kernel
def c89 := ticket x89 [] a89
def x90 : Box := ⟨(67,⟨[47,71,8191,776221,8126431,67108351,100335583,306151423],[],91343852504326422561794838449635083814942845371,157,306151424⟩), unpack 30 0x2481240918484244121090048024612009004802401230910484240120090048024212109004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a90 : G x90 [] := by decide +kernel
def c90 := ticket x90 [] a90
def x91 : Box := ⟨(68,⟨[47,71,8191,9343,776221,8126431,67108351,100335583],[],2787593164144534340429471646241345701937211,142,100335584⟩), unpack 56 0x930490246121091048424012109004842401200918484240121090048024012000f849024612109084882441210908480240120091048824012009004802421210900484240120091848824412009004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a91 : G x91 [x90] := by decide +kernel
def c91 := ticket x91 [c90] a91
def x92 : Box := ⟨(68,⟨[71,9343,776221,3135487,8126431,67108351,98554111],[],22300745309138656632408228551390821567115797,145,98554112⟩), unpack 39 0x49003e122091848824012109004802401220900480244124090848424212109004842401200910488242121090048024012209104842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a92 : G x92 [x88] := by decide +kernel
def c92 := ticket x92 [c88] a92
def x93 : Box := ⟨(68,⟨[71,9343,131071,776221,8126431,98554111,100335583],[],1393796588699163462027024801092893708042933,141,100335584⟩), unpack 40 0x92048c244122090848824212209084842401200900480240121090848024212009104882421220918484242120090848424012009004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a93 : G x93 [] := by decide +kernel
def c93 := ticket x93 [] a93
def x94 : Box := ⟨(69,⟨[47,71,8191,9343,776221,3135487,8126431,67108351],[],87112287247725999115091430361832235637979,137,67108352⟩), unpack 45 0x12602f849407e12309104842421210900480242120090048c24412109084802401210900480242120090848003e1230910484244121090048024012209084802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a94 : G x94 [x91,x89,x92] := by decide +kernel
def c94 := ticket x94 [c91,c89,c92] a94
def x95 : Box := ⟨(69,⟨[47,71,8191,9343,131071,776221,3135487,65011447],[],1361129487591517162529857298961751027283,131,65011448⟩), unpack 38 0x24807f02f84a007e01f09204882421200900488242121090048024212009004882421200900488242120090048824212009004882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a95 : G x95 [x85,x84,x87,x86] := by decide +kernel
def c95 := ticket x95 [c85,c84,c87,c86] a95
def x96 : Box := ⟨(69,⟨[71,9343,131071,776221,3135487,8126431,98554111],[],43556143830953510740658475194232478959637,136,98554112⟩), unpack 34 0x24812309104882441220900480240122090848024012209084842401200908484242121090048003e12209104842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a96 : G x96 [x93] := by decide +kernel
def c96 := ticket x96 [c93] a96
def x97 : Box := ⟨(69,⟨[47,8191,131071,776221,3135487,8126431,42454591],[],10889035811739619795574630634749187855373,134,42454592⟩), unpack 31 0x49024a1230908480244121090848024012109084842401210900484240121090048024812109004842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a97 : G x97 [] := by decide +kernel
def c97 := ticket x97 [] a97
def x98 : Box := ⟨(67,⟨[71,1531,9343,776221,16252861,33554167,98554111],[],10889035839908786462399705925466665167347,134,98554112⟩), unpack 36 0x91849024612009084882421200900480246123091048024012009084802441210900480242120090848024012109104842421210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a98 : G x98 [] := by decide +kernel
def c98 := ticket x98 [] a98
def x99 : Box := ⟨(69,⟨[71,8191,9343,776221,4194271,8126431,18420991],[],680564772110830547738630440329051901621,130,18420992⟩), unpack 53 0x123091849024212009104842421200900484240120091848c244120091048424012109004882441210900480240121090048824412309104842401200908480240120090048424212009084842401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a99 : G x99 [] := by decide +kernel
def c99 := ticket x99 [] a99
def x100 : Box := ⟨(70,⟨[47,71,1531,8191,9343,776221,4194271,8126431],[],2658456285374605184033184240454684967,122,8126432⟩), unpack 54 0x24812409200fc24412309104802401210900480242121090048824212209084802401200908484240123091048424412109004802421200908480240120090007c246122091048424012109004802421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a100 : G x100 [x99,x98] := by decide +kernel
def c100 := ticket x100 [c99,c98] a100
def x101 : Box := ⟨(71,⟨[47,71,8191,9343,131071,253951,776221,3135487],[],5316912796962562222951594831116982139,123,3135488⟩), unpack 52 0x91849c24812209104842421200900480242121090048424012003f817c07e01f091048824a1250908480242120090848024212009004882401200900480240123090048024012009084842421200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a101 : G x101 [x96,x94,x95,x97] := by decide +kernel
def c101 := ticket x101 [c96,c94,c95,c97] a101
def x102 : Box := ⟨(69,⟨[47,71,9343,131071,253951,388111,2096893,100335583],[],21778071498215927855334504781611433972043,135,100335584⟩), unpack 33 0x124091848c2441220900484240120091048824412209004802421200908484240120090048424012009004842441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a102 : G x102 [] := by decide +kernel
def c102 := ticket x102 [] a102
def x103 : Box := ⟨(68,⟨[71,9343,253951,388111,2096893,18420991,33554167],[],21778071637320041740809268543415107737901,135,33554168⟩), unpack 41 0x1240918484240121090848024012509204842421200910484240121090848024212009004882421200900488242120090048424012009104882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a103 : G x103 [] := by decide +kernel
def c103 := ticket x103 [] a103
def x104 : Box := ⟨(69,⟨[71,9343,253951,388111,2096893,4194271,18420991],[],2722259035795284943067304623680815183013,132,18420992⟩), unpack 41 0x123092048824012109004942461220908480240121090048424212009104842401200908480242120090048c2441210900480242120090048424001f0908484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a104 : G x104 [x103] := by decide +kernel
def c104 := ticket x104 [c103] a104
def x105 : Box := ⟨(70,⟨[47,71,9343,131071,253951,388111,2096893,3135487],[],680564741102132879253207911237038312427,130,3135488⟩), unpack 33 0x12400f84902461210900488244121090848024012109004842401230908480242121090848024012009004842421200908488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a105 : G x105 [x102] := by decide +kernel
def c105 := ticket x105 [c102] a105
def x106 : Box := ⟨(67,⟨[71,253951,1048447,3135487,6209773,306151423,1577046271],[],45671926191899549240664252418340423643601664197,156,1577046272⟩), unpack 54 0x248124091048c242120090848024012009104842421200900484240120091048424212109004882441210900480240122091048424212109004882441220918480242121090848024012109084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a106 : G x106 [] := by decide +kernel
def c106 := ticket x106 [] a106
def x107 : Box := ⟨(68,⟨[47,131071,1048447,3104887,3135487,8126431,42454591],[],5575186404899125995326607709283762550582727,143,42454592⟩), unpack 22 0x24612309104842401200908480240123091848424012109004802421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a107 : G x107 [] := by decide +kernel
def c107 := ticket x107 [] a107
def x108 : Box := ⟨(69,⟨[47,71,9343,131071,1048447,3104887,3135487,8126431],[],87112289628442067110666340037912784019441,137,8126432⟩), unpack 45 0x1240920484242120091848424012109004842401220908480240121090007c244123091848424012109004802421210910484240120090848024212009084882441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a108 : G x108 [x107] := by decide +kernel
def c108 := ticket x108 [c107] a108
def x109 : Box := ⟨(69,⟨[47,71,1531,9343,253951,1048447,4194271,6209773],[],85070598958159408027477216334706011447,127,6209774⟩), unpack 34 0x24812209084882421200908480242120091048824412209104882441220900480242120090848424012109004802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a109 : G x109 [] := by decide +kernel
def c109 := ticket x109 [] a109
def x110 : Box := ⟨(70,⟨[47,71,9343,131071,253951,1048447,3104887,3135487],[],2722259385877083234303081847242410526161,132,3135488⟩), unpack 39 0x48c24a1220908488244121090848024212009004802481210910484240121090848007e122091048424212109004802401200908480242120090007c242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a110 : G x110 [x108,x106] := by decide +kernel
def c110 := ticket x110 [c108,c106] a110
def x111 : Box := ⟨(71,⟨[47,71,1531,9343,131071,253951,1048447,3104887],[],1329228639690681043078162437965180693,121,3104888⟩), unpack 54 0x24a03f091848424001f091848c24612209084802421200918488242120090048424012009004842401200910488240120090848024212009104882441200908480240121091048024012109104882441200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a111 : G x111 [x109,x110] := by decide +kernel
def c111 := ticket x111 [c109,c110] a111
def x112 : Box := ⟨(71,⟨[47,71,1531,9343,131071,253951,388111,2096893],[],332307108473856035166677875591225751,119,2096894⟩), unpack 46 0x24a1220908480246121090048424012001f848c03e122091848c2441220908480240120091048424012009004842401200900484240122091048024212009004882441220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a112 : G x112 [x104,x105] := by decide +kernel
def c112 := ticket x112 [c104,c105] a112
def x113 : Box := ⟨(64,⟨[47,1531,8191,6209773,33554167,65011447,148897663,306151423],[],93536104871723522588608801372624607271892906275007,167,306151424⟩), unpack 30 0x2481200908488244121090848024212009004842461230908484240122091048824012009084802401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a113 : G x113 [] := by decide +kernel
def c113 := ticket x113 [] a113
def x114 : Box := ⟨(66,⟨[1531,9343,1163263,6209773,8126431,33554167,98554111],[],713623857842379059772088149982373654972197193,150,98554112⟩), unpack 56 0x91848c2461220908488242121090048024012309084802421200900484240122091048c244122090848c2441210908480240121090848024012009084802421210900480242121090048024012209084882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a114 : G x114 [] := by decide +kernel
def c114 := ticket x114 [] a114
def x115 : Box := ⟨(66,⟨[47,1531,8191,9343,1163263,6209773,33554167,65011447],[],22300745440825565748645873547395303320458687,145,65011448⟩), unpack 52 0x920490240120090848c244121090048824412109004802401210908480240120091048024012600f848c244122090848024012109004842401200918488242120090048424012009104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a115 : G x115 [x113] := by decide +kernel
def c115 := ticket x115 [c113] a115
def x116 : Box := ⟨(70,⟨[47,8191,9343,131071,253951,1163263,3104887,3135487],[],348449234195535009596936142018259904284249,139,3135488⟩), unpack 41 0x1230918490244121090048024212209084802401210908480240122092048824212109004802421200908480240120090048824412109004802401210910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a116 : G x116 [] := by decide +kernel
def c116 := ticket x116 [] a116
def x117 : Box := ⟨(71,⟨[47,1531,8191,9343,131071,253951,1163263,3104887],[],170141281897633158642631665648735240637,128,3104888⟩), unpack 52 0x92817c2461210908480244124091848024012009200fc03e122091048424412109004802401210900484240122090048024012109084802441210900480244121091048824212009084802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a117 : G x117 [x114,x115,x116] := by decide +kernel
def c117 := ticket x117 [c114,c115,c116] a117
def x118 : Box := ⟨(72,⟨[47,71,1531,9343,131071,253951,388111,1048447],[],166153633474902600419953673663841629,118,1048448⟩), unpack 53 0x12809084842421210900484244122090848024012001f807c244121091048824612309104882421220908480240120090048424412109004802401210908480240121090848024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a118 : G x118 [x111,x112] := by decide +kernel
def c118 := ticket x118 [c111,c112] a118
def x119 : Box := ⟨(72,⟨[47,1531,8191,9343,131071,253951,388111,1163263],[],21267667086941425834160927076121057861,125,1163264⟩), unpack 48 0x9284902421220908480240123091848824212009004842401200910488240121090048024212009104842461220908480240121090048024012000f848824212109004802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a119 : G x119 [x117] := by decide +kernel
def c119 := ticket x119 [c117] a119
def x120 : Box := ⟨(72,⟨[71,1531,8191,9343,131071,253951,388111,770047],[],21267657751060098059301429781593109837,125,770048⟩), unpack 42 0x24809f09184940fe05f01f848824412109004842401210900480242120090048424612300f84882441210900480242120090848024412209104842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a120 : G x120 [x80,x77,x79,x78,x81] := by decide +kernel
def c120 := ticket x120 [c80,c77,c79,c78,c81] a120
def x121 : Box := ⟨(72,⟨[71,1531,8191,131071,253951,388111,1756483],[],5192303042384814682745697704586151,113,1756484⟩), unpack 33 0x123091848c2441210910484248121090048824212009004842401200900484240121090048024412109004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a121 : G x121 [] := by decide +kernel
def c121 := ticket x121 [] a121
def x122 : Box := ⟨(72,⟨[1531,8191,9343,131071,253951,388111,1708543],[],664614778808351740420253527662532043,120,1708544⟩), unpack 28 0x91848c246122091048c24212009104802401200900484240121090048024412109004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a122 : G x122 [] := by decide +kernel
def c122 := ticket x122 [] a122
def x123 : Box := ⟨(69,⟨[47,127,191,131071,434803,524287,260045791,612228103],[],1393796576427284186838109215040492512695189,141,612228104⟩), unpack 40 0x92048c240121090848024012309104842461220908480240122090848024012009084802421210908480240123091048424212009004882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a123 : G x123 [] := by decide +kernel
def c123 := ticket x123 [] a123
def x124 : Box := ⟨(70,⟨[47,127,191,8191,131071,434803,524287,8126431,306151423],[],178405962177415068905672880155077468472998019,148,306151424⟩), unpack 34 0x24c12509104842401200910484242120090848024412109004802421200900488242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a124 : G x124 [] := by decide +kernel
def c124 := ticket x124 [] a124
def x125 : Box := ⟨(70,⟨[47,127,191,8191,9343,131071,434803,524287,260045791],[],174224572337985130759563760108291087030019,138,260045792⟩), unpack 32 0x93007c2481210910484240120091048824412109084802401210900484240121090848024012109004842421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a125 : G x125 [x123] := by decide +kernel
def c125 := ticket x125 [c123] a125
def x126 : Box := ⟨(71,⟨[47,127,191,8191,9343,131071,253951,434803,16777183],[],5444518251956099924112098408599854787331,133,16777184⟩), unpack 50 0x2481240908484240123092048c24412209104842401200900480242120090048c2401220908480240121090048824212209084802401200900484240121090048824212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a126 : G x126 [] := by decide +kernel
def c126 := ticket x126 [] a126
def x127 : Box := ⟨(72,⟨[47,127,191,8191,9343,131071,253951,434803,524287],[],170141205514853581850597906594306807459,128,524288⟩), unpack 35 0x49024e1230910484240120090848024005f01f8488246122090848024012109004802421200910480240120090007c2441210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a127 : G x127 [x126,x124,x125] := by decide +kernel
def c127 := ticket x127 [c126,c124,c125] a127
def x128 : Box := ⟨(69,⟨[47,191,8191,9343,507901,524287,3135487,9233407,67108351],[],91343854022538271063672452206581128352563189581,157,67108352⟩), unpack 49 0x124091848c244121090048024212009004842421200900490246123091048024012109004802441210900480242120091848c2441210900480242120090048424212009084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a128 : G x128 [] := by decide +kernel
def c128 := ticket x128 [] a128
def x129 : Box := ⟨(70,⟨[47,71,127,191,8191,9343,131071,507901,3135487,16777183],[],5575186757318514246522060362540437016721979,143,16777184⟩), unpack 41 0x1250910488244121090848024012109004802441220908480242120090048c24612309084842421200908484240120090848024212009104802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a129 : G x129 [] := by decide +kernel
def c129 := ticket x129 [] a129
def x130 : Box := ⟨(70,⟨[71,127,191,8191,9343,507901,524287,4194271,4605247],[],174224572745755699304860571928109698365813,138,4605248⟩), unpack 44 0x9384982441210908480240121090048c244121090048424012009004882421200900480240121090048c2441210900480242120090048c24212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a130 : G x130 [] := by decide +kernel
def c130 := ticket x130 [] a130
def x131 : Box := ⟨(71,⟨[47,71,127,191,1531,8191,9343,507901,524287,4194271],[],2722259540273592894122693565455010244903,132,4194272⟩), unpack 48 0x93007c24812409184882401200910484242120090048424012009184882421210900480244121090048024212009004842401210900484240121090848024612109084802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a131 : G x131 [x130] := by decide +kernel
def c131 := ticket x131 [c130] a131
def x132 : Box := ⟨(69,⟨[127,191,9343,131071,507901,1163263,2096893,18420991],[],174224575932493808937425894620848325835593,138,18420992⟩), unpack 56 0x9204982421210900488242122090848024212109004802461230908480242120090048824212309084802421200900480242120091048424212009004842401200910488244121090048024012009084882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a132 : G x132 [] := by decide +kernel
def c132 := ticket x132 [] a132
def x133 : Box := ⟨(70,⟨[47,127,1531,9343,131071,507901,1735807,2096893],[],5316913903557388307712962757582955069,123,2096894⟩), unpack 54 0x24812309184842401210908480240122092048424212009004842441200900480240121090048c2441250910484242120090048c24012109004802441220900484240120090848024012109084802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a133 : G x133 [] := by decide +kernel
def c133 := ticket x133 [] a133
def x134 : Box := ⟨(71,⟨[47,127,1531,9343,131071,507901,1048447,1735807],[],2658458219586327532714703451391929151,122,1735808⟩), unpack 56 0x928484244125092048c242121090048c24212009084842421200900484240123090048824212109084802401200900480246120091048824212009004802421200900484240120090007c24412009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a134 : G x134 [x133] := by decide +kernel
def c134 := ticket x134 [c133] a134
def x135 : Box := ⟨(71,⟨[127,191,1531,9343,131071,507901,1048447,1708543],[],10633832780587424302084725562865492047,124,1708544⟩), unpack 51 0x48c244124091048424012009184882421210900480248121090049024612209084802401210900480246121090048424012009084802401210908484240120090848424212009084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a135 : G x135 [] := by decide +kernel
def c135 := ticket x135 [] a135
def x136 : Box := ⟨(71,⟨[71,127,191,1531,131071,507901,1048447,1756483],[],83076819925451860420673326248697979,117,1756484⟩), unpack 35 0x48c24612409084842401230910484240120091048424412109084802401210900480244121090048424012009104802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a136 : G x136 [] := by decide +kernel
def c136 := ticket x136 [] a136
def x137 : Box := ⟨(72,⟨[47,71,127,191,1531,9343,131071,507901,1048447],[],20769216805676084766995462919740473,115,1048448⟩), unpack 56 0x94849024807f0910488242121090848024012109084842401200900480242121090048024612409084802421200900484240121090848024212002f80fc03e1230910484242120090848024212009084802441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a137 : G x137 [x136,x134,x135,x132] := by decide +kernel
def c137 := ticket x137 [c136,c134,c135,c132] a137
def x138 : Box := ⟨(72,⟨[47,71,127,191,1531,8191,9343,131071,507901,524287],[],85070630916123467993736114885698527303,127,524288⟩), unpack 31 0x49424c12302f848824412109004802401210908480244122090048024003f0908480240120090848003e1220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a138 : G x138 [x131,x129,x128] := by decide +kernel
def c138 := ticket x138 [c131,c129,c128] a138
def x139 : Box := ⟨(66,⟨[191,1531,9343,524287,1048447,65011447,195591937,297793303],[],1461501642196204723168671370947790429812852274123,161,297793304⟩), unpack 54 0x248123091848424012309084802441210908480242120090048024012109004902421200908488240120091048c246120090048024812109004902421200900484240121090048c24012009004802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a139 : G x139 [] := by decide +kernel
def c139 := ticket x139 [] a139
def x140 : Box := ⟨(67,⟨[191,1531,9343,524287,1048447,37224163,65011447,195591937],[],182687705887997093731152508844680148664033833383,158,195591938⟩), unpack 31 0x48c03e1230918488242120090048824412109104882441210908480242120090048024012009004842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a140 : G x140 [x139] := by decide +kernel
def c140 := ticket x140 [c139] a140
def x141 : Box := ⟨(68,⟨[127,191,1531,9343,524287,770047,1048447,37224163,65011447],[],91343853411010911204493491412412187694952088871,157,65011448⟩), unpack 43 0x498244122090848824212009004802421200918484242120090848024012209104882421210900480242120091048424012000f848824412209084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a141 : G x141 [x140] := by decide +kernel
def c141 := ticket x141 [c140] a141
def x142 : Box := ⟨(65,⟨[127,191,1531,524287,770047,65011447,67108351,8588877823,21736750591],[],3138550867836697513522879037248242462323628930105438062611,192,21736750592⟩), unpack 44 0x910488246123090848024a124090048424012109004802481200900480240123091048024012009004882401200900484242121090048424012109004802441210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a142 : G x142 [] := by decide +kernel
def c142 := ticket x142 [] a142
def x143 : Box := ⟨(67,⟨[127,191,1531,524287,770047,1048447,42454591,65011447,67108351],[],748288838469149357082479681747960692705597802093779,170,67108352⟩), unpack 55 0x49424a12000f8488244123091048424212009004882421200900480240121090848024212109084802401250918488240122090848424012009004802461220900480240120091048024012009004842441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a143 : G x143 [x142] := by decide +kernel
def c143 := ticket x143 [c142] a143
def x144 : Box := ⟨(65,⟨[191,524287,770047,1048447,55220107,65011447,306151423,536866807],[],12259964333355340040147040999959221740879463419291114949,184,536866808⟩), unpack 41 0x122091048824412209104842401200908480240120090048c246121092848024212009084802421200900488244122090848424012109004802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a144 : G x144 [] := by decide +kernel
def c144 := ticket x144 [] a144
def x145 : Box := ⟨(69,⟨[71,191,1531,9343,524287,770047,1048447,8126431,33292033],[],5708990907889028889727285063800131753712351869,153,33292034⟩), unpack 53 0x123090848c244123091848c242120090848024012209104842401200908480242121090048424012009084842401210900484240123091048c2421200908484240120091048424012009084882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a145 : G x145 [] := by decide +kernel
def c145 := ticket x145 [] a145
def x146 : Box := ⟨(69,⟨[127,191,1531,131071,524287,770047,1048447,8126431,42454591],[],182687710236747149731965299068627019387778767707,158,42454592⟩), unpack 49 0x126092807c24012109104842401200900484240125091048424212109004842401230908480244121090048024212009084842421200910488244121090048024012109004842421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a146 : G x146 [x143] := by decide +kernel
def c146 := ticket x146 [c143] a146
def x147 : Box := ⟨(69,⟨[191,9343,131071,524287,770047,1048447,8126431,55220107],[],11417981951970267697953491726396454758509480021,154,55220108⟩), unpack 46 0x244121091849403e1230908480242120090848424012209084802401210900480248123091048424012009084802401220908480240121090048024612209084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a147 : G x147 [x144] := by decide +kernel
def c147 := ticket x147 [c144] a147
def x148 : Box := ⟨(69,⟨[71,127,191,1531,9343,131071,524287,770047,1048447,65011447],[],22835963966224234272678631224483294025682179397,155,65011448⟩), unpack 35 0x49424812209084842401210900488244122090848824212009004802421200908484240121090848024412109084842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a148 : G x148 [] := by decide +kernel
def c148 := ticket x148 [] a148
def x149 : Box := ⟨(70,⟨[71,127,191,1531,9343,131071,524287,770047,1048447,8126431],[],2854495539685612140655138499227820595231766781,152,8126432⟩), unpack 38 0x24c09f09301fc24412209084802401210900488244121090848024012109004842421200910484242121090048024212002f80fc03e1240900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a149 : G x149 [x148,x147,x146,x141,x145] := by decide +kernel
def c149 := ticket x149 [c148,c147,c146,c141,c145] a149
def x150 : Box := ⟨(68,⟨[191,1531,8191,770047,1048573,8126431,33292033,42454591],[],5708990774070468225016154770989372247642759441,153,42454592⟩), unpack 52 0x920490242122090848024412109004802421220908484242120090048424012009204842441220908484240120091048424212109004802441220908488242120090048024012109084802401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a150 : G x150 [] := by decide +kernel
def c150 := ticket x150 [] a150
def x151 : Box := ⟨(65,⟨[191,1531,1048573,65011447,195591937,297793303,612228103],[],182687704997065443452352367468380687859316152231,158,612228104⟩), unpack 41 0x124092048c242121090048424012009184882401210900484240120091048424012009084802441220908484242120090048424012209104842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a151 : G x151 [] := by decide +kernel
def c151 := ticket x151 [] a151
def x152 : Box := ⟨(66,⟨[191,1531,8191,9343,1048573,65011447,195591937,297793303],[],22835963161932943400172718034122567156624984801,155,297793304⟩), unpack 49 0x126090848024c12209104802401210900488242120091048424012009184802461210900484240120091048424012009104882401200908484240121090048003e12209084842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a152 : G x152 [x151] := by decide +kernel
def c152 := ticket x152 [c151] a152
def x153 : Box := ⟨(66,⟨[191,1531,8191,1048573,37224163,65011447,195591937,306151423],[],93536105119852386408669595108743357943989569448181,167,306151424⟩), unpack 48 0x92049424812209104882421200900484240120091048824212009084802401200900488244122091048424212009004842401210900480244120090848024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a153 : G x153 [] := by decide +kernel
def c153 := ticket x153 [] a153
def x154 : Box := ⟨(67,⟨[1531,8191,9343,770047,1048573,37224163,65011447,99356671],[],5846006560136121618002080725452792224910648752331,163,99356672⟩), unpack 40 0x92048424412209084842401200908480244122091848c242121090048c24212009084802421200900484240120090848024212109084802421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a154 : G x154 [] := by decide +kernel
def c154 := ticket x154 [] a154
def x155 : Box := ⟨(67,⟨[8191,9343,770047,1048573,37224163,65011447,148549867],[],5708990800411016082781480073226214932757975877,153,148549868⟩), unpack 30 0x2461240900488244120090048424012109084802421200918488242120090048424012009184882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a155 : G x155 [] := by decide +kernel
def c155 := ticket x155 [] a155
def x156 : Box := ⟨(67,⟨[191,1531,8191,9343,1048573,37224163,65011447,195591937],[],2854495404827110165730635937958678680617122421,152,195591938⟩), unpack 22 0x24803f00f84902461220908484240121090048424012009104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a156 : G x156 [x153,x152] := by decide +kernel
def c156 := ticket x156 [c153,c152] a156
def x157 : Box := ⟨(68,⟨[127,191,1531,8191,9343,770047,1048573,37224163,65011447],[],1427247709710623276497221531881924475908191477,151,65011448⟩), unpack 47 0x4a00be12509004802441210900484240121090048024812209004802441210908480242121090048424012109000fc03e123090848c244121090848024012109004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a157 : G x157 [x156,x155,x154] := by decide +kernel
def c157 := ticket x157 [c156,c155,c154] a157
def x158 : Box := ⟨(68,⟨[127,191,9343,770047,1048573,8126431,37224163,100323367],[],1427247717437940663560407599115803445253468767,151,100323368⟩), unpack 44 0x91848c2461220918488242121090048024412109084802401200910484242120090848024212209084802401200910484244121090048024012109004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a158 : G x158 [] := by decide +kernel
def c158 := ticket x158 [] a158
def x159 : Box := ⟨(68,⟨[1531,8191,9343,770047,1048573,8126431,37224163,99356671],[],730750831257355999725744711878541324777356028563,160,99356672⟩), unpack 38 0x246123092048024412209084802401210908480242120090048c24612109084802421210900484240121090048024412109004802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a159 : G x159 [] := by decide +kernel
def c159 := ticket x159 [] a159
def x160 : Box := ⟨(66,⟨[191,1531,8191,770047,1048573,42454591,65011447,67108351,4261412863],[],392318858496214202552990726383503970298685698805801186937,189,4261412864⟩), unpack 48 0x928480246123090848824612209004802421200900484240122090048024212009104842421210900480242120091048c2421200910484242120090048024212109004882441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a160 : G x160 [] := by decide +kernel
def c160 := ticket x160 [] a160
def x161 : Box := ⟨(67,⟨[127,191,1531,8191,770047,1048573,42454591,65011447,67108351],[],11692013102420487935770757129454181268784771054073,164,67108352⟩), unpack 55 0x49424612109084842401230900484240120090049024412309204802421210900480242120090848024012109004902441220900480240122091848424212009084802401200918480240120090048024001f0908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a161 : G x161 [x160] := by decide +kernel
def c161 := ticket x161 [c160] a161
def x162 : Box := ⟨(66,⟨[127,191,770047,1048573,42454591,67108351,100323367,260045791],[],374144419864361874039387475649429985547938972582763,169,260045792⟩), unpack 35 0x49024612209084842441200900484240121090048024212209104802401220910484242121090848424012009004842421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a162 : G x162 [] := by decide +kernel
def c162 := ticket x162 [] a162
def x163 : Box := ⟨(67,⟨[127,191,770047,1048573,8126431,42454591,67108351,100323367],[],11692013165722671236819878400297865105174200850283,164,100323368⟩), unpack 31 0x490246120090848024001f092048c24412109004802421200900488242120090048424012009184882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a163 : G x163 [x162] := by decide +kernel
def c163 := ticket x163 [c162] a163
def x164 : Box := ⟨(67,⟨[1531,8191,770047,1048573,8126431,42454591,67108351,99356671],[],5986310740269443752800661339166952832739694494211887,173,99356672⟩), unpack 25 0x122091048824412309104842421210908484240120090848024012009004842421200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a164 : G x164 [] := by decide +kernel
def c164 := ticket x164 [] a164
def x165 : Box := ⟨(68,⟨[127,191,1531,8191,770047,1048573,8126431,42454591,67108351],[],1461501660283242552598059994423250904448748784529,161,67108352⟩), unpack 48 0x9300fc2461230908480242121090048424012309104842401200908480240122090848024001f090848424412109004802441220918488242121090048424212009084802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a165 : G x165 [x163,x164] := by decide +kernel
def c165 := ticket x165 [c163,c164] a165
def x166 : Box := ⟨(66,⟨[191,8191,9343,770047,1048573,55220107,65011447,536866807],[],5846006572153992233539257939148458081440793890383,163,536866808⟩), unpack 55 0x49824a1240900480240121090048c244121090048024212009004882421200900484240120092048c244121090048424012109004802441210900480242120090048c244121090048024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a166 : G x166 [] := by decide +kernel
def c166 := ticket x166 [] a166
def x167 : Box := ⟨(66,⟨[191,8191,770047,1048573,55220107,65011447,67108351,306151423],[],23945242885930859840823456934605889236890805743879959,175,306151424⟩), unpack 36 0x93049424212009084802421210908480242121090848024012409004802401200918488242120090848024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a167 : G x167 [] := by decide +kernel
def c167 := ticket x167 [] a167
def x168 : Box := ⟨(65,⟨[71,770047,1048573,65011447,67108351,99356671,100323367,306151423],[],196159429344297384153113370216625922722381116591234603019,188,306151424⟩), unpack 34 0x2461230908484240120090048c244123090848024212009004802421200900490244122091848024012009004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a168 : G x168 [] := by decide +kernel
def c168 := ticket x168 [] a168
def x169 : Box := ⟨(65,⟨[71,191,1048573,65011447,67108351,100323367,195591937,306151423],[],95780971833833729726269783573312765906491493385669429,177,306151424⟩), unpack 46 0x24612509204802481210900488240120090048024412209084842401200900488240120091048424012009104842401200908480240124091048424012009104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a169 : G x169 [] := by decide +kernel
def c169 := ticket x169 [] a169
def x170 : Box := ⟨(67,⟨[71,127,191,9343,770047,1048573,65011447,67108351,100323367],[],1461501657659707404522011695251742647490798851893,161,100323368⟩), unpack 34 0x24c12300f84842481220908480240122090848024012109004802401230910484242120090048424012009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a170 : G x170 [x169] := by decide +kernel
def c170 := ticket x170 [c169] a170
def x171 : Box := ⟨(69,⟨[191,8191,9343,131071,770047,1048573,8126431,55220107],[],178405968019982656889930847525963188587526527,148,55220108⟩), unpack 54 0x24412109200fc03e125092048c24412109004802421200900488242120090048424012009184882421200900484240120091048424012009084802401240918488242120090048424012009104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a171 : G x171 [x166,x167] := by decide +kernel
def c171 := ticket x171 [c166,c167] a171
def x172 : Box := ⟨(69,⟨[71,127,191,1531,8191,9343,131071,770047,1048573,65011447],[],356811937013148108840955805017724544449935439,149,65011448⟩), unpack 49 0x126092848824c03f09204882421210908480240122090848424012009084802401220908480240122090848024012109004802401220908484240121090007c24012109004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a172 : G x172 [x170,x168] := by decide +kernel
def c172 := ticket x172 [c170,c168] a172
def x173 : Box := ⟨(69,⟨[127,191,1531,8191,131071,770047,1048573,8126431,42454591],[],2854495472776329798531040071734886158907435409,152,42454592⟩), unpack 47 0x49c24c03f09004842481230910484240120090848024012209084802401210900480244122090848024012309104842401200908480240120090848003e12109084802401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a173 : G x173 [x165,x161] := by decide +kernel
def c173 := ticket x173 [c165,c161] a173
def x174 : Box := ⟨(69,⟨[71,191,1531,8191,9343,770047,1048573,8126431,33292033],[],89202982945989688334746678299176478901670903,147,33292034⟩), unpack 30 0x24601f0918488248122090848024012209084802401210900480244121090048024212109004802441210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a174 : G x174 [x150] := by decide +kernel
def c174 := ticket x174 [c150] a174
def x175 : Box := ⟨(70,⟨[71,127,191,1531,8191,9343,131071,770047,1048573,8126431],[],44601492812699495817659885704835831257206647,146,8126432⟩), unpack 42 0x2520df09382fc13e1220910488242120090048024212003f84842421200910484242121090048024212002f80fc03e125090848424212009004842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a175 : G x175 [x172,x171,x173,x158,x159,x157,x174] := by decide +kernel
def c175 := ticket x175 [c172,c171,c173,c158,c159,c157,c174] a175
def x176 : Box := ⟨(68,⟨[127,1531,8191,9343,253951,524287,1163263,33554167,588315907],[],11692013114070223340421133991992323449988436617863,164,588315908⟩), unpack 45 0x123092848c2441220908480242120090048424412109004802421200918488240120090048424012309184802421200900480242121090048024012309184842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a176 : G x176 [] := by decide +kernel
def c176 := ticket x176 [] a176
def x177 : Box := ⟨(68,⟨[127,191,1531,253951,524287,770047,1163263,33554167,612228103],[],23384026229692886946149721304535943404148767983483,165,612228104⟩), unpack 44 0x920490242121090048c24412009084802421200908480240120092048c248122090848424012009104882401200908480240120090048024412009004802401210910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a177 : G x177 [] := by decide +kernel
def c177 := ticket x177 [] a177
def x178 : Box := ⟨(69,⟨[127,191,1531,8191,9343,524287,770047,1163263,4194271,32505727],[],46768052490819807832030320406279160434238636072293,166,32505728⟩), unpack 42 0x246126091049424212009084802401210900480244120090048c240120090048c24212009004842401210900480240124091048424212009004842401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a178 : G x178 [] := by decide +kernel
def c178 := ticket x178 [] a178
def x179 : Box := ⟨(66,⟨[127,191,1531,8191,9343,770047,16252861,16777183,67108351,148897663],[],1532495549197959139545688143223398830428355488165154671,181,148897664⟩), unpack 39 0x498242121090848424012309184842421200900480246121090848024012009084802461220908480242120090848424012009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a179 : G x179 [] := by decide +kernel
def c179 := ticket x179 [] a179
def x180 : Box := ⟨(66,⟨[1531,8191,9343,770047,1163263,16252861,16777183,67108351,99356671],[],49039857410113583253537604508398727298445874337231871313,186,99356672⟩), unpack 24 0x91848824212309084802401200908488240120091048424412209084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a180 : G x180 [] := by decide +kernel
def c180 := ticket x180 [] a180
def x181 : Box := ⟨(66,⟨[191,1531,8191,9343,1163263,16252861,16777183,67108351,195591937],[],23945242994610403907107641460485390544613829314486383,175,195591938⟩), unpack 24 0x92048c24412109004802421210900480246122091048424012009004842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a181 : G x181 [] := by decide +kernel
def c181 := ticket x181 [] a181
def x182 : Box := ⟨(67,⟨[127,191,1531,8191,9343,770047,1163263,16252861,16777183,67108351],[],11972621558517446593808096414182676552019356342949871,174,67108352⟩), unpack 42 0x25205f092048424012009084802401230918480240120091848824012009004802401230910480240122090848024012109000fc03e12209084802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a182 : G x182 [x181,x179,x180] := by decide +kernel
def c182 := ticket x182 [c181,c179,c180] a182
def x183 : Box := ⟨(70,⟨[127,191,1531,8191,9343,131071,524287,770047,1163263,8126431],[],365375463476474439902899662555755984682768345829,159,8126432⟩), unpack 53 0x122091849c03e1220910484240121090048424012109104842401210900488244122090848024212009084802441210900480242121090048424212109004802401200918484242120090848c2421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a183 : G x183 [x182] := by decide +kernel
def c183 := ticket x183 [c182] a183
def x184 : Box := ⟨(69,⟨[71,127,8191,9343,253951,524287,770047,1169683,33554167],[],713623851874434230951488661111633525462972563,150,33554168⟩), unpack 55 0x4942481250908484240120092048024212009004802441200900480244122090848024012009084802401230918488242120090048424012009084802401210908480246122091048424012009084802421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a184 : G x184 [] := by decide +kernel
def c184 := ticket x184 [] a184
def x185 : Box := ⟨(69,⟨[71,127,8191,9343,131071,524287,770047,1169683,16252861],[],178405977890504299634803765965665076098420209,148,16252862⟩), unpack 54 0x2481250910480240123091048424212009004842401210900484246122090848424012209184802421200900480242120090049024412209084842401200908484240122090848024012009084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a185 : G x185 [] := by decide +kernel
def c185 := ticket x185 [] a185
def x186 : Box := ⟨(70,⟨[71,127,8191,9343,253951,524287,770047,1169683,4194271],[],89202984142781286636832060176888082439272219,147,4194272⟩), unpack 32 0x92049424612109004842401200918488242120090048424012009084802441220908480240121090048424001f0908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a186 : G x186 [x184] := by decide +kernel
def c186 := ticket x186 [c184] a186
def x187 : Box := ⟨(67,⟨[127,8191,9343,131071,770047,1735807,3135487,16777183,65011447],[],1496577733227389802720646627269838950269208843897431,171,65011448⟩), unpack 44 0x918488246124092048c240121090048024412109004802421200900488246122090848024012109004802441210900480242120090048824212009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a187 : G x187 [] := by decide +kernel
def c187 := ticket x187 [] a187
def x188 : Box := ⟨(70,⟨[127,1531,8191,9343,131071,253951,524287,770047,3471613],[],178406009176447853305746470986332126273899249,148,3471614⟩), unpack 52 0x91848c2401210908484240120091048c2481240918488240120091048424212009004802441210900480242121090048024212009104882421210900480240121090048024012309084802421220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a188 : G x188 [] := by decide +kernel
def c188 := ticket x188 [] a188
def x189 : Box := ⟨(71,⟨[127,1531,8191,9343,131071,253951,524287,770047,1735807],[],89203030283197585359626163562405201591052411,147,1735808⟩), unpack 45 0x124091048c2461210908480244121090048024012409104882441210900480240122090848024003f0910484240120090048024212000f848424412109084882401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a189 : G x189 [x188,x187] := by decide +kernel
def c189 := ticket x189 [c188,c187] a189
def x190 : Box := ⟨(71,⟨[127,191,1531,8191,9343,131071,253951,524287,770047,1163263],[],11417984638682609928981279999263734358437757509,154,1163264⟩), unpack 42 0x24612803f84900be03f09104882421220900480240121090048424012209104842421200900480242121090048824412209084802401200900484240121090048003e120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a190 : G x190 [x183,x177,x176,x178] := by decide +kernel
def c190 := ticket x190 [c183,c177,c176,c178] a190
def x191 : Box := ⟨(71,⟨[71,127,191,1531,9343,131071,253951,524287,770047,1048447],[],89202996592071093538050477142721604106366301,147,1048448⟩), unpack 30 0x24c01f09184882421210900480242120090049424a1210900480242120090048024212009004802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a191 : G x191 [x149] := by decide +kernel
def c191 := ticket x191 [c149] a191
def x192 : Box := ⟨(65,⟨[47,71,1531,131071,2096893,32505727,99356671,306151423,2147477503,2147483647],[],1645504557524475938513535494740874082100204838882726414159991047,211,2147483648⟩), unpack 54 0x248126092048424012309104802401210908480240122091048824012009004842401210908480242121090048c248122090048024412009004802401220910484240120090048024012109004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a192 : G x192 [] := by decide +kernel
def c192 := ticket x192 [] a192
def x193 : Box := ⟨(66,⟨[71,1531,1048573,2096893,32505727,99356671,306151423,1577046271],[],95780971344418619520963411398424997082111435154990853,177,1577046272⟩), unpack 53 0x12309304882401200910480240123090848024212109004842421200908480242120090049424a1200910480244120090048824212109084802401210900480244121090048024612109004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a193 : G x193 [] := by decide +kernel
def c193 := ticket x193 [] a193
def x194 : Box := ⟨(68,⟨[47,71,191,9343,131071,1048573,2096893,32505727,99551743],[],1427247698901547590488191535592519108358465903,151,99551744⟩), unpack 50 0x24c1250908480248123091048024012309004802401200900480240123092048c2421200908480240120090048024012009184802401200900488242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a194 : G x194 [] := by decide +kernel
def c194 := ticket x194 [] a194
def x195 : Box := ⟨(68,⟨[47,71,1531,9343,131071,1048573,2096893,32505727,99356671],[],11417981590987196287666097709119403948231623531,154,99356672⟩), unpack 42 0x24c125090848424212001f848803e1210908484240122091048c244121090048024212109004802401200900488242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a195 : G x195 [x192,x193] := by decide +kernel
def c195 := ticket x195 [c192,c193] a195
def x196 : Box := ⟨(69,⟨[47,127,191,1531,9343,253951,1048573,2096893,37224163],[],87112287524651958668268703604969212461143,137,37224164⟩), unpack 54 0x24a122090848c246122090848824412109004802421200908480242121090048024412109084802401210900480244121091848824412109004802421200918488240120090048024012009104842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a196 : G x196 [] := by decide +kernel
def c196 := ticket x196 [] a196
def x197 : Box := ⟨(69,⟨[47,71,127,191,1531,9343,131071,1048573,2096893,32505727],[],2787593189918535216924855827044661969121877,142,32505728⟩), unpack 36 0x9480fc03e12309284882421200900488242120090048824212009004842401200900480244121091048424012009004802441200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a197 : G x197 [x194,x195] := by decide +kernel
def c197 := ticket x197 [c194,c195] a197
def x198 : Box := ⟨(65,⟨[47,71,127,191,9343,1048447,3135487,16252861,536866807,2147477503],[],11972621428621947260845339104219933761047137262799731,174,2147477504⟩), unpack 39 0x49024812409084842401220910480240121090048c244121090048424012009004842401210900488242120090048424012309084802421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a198 : G x198 [] := by decide +kernel
def c198 := ticket x198 [] a198
def x199 : Box := ⟨(65,⟨[47,71,191,9343,1048447,1048573,16252861,536866807,796413697],[],11692013104652325073143678814916945099455142282713,164,796413698⟩), unpack 27 0x4942461220900480242120090848024a1220900484242120090848024212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a199 : G x199 [] := by decide +kernel
def c199 := ticket x199 [] a199
def x200 : Box := ⟨(65,⟨[47,71,127,191,9343,1048447,1048573,3135487,16252861,536866807,2147483647],[],12554203487138703696594943130814372746484124850562137765287,194,2147483648⟩), unpack 26 0x24a123091848424012209084842401200908484240120090048c24212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a200 : G x200 [] := by decide +kernel
def c200 := ticket x200 [] a200
def x201 : Box := ⟨(66,⟨[47,71,127,191,9343,1048447,1048573,3135487,16252861,536866807],[],5846006559666576914611049017601377220864175852121,163,536866808⟩), unpack 45 0x12809104882421210900480246122090848424212209084802401200908484240121090017c24412109004842401230918480242120090848024012001f807c2421220900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a201 : G x201 [x200,x198,x199] := by decide +kernel
def c201 := ticket x201 [c200,c198,c199] a201
def x202 : Box := ⟨(66,⟨[47,71,127,191,1048447,1048573,3135487,16252861,67108351,306151423],[],23945242834782406766290500455145158202812378672138833,175,306151424⟩), unpack 35 0x49c24212009184802421210908480242121090048c24012009004902441200900484240120090048824412009004802481200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a202 : G x202 [] := by decide +kernel
def c202 := ticket x202 [] a202
def x203 : Box := ⟨(66,⟨[47,127,191,9343,131071,1048573,16252861,100335583,297758947],[],182687705617836086932266047628033571211143473227,158,297758948⟩), unpack 49 0x12209184902461230910484240120090848c244121090048024212009004802421210900480246122090848824212009004842401210908480240121090848024012109084802421200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a203 : G x203 [] := by decide +kernel
def c203 := ticket x203 [] a203
def x204 : Box := ⟨(66,⟨[47,71,127,191,131071,1048447,1048573,16252861,100335583,306151423],[],1496577684559093886867448184433254824847371302849137,171,306151424⟩), unpack 42 0x24e12409184882421210900484240121090048024412109004802421200900488242120090048c2441210900480242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a204 : G x204 [] := by decide +kernel
def c204 := ticket x204 [] a204
def x205 : Box := ⟨(67,⟨[47,71,127,191,9343,1048447,1048573,3135487,16252861,67108351],[],730750821319461991909317846784665159269490163153,160,67108352⟩), unpack 49 0x12a09184802481210900480240120090848007e1230908480244121090048024212000f848c24612109084802421210900480242120090048c242120090848024012209084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a205 : G x205 [x201,x202] := by decide +kernel
def c205 := ticket x205 [c201,c202] a205
def x206 : Box := ⟨(67,⟨[47,71,9343,131071,1048447,1048573,3135487,16252861,99356671],[],5846006598830056388607195380297617938895196045039,163,99356672⟩), unpack 41 0x122091048c246122091048424212109004802441210900480242122090848024012009084802401200928488242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a206 : G x206 [] := by decide +kernel
def c206 := ticket x206 [] a206
def x207 : Box := ⟨(64,⟨[47,191,1048447,1048573,33292033,42454591,100335583,2080366303],[],748288838792221078355260264867221547982265233258573,170,2080366304⟩), unpack 41 0x1230908488248122090848024012209084842401200908480240120091848c24212109004902441210900480244121090848024012109004802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a207 : G x207 [] := by decide +kernel
def c207 := ticket x207 [] a207
def x208 : Box := ⟨(68,⟨[47,71,127,191,9343,131071,1048447,1048573,3135487,16252861],[],1427247719157384790181272663009002368283663313,151,16252862⟩), unpack 35 0x4980fe05f09484902461210900484240120090848024212009000fc03e1210900488242120090048024012109004802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a208 : G x208 [x204,x203,x206,x205] := by decide +kernel
def c208 := ticket x208 [c204,c203,c206,c205] a208
def x209 : Box := ⟨(68,⟨[47,71,191,9343,1048447,1048573,3135487,8126431,33292033],[],1427247764102002824657076147294974331047008827,151,33292034⟩), unpack 28 0x91048824212300f848424612309104802401210910484240121090048424012009004842421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a209 : G x209 [x207] := by decide +kernel
def c209 := ticket x209 [c207] a209
def x210 : Box := ⟨(69,⟨[47,71,127,191,9343,131071,1048447,1048573,3135487,8126431],[],713623903486276393913514044581376172766984123,150,8126432⟩), unpack 49 0x1270910488242120090048824212009000fc03e122091048424212109004802401230918488242121091848824212009004842401200900484240120091048424012009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a210 : G x210 [x209,x208] := by decide +kernel
def c210 := ticket x210 [c209,c208] a210
def x211 : Box := ⟨(65,⟨[71,127,191,1048447,1048573,4605247,32505727,306151423,1073733343],[],23945242867158726658489407011397979038247326551749109,175,1073733344⟩), unpack 53 0x12709204902421200910480240122090048024012009004802481240908480244121090048024412209084842401200900480240121090048024812309004802401210900484240121090048c2401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a211 : G x211 [] := by decide +kernel
def c211 := ticket x211 [] a211
def x212 : Box := ⟨(66,⟨[71,127,191,1048447,1048573,4605247,32505727,33554167,306151423],[],748288840295614001256087965772912290115824579009021,170,306151424⟩), unpack 56 0x930494246122090848024212009084802401210900488246122090848024212009084842401200900488244121090848024012109004802461220908480242120090848024001f090848c24012009004842461200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a212 : G x212 [x211] := by decide +kernel
def c212 := ticket x212 [c211] a212
def x213 : Box := ⟨(66,⟨[127,191,9343,1048573,4605247,32505727,33554167,297758947],[],91343852566738729257760504812531755160662478991,157,297758948⟩), unpack 20 0x91848c2461220908480242120090048024612209004802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a213 : G x213 [] := by decide +kernel
def c213 := ticket x213 [] a213
def x214 : Box := ⟨(68,⟨[71,127,191,9343,1048447,1048573,4194271,4605247,32505727],[],2854495487368447607627670495772620588912037493,152,32505728⟩), unpack 46 0x24612701f807c2461220908480240121090048024812309104842401200908480240122090848024012109004802421220908480240123090848024212009004802421220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a214 : G x214 [x212,x213] := by decide +kernel
def c214 := ticket x214 [c212,c213] a214
def x215 : Box := ⟨(67,⟨[9343,1048447,1048573,4194271,8126431,9233407,27487573],[],22835963446103738222586464624189255700527270591,155,27487574⟩), unpack 48 0x91049024612309104842401200900480242121090848024012209204842401200908480240122090848024012309284842401200910480240120090048824212109004802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a215 : G x215 [] := by decide +kernel
def c215 := ticket x215 [] a215
def x216 : Box := ⟨(64,⟨[71,1048447,1048573,16252861,18420991,33554167,99356671,306151423],[],6129982173411641236316163337825819443934350064277138377,183,306151424⟩), unpack 38 0x24812409184802441200900484240123090048c240120090048824212009004842421200900484244121090848024012109104882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a216 : G x216 [] := by decide +kernel
def c216 := ticket x216 [] a216
def x217 : Box := ⟨(67,⟨[71,127,191,9343,1048447,1048573,4194271,16252861,18420991],[],5708991026338413059169783362500092372589134047,153,18420992⟩), unpack 54 0x244126092848c246122090048424012209004842401200908484242120090007c24812309084842401210900480242120090848024012309084802421200900484240121090848024412109004802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a217 : G x217 [x216] := by decide +kernel
def c217 := ticket x217 [c216] a217
def x218 : Box := ⟨(69,⟨[47,71,127,191,1531,9343,1048447,1048573,4194271,8126431],[],11150374389681261603615302615251036809720199,144,8126432⟩), unpack 49 0x12609180fc244121092048c24412109084802421200908480240122090848024012109004802401200910480242120092007c2441210900480244120090048024412109084842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a218 : G x218 [x217,x215] := by decide +kernel
def c218 := ticket x218 [c217,c215] a218
def x219 : Box := ⟨(70,⟨[47,71,127,191,1531,9343,131071,253951,1048573,2096893],[],21778072466215013030574091209644963538901,135,2096894⟩), unpack 54 0x252124091848c242120090848024012309104842401200908480240120090048024003f091048424012000f8490244121091048424012009104842401200900480240121090848424012409084842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a219 : G x219 [x196,x197] := by decide +kernel
def c219 := ticket x219 [c196,c197] a219
def x220 : Box := ⟨(70,⟨[47,71,127,191,1531,9343,253951,1048447,1048573,4194271],[],348449242556042876079266496503276290522279,139,4194272⟩), unpack 25 0x12509180fc24412109184882421200900484240120090048003e12309084842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a220 : G x220 [x218,x214] := by decide +kernel
def c220 := ticket x220 [c218,c214] a220
def x221 : Box := ⟨(66,⟨[127,1531,9343,524287,1163263,65011447,1577046271,25632420031],[],748288838362543103780213631333284370811983292902509,170,25632420032⟩), unpack 51 0x490244121090848024012409184882441210900480242120090848424012109104802401230910484242121090048424212009104882421200900480242121090848024212009004842421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a221 : G x221 [] := by decide +kernel
def c221 := ticket x221 [] a221
def x222 : Box := ⟨(64,⟨[47,191,1531,9343,524287,1163263,2096893,4261412863,68718952447,266286886783],[],3291009114659190213180120860768974994047414804295550490533479423,212,266286886784⟩), unpack 24 0x93849424212009004802401200910484240120091048024012309004842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a222 : G x222 [] := by decide +kernel
def c222 := ticket x222 [] a222
def x223 : Box := ⟨(65,⟨[47,191,9343,131071,524287,1163263,2096893,2080366303,4261412863,51371835391],[],1645504557327688715944630177615153426073935435849016697192689939,211,51371835392⟩), unpack 40 0x9384a824212009004842401210900488240120090848024012109004802401240900484240120090048c240121090048024212009104842401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a223 : G x223 [] := by decide +kernel
def c223 := ticket x223 [] a223
def x224 : Box := ⟨(65,⟨[47,191,1531,9343,131071,524287,2096893,2080366303,37820006647],[],374144419164231530443248249703956681693385750970537,169,37820006648⟩), unpack 49 0x12609204842401210900490240120090048024012709284842401200910480240120090048c242120090848024012109004802441200900480240121090048824412109004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a224 : G x224 [] := by decide +kernel
def c224 := ticket x224 [] a224
def x225 : Box := ⟨(66,⟨[47,191,1531,9343,131071,524287,1163263,2096893,2080366303,4261412863],[],49039857308856248104597310822773828569966951373797851999,186,4261412864⟩), unpack 54 0x24c03f094048c2401220900480240124091848c2421200918484242121090048024012009084802441200900484240121090048003e12209004802421200900480240120091848424212009104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a225 : G x225 [x222,x223] := by decide +kernel
def c225 := ticket x225 [c222,c223] a225
def x226 : Box := ⟨(66,⟨[47,191,1531,9343,131071,524287,2096893,2080366303,4727500831],[],46768052396765536867962304005005711142795390236801,166,4727500832⟩), unpack 53 0x1260918480244121090848024212009004842421200910484240122090048003e12309184942421210900488242120090848024212009004802441200900484240123091048424212009004842401200900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a226 : G x226 [x224] := by decide +kernel
def c226 := ticket x226 [c224] a226
def x227 : Box := ⟨(63,⟨[47,191,9343,131071,524287,1163263,2147483647,4261412863,266286886903,410923927423],[],1725436586701432011180072912710368843485937451300943997749948484720793,231,410923927424⟩), unpack 38 0x248125090848024412009084802441200900484240120091848824212009004882461200900480240121090048824412309084802401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a227 : G x227 [] := by decide +kernel
def c227 := ticket x227 [] a227
def x228 : Box := ⟨(63,⟨[47,1531,9343,131071,1163263,2096893,2147483647,4261412863,266286886903,410168594431],[],55213970774445576921355239081996160886405192684319079063720721331978679,236,410168594432⟩), unpack 32 0x93048c2421200908484242120090048c24012109004802481210908480242121090848024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a228 : G x228 [] := by decide +kernel
def c228 := ticket x228 [] a228
def x229 : Box := ⟨(63,⟨[47,191,131071,524287,1163263,2096893,2147483647,4261412863,266286886903,468717830143],[],441711766195699135203787595777983865028160619123006058571963023626012363,239,468717830144⟩), unpack 20 0x9284842401230910484240120090848024012309084842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a229 : G x229 [] := by decide +kernel
def c229 := ticket x229 [] a229
def x230 : Box := ⟨(64,⟨[47,191,1531,9343,131071,524287,1163263,2096893,2147483647,4261412863,266286886903],[],13479973333637741647740950708300479471689587052504939001597065090953,224,266286886904⟩), unpack 45 0x12a02f80fc248122090848024012309084802421210900480242120090007c2421200918488244121090048024012209084802401200910488240120090048c2421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a230 : G x230 [x229,x227,x228] := by decide +kernel
def c230 := ticket x230 [c229,c227,c228] a230
def x231 : Box := ⟨(64,⟨[47,191,9343,131071,524287,2096893,2147483647,4261412863,33285860863,227962323583],[],215679573338067698891655208038770940701499126681201607769328218619443,228,227962323584⟩), unpack 37 0x126094048824212009084802441210900480240120090848024412109004802421200900488244120090048024412109004802421200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a231 : G x231 [] := by decide +kernel
def c231 := ticket x231 [] a231
def x232 : Box := ⟨(65,⟨[47,191,1531,9343,131071,524287,1163263,2096893,2147483647,4261412863,33285860863],[],1684996666711045455284536984002637525065600327841035998997737110913,221,33285860864⟩), unpack 32 0x9480fc2481220900484240120090048003e12309084842401220908480240120091048424212009004842401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a232 : G x232 [x230,x231] := by decide +kernel
def c232 := ticket x232 [c230,c231] a232
def x233 : Box := ⟨(62,⟨[191,1531,9343,131071,524287,2147483647,37820006647,266286886903,1614708260863],[],1684996666698104704644045949535125315673763225010689643414386244267,221,1614708260864⟩), unpack 34 0x24a12709084882401200908484242120092048824012009004842401220908480240123090048024012009004802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a233 : G x233 [] := by decide +kernel
def c233 := ticket x233 [] a233
def x234 : Box := ⟨(62,⟨[191,9343,131071,524287,2096893,2147483647,37820006647,266286886903,1207238131711],[],1725436586698498549425625235596678209816937357293845342090280209064397,231,1207238131712⟩), unpack 20 0x92848c2461210908480240120090048024412209084802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a234 : G x234 [] := by decide +kernel
def c234 := ticket x234 [] a234
def x235 : Box := ⟨(63,⟨[47,191,1531,9343,131071,524287,2096893,2147483647,37820006647,266286886903],[],102844034832711684249278991318236295103017546751551168110376239,207,266286886904⟩), unpack 45 0x128092848c24612009004802421200908480240121090048024003f00f8484244121090848024012609204802441200900480242120090048424012009004802461200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a235 : G x235 [x233,x234] := by decide +kernel
def c235 := ticket x235 [c233,c234] a235
def x236 : Box := ⟨(63,⟨[47,191,9343,131071,524287,2096893,2147483647,4727500831,33285860863,102743670781],[],107839786668853057342129277461815651167403331402852032591883884946937,227,102743670782⟩), unpack 47 0x498246123091848824012009104802401200910480240121090048824212109004802401210908484240124090848c2441210900480242121090048024212009084842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a236 : G x236 [] := by decide +kernel
def c236 := ticket x236 [] a236
def x237 : Box := ⟨(64,⟨[47,191,1531,9343,131071,524287,2096893,2147483647,33285860863,37820006647],[],12855504354137237427193330565787684987421313601520292775417719,204,37820006648⟩), unpack 37 0x129091048024001f09284802401220908480240120090048824212009004882441200900480246121090048824012009004802421210900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a237 : G x237 [x235] := by decide +kernel
def c237 := ticket x237 [c235] a237
def x238 : Box := ⟨(65,⟨[47,191,1531,9343,131071,524287,2096893,2147483647,4727500831,33285860863],[],1606938044309643778394991466311758444562192056938344381014687,201,33285860864⟩), unpack 55 0x49824412309104842421210900480244121090048024012109000fc24801f0910488240120090848024412109084842401200910480240123090848024612309084802421210900480242120090048c2421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a238 : G x238 [x236,x237] := by decide +kernel
def c238 := ticket x238 [c236,c237] a238
def x239 : Box := ⟨(65,⟨[47,191,1531,9343,131071,524287,2096893,65011447,2147483647,37820006647],[],25108406942428618350509733933306386296434132152600521227311,195,37820006648⟩), unpack 32 0x9204902481220910484240120090048424012009004902421200908484240121090048024212009004882401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a239 : G x239 [] := by decide +kernel
def c239 := ticket x239 [] a239
def x240 : Box := ⟨(66,⟨[47,191,1531,9343,131071,524287,1163263,2096893,65011447,2147483647,4261412863],[],3291009114768881737929457319771988777150031050907001932387829897,212,4261412864⟩), unpack 47 0x49c24812309004842401200908480242121090048424001f09084802481250910484240120091048024012009004802481220900480242120090048024212009004882401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a240 : G x240 [x232] := by decide +kernel
def c240 := ticket x240 [c232] a240
def x241 : Box := ⟨(66,⟨[47,191,1531,9343,131071,524287,2096893,65011447,2147483647,4727500831],[],3138550867886563817245555875517845986961319321953814116503,192,4727500832⟩), unpack 43 0x49c2461210900484240120091848424012309104842421210900480244121090048424012009000fc2461200910484242120090048003e12209104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a241 : G x241 [x239,x238] := by decide +kernel
def c241 := ticket x241 [c239,c238] a241
def x242 : Box := ⟨(66,⟨[47,127,1531,9343,131071,524287,1163263,65011447,2147483647,6408105007],[],1569275434030338845209901167819559878134524716598061966157,191,6408105008⟩), unpack 32 0x93048424012309104802421200910484240120090048c2401220910484242120090048024012109084802421210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a242 : G x242 [] := by decide +kernel
def c242 := ticket x242 [] a242
def x243 : Box := ⟨(66,⟨[47,191,1531,9343,524287,1163263,2096893,65011447,2147483647,8522760703],[],50216813890915213023612937462605592808130756117121417890167,196,8522760704⟩), unpack 25 0x12509184802441210908480240121090048c242120090848024012109084802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a243 : G x243 [] := by decide +kernel
def c243 := ticket x243 [] a243
def x244 : Box := ⟨(66,⟨[47,191,9343,131071,524287,2096893,65011447,3210739711,4727500831],[],3064991082393114267839888603444579897286715913850683669,182,4727500832⟩), unpack 45 0x12409204882401200920480246121090848424012109004802441210900480240122091048424012009084802421200910488244120090048424012109084802421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a244 : G x244 [] := by decide +kernel
def c244 := ticket x244 [] a244
def x245 : Box := ⟨(67,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,65011447,2147483647],[],98079714642201750146883404573569612069304429530743931913,187,2147483648⟩), unpack 53 0x12b03f817c07e01f092048824412209084882401200900484240121090848024412109084802401200908480246122090848024012209084802401200910480240122090848424012009104842421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a245 : G x245 [x243,x242,x241,x240] := by decide +kernel
def c245 := ticket x245 [c243,c242,c241,c240] a245
def x246 : Box := ⟨(67,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,2080366303],[],1461501637708071917762890198159209955992898786271,161,2080366304⟩), unpack 46 0x25403f00f84902441210908480242120090848024012009284882401210908480244120090048024212009004882421220908484240120090848024412109004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a246 : G x246 [x226,x225] := by decide +kernel
def c246 := ticket x246 [c226,c225] a246
def x247 : Box := ⟨(67,⟨[47,127,191,9343,131071,524287,1163263,2096893,65011447,3210739711],[],95780971345045202570347154051428139838288798555665099,177,3210739712⟩), unpack 44 0x930494246122090048824212109004802441210900480242120091048824212009004842401210908480242121090048003e123090848424012109084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a247 : G x247 [x244] := by decide +kernel
def c247 := ticket x247 [c244] a247
def x248 : Box := ⟨(67,⟨[47,127,191,1531,9343,524287,1163263,2096893,8126431,67108351,2147483647],[],6277101740117884216503149980299288577854854183683132411169,193,2147483648⟩), unpack 44 0x9304942481220910488242120090048024012109004802401230910488244122090048424012009004842401210908480240122090048024212009004802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a248 : G x248 [] := by decide +kernel
def c248 := ticket x248 [] a248
def x249 : Box := ⟨(64,⟨[127,191,1531,524287,2096893,148897663,260045791,306151423,1577046271,2147483647],[],421249167176798461684858281322133672963999622464464255083333119407,219,2147483648⟩), unpack 49 0x124092048c24412209184842401200900484240123091848824212009004842401200908484240120090848424012009104842401200908480240123091048424012009084802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a249 : G x249 [] := by decide +kernel
def c249 := ticket x249 [] a249
def x250 : Box := ⟨(67,⟨[47,127,191,1531,9343,131071,524287,2096893,148897663,260045791],[],23384026327290031977042801796290187494089025134687,165,260045792⟩), unpack 55 0x490246123091048c246122090848024212009084842401200908484242120090048024412209084842421200900484240120091807c24412209104842401200900484240121090048424212109004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a250 : G x250 [x249] := by decide +kernel
def c250 := ticket x250 [c249] a250
def x251 : Box := ⟨(68,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,65011447],[],45671926200331038025773336458645271383202495479,156,65011448⟩), unpack 52 0x95049c244120090048c2421200920484242120090848024212009004800fe12209104842421200900480244121091048824012109004802421220900480242120090017c07e01f09004842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a251 : G x251 [x247,x245,x246,x221] := by decide +kernel
def c251 := ticket x251 [c247,c245,c246,c221] a251
def x252 : Box := ⟨(68,⟨[47,127,191,1531,9343,131071,524287,2096893,8126431,148897663],[],730750825537898676657419588245626573697466115167,160,148897664⟩), unpack 34 0x248121091048c2441210918480240120091048824212109004802421200908480240122090848024001f09104882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a252 : G x252 [x250] := by decide +kernel
def c252 := ticket x252 [c250] a252
def x253 : Box := ⟨(68,⟨[47,1531,9343,131071,524287,1163263,2096893,8126431,99356671],[],23384026338906030308760062242188032433244686357601,165,99356672⟩), unpack 29 0x1230910488244122091048424212209084842401200900480242120090848424012109004882421210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a253 : G x253 [] := by decide +kernel
def c253 := ticket x253 [] a253
def x254 : Box := ⟨(68,⟨[47,127,191,1531,9343,524287,1163263,2096893,8126431,67108351],[],2923003278226073596034768771535743656284454204127,162,67108352⟩), unpack 16 0x9304882441220900480240121090007c2441200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a254 : G x254 [x248] := by decide +kernel
def c254 := ticket x254 [c248] a254
def x255 : Box := ⟨(67,⟨[127,191,9343,253951,1163263,2096893,16777183,18420991,67108351],[],748288846083633758720824134980630536111790334119389,170,67108352⟩), unpack 55 0x4982421200928490240122090048024212109004802441220908484240120090048824812009004842401200908480242122090848024012009184882441210908480240121090048424212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a255 : G x255 [] := by decide +kernel
def c255 := ticket x255 [] a255
def x256 : Box := ⟨(69,⟨[47,127,191,1531,9343,131071,253951,1163263,2096893,16777183],[],5708991225094777879327228799311894127129482463,153,16777184⟩), unpack 52 0x92848c03e122091048424212009004802421200918488244122091048424412109004802401200908480242120090848424212009084802481210908480248121090848024212109004842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a256 : G x256 [x255] := by decide +kernel
def c256 := ticket x256 [c255] a256
def x257 : Box := ⟨(69,⟨[47,127,191,1531,9343,131071,524287,1163263,2096893,8126431],[],5708990862856542135953738122010499956597945567,153,8126432⟩), unpack 42 0x25207f02f80fc246122091048424412109004802401200910484240120090048c24412109004802441220908484240120090048424001f09084802441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a257 : G x257 [x252,x253,x254,x251] := by decide +kernel
def c257 := ticket x257 [c252,c253,c254,c251] a257
def x258 : Box := ⟨(69,⟨[47,127,191,9343,253951,524287,1048447,1163263,3135487,4194271],[],5846006892611334083580059789743620993474085224881,163,4194272⟩), unpack 41 0x1230918488244121090848424012109004842401220910480240120090848024612209104882421210900480242121090048424012209104802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a258 : G x258 [] := by decide +kernel
def c258 := ticket x258 [] a258
def x259 : Box := ⟨(64,⟨[191,524287,1048447,4605247,33554167,260045791,306151423,4727500831],[],1569275434359290349636808947404264400423691886433849350281,191,4727500832⟩), unpack 15 0x488246123090848024212109004802421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a259 : G x259 [] := by decide +kernel
def c259 := ticket x259 [] a259
def x260 : Box := ⟨(66,⟨[127,191,9343,524287,1048447,1163263,4605247,33554167,260045791],[],1496577682320643469127934520224804348975657100226391,171,260045792⟩), unpack 54 0x246127090848c24212009084842421200900484244121090048024412309104882421200900480242120090048424012309184842401210900480242120090007c244122091048424012009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a260 : G x260 [x259] := by decide +kernel
def c260 := ticket x260 [c259] a260
def x261 : Box := ⟨(66,⟨[127,191,9343,524287,1048447,4605247,8126431,33554167,148897663],[],5986310712098596382157657156628083316966797101743831,173,148897664⟩), unpack 51 0x49824a121091048424012009084842441200908480246121090048424012009184882421200900480240121090048424012609084802441210900480244121090048024212109004842421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a261 : G x261 [] := by decide +kernel
def c261 := ticket x261 [] a261
def x262 : Box := ⟨(70,⟨[47,127,191,1531,9343,253951,524287,1048447,1163263,4194271],[],2854496463416353657967987600681324381510376053,152,4194272⟩), unpack 47 0x48824612309180fc03e1230910484240120090848024012209104842441210900480240121090048424212009104842421200900480246123091048424212009084802401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a262 : G x262 [x260,x261] := by decide +kernel
def c262 := ticket x262 [c260,c261] a262
def x263 : Box := ⟨(70,⟨[127,191,1531,131071,253951,524287,1048447,1163263,1756483],[],356811939858346932287824115617813838864917519,149,1756484⟩), unpack 41 0x1250928488248124090848024212009104842401200908480240121090048424012309004802401200900484242120090848024212009184842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a263 : G x263 [] := by decide +kernel
def c263 := ticket x263 [] a263
def x264 : Box := ⟨(66,⟨[71,127,524287,1169683,2096893,65011447,306151423,1577046271],[],93536104934779127273523130506703394278809388248007,167,1577046272⟩), unpack 22 0x24612209104842461220908484240120090848424012109004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a264 : G x264 [] := by decide +kernel
def c264 := ticket x264 [] a264
def x265 : Box := ⟨(67,⟨[47,71,127,131071,524287,1169683,2096893,65011447,306151423],[],365375410133164345544299924486029026475747451529,159,306151424⟩), unpack 36 0x930484244121090848024012209104802421210910480242120092048824212009004802421200900488244120090048424001f0908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a265 : G x265 [x264] := by decide +kernel
def c265 := ticket x265 [c264] a265
def x266 : Box := ⟨(67,⟨[71,131071,524287,1169683,2096893,65011447,223073467],[],44601490440514638348431898302241538420007389,146,223073468⟩), unpack 16 0x910484248121090048424212009104882401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a266 : G x266 [] := by decide +kernel
def c266 := ticket x266 [] a266
def x267 : Box := ⟨(66,⟨[47,71,127,9343,524287,1169683,2096893,260045791,536866807],[],182687704708304717655603129385928012334188686889,158,536866808⟩), unpack 46 0x248126091048024012209004802461200910484240120090848024c1210900498240122090848024012009084842401210900480240121090048024012109084802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a267 : G x267 [] := by decide +kernel
def c267 := ticket x267 [] a267
def x268 : Box := ⟨(67,⟨[47,71,127,9343,524287,1169683,2096893,67108351,260045791],[],22835963131073710815927034810198782716799743777,155,260045792⟩), unpack 27 0x4902441230910480240123090848824412009004802421200908480242120090007c2421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a268 : G x268 [x267] := by decide +kernel
def c268 := ticket x268 [c267] a268
def x269 : Box := ⟨(67,⟨[47,71,127,524287,1169683,2096893,8126431,67108351,306151423],[],23384026259761615430236287864387759827195473487777,165,306151424⟩), unpack 27 0x494244121090848024012409084842401220908480244121090048424012109004802441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a269 : G x269 [] := by decide +kernel
def c269 := ticket x269 [] a269
def x270 : Box := ⟨(68,⟨[47,71,127,9343,131071,524287,1169683,2096893,65011447],[],11150372660113862937754152442639370630535689,144,65011448⟩), unpack 54 0x25012309184842421200900480242120091048024003f00f848c244121090848024012109004802481220908480240122090848024012109004802481230910484240120090848024012209084802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a270 : G x270 [x265,x266] := by decide +kernel
def c270 := ticket x270 [c265,c266] a270
def x271 : Box := ⟨(69,⟨[47,71,127,9343,131071,524287,1169683,2096893,8126431],[],1393796603953481596973474760353977405124897,141,8126432⟩), unpack 54 0x24c05f094048c2441200910480240121090048024212001f807c244121090048024412109004802461220908480240121090048024412109004802441240910480240120090048024412009004802441220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a271 : G x271 [x269,x268,x270] := by decide +kernel
def c271 := ticket x271 [c269,c268,c270] a271
def x272 : Box := ⟨(70,⟨[47,71,127,9343,131071,253951,524287,1169683,2096893],[],43556149233358482343972512517075812987137,136,2096894⟩), unpack 43 0x49c03e12209184802441220908484240120090048024212009104842401210900490248121090048424012109084842401200908480240121090048c2421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a272 : G x272 [x271] := by decide +kernel
def c272 := ticket x272 [c271] a272
def x273 : Box := ⟨(70,⟨[71,127,131071,253951,524287,1048447,1169683,1756483],[],87112290415504001266215757443194434937329,137,1756484⟩), unpack 33 0x12409084942461210900488244120090048024012209084802401220908480240122091048424012009004882421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a273 : G x273 [] := by decide +kernel
def c273 := ticket x273 [] a273
def x274 : Box := ⟨(67,⟨[127,191,9343,131071,1708543,2096893,3135487,16777183,32505727],[],46768052592617497099177465206996571900854206103901,166,32505728⟩), unpack 27 0x498248122090048424012109004882421200908480240122090848024012209084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a274 : G x274 [] := by decide +kernel
def c274 := ticket x274 [] a274
def x275 : Box := ⟨(63,⟨[1531,524287,33554167,65011447,306151423,532610821,1305326851],[],95780971396296400727704646347358198046861872266797893,177,1305326852⟩), unpack 34 0x246123090048824612109084802421200900484240120091048c2481220900480244120091048024012109004802421210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a275 : G x275 [] := by decide +kernel
def c275 := ticket x275 [] a275
def x276 : Box := ⟨(64,⟨[191,1531,524287,1708543,33554167,65011447,306151423,532610821],[],23945242867418350766160945080101316167000144740921559,175,532610822⟩), unpack 27 0x4902481220900484242121090848424212009084882421200900484242120090007c2441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a276 : G x276 [x275] := by decide +kernel
def c276 := ticket x276 [c275] a276
def x277 : Box := ⟨(66,⟨[127,191,1531,9343,524287,1708543,2096893,33554167,65011447],[],365375411843724221501187813354245039713736876929,159,65011448⟩), unpack 53 0x125090848024c01f092048824412209104842401200900480242121090048824212109004802421210900480244121090048024412109004802421200900488246122090848024012109004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a277 : G x277 [x276] := by decide +kernel
def c277 := ticket x277 [c276] a277
def x278 : Box := ⟨(69,⟨[127,191,9343,131071,253951,524287,1708543,2096893,3135487],[],11417982621821215367139475177956473012834224957,154,3135488⟩), unpack 46 0x24612500f8488244121090848024212009004882441220908480240121090048c2461220910484240120090048c2421200908480240120090848024012109004802441210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a278 : G x278 [x274] := by decide +kernel
def c278 := ticket x278 [c274] a278
def x279 : Box := ⟨(69,⟨[127,1531,253951,524287,1048447,1735807,1756483,4194271],[],89202988990253532363627598922197510082040401,147,4194272⟩), unpack 49 0x123091848c24412209084842421200900480242122090048024012509084882421200900484244121090048024612209084842441210900480240121091048024012009084802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a279 : G x279 [] := by decide +kernel
def c279 := ticket x279 [] a279
def x280 : Box := ⟨(68,⟨[47,127,1531,9343,131071,253951,2096893,3471613,16777183],[],89202987490622017899905339633191685109588643,147,16777184⟩), unpack 42 0x2481210920490242120091048824212009084802401220910484240120090848024012309104842401200908480240122090848024012109004882421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a280 : G x280 [] := by decide +kernel
def c280 := ticket x280 [] a280
def x281 : Box := ⟨(67,⟨[127,9343,524287,1735807,2096893,4194271,8126431,18420991],[],365375411877217823970365923897433428119967681859,159,18420992⟩), unpack 52 0x928494242121090048424212009104882441210908480240121090048824412109004802421200908480240126090848024412109004802461210900484240120090848024212009004842421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a281 : G x281 [] := by decide +kernel
def c281 := ticket x281 [] a281
def x282 : Box := ⟨(68,⟨[47,127,1531,9343,524287,1735807,2096893,4194271,8126431],[],1427247780124802349636652055575490872734724993,151,8126432⟩), unpack 45 0x124092848c24412009004842401200918488242121090048024212009004882441210900480242120090848024001f091048c244123091048424012009084802401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a282 : G x282 [x281] := by decide +kernel
def c282 := ticket x282 [c281] a282
def x283 : Box := ⟨(65,⟨[127,9343,1735807,2096893,4605247,16777183,67108351,260045791],[],1496577682875448900397836873525895386158843795979907,171,260045792⟩), unpack 33 0x12609204842401230908484240122091048024012009084802421200908480244120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a283 : G x283 [] := by decide +kernel
def c283 := ticket x283 [] a283
def x284 : Box := ⟨(67,⟨[127,9343,131071,1735807,2096893,4605247,8126431,16777183],[],91343854426966503167183795325199907476751133827,157,16777184⟩), unpack 46 0x2441230928488242120090048824212009004882421200900484240120090048024a01f09284882421200900488242120090048c242120090848024012109004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a284 : G x284 [x283] := by decide +kernel
def c284 := ticket x284 [c283] a284
def x285 : Box := ⟨(69,⟨[47,127,9343,131071,253951,524287,1735807,2096893,3135487],[],2854495681696967232820086770238249271521063181,152,3135488⟩), unpack 49 0x123091848c24c12309004802401220910480240121090048824412109084842401200908480244121090048024212009004802441200900488244122090848024012009004842421200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a285 : G x285 [] := by decide +kernel
def c285 := ticket x285 [] a285
def x286 : Box := ⟨(69,⟨[47,127,1531,9343,253951,524287,1735807,2096893,4194271],[],44601498617347970036609850765416144260851553,146,4194272⟩), unpack 38 0x24601f091048824212409184882441210900480242120091048824212009004842401220910484240120090048424012109004802401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a286 : G x286 [x282] := by decide +kernel
def c286 := ticket x286 [c282] a286
def x287 : Box := ⟨(69,⟨[47,127,1531,9343,131071,253951,524287,2096893,3471613],[],2787593525235776822526622663665716050844227,142,3471614⟩), unpack 37 0x124092048824412109004802401210908480246123091048424412109004802401210900480242120090048424212000f84882441200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a287 : G x287 [x280] := by decide +kernel
def c287 := ticket x287 [c280] a287
def x288 : Box := ⟨(70,⟨[47,127,1531,9343,131071,253951,524287,1735807,2096893],[],1393797164101798806197427335924135432453953,141,2096894⟩), unpack 47 0x4940fe05f01f8488248121092049424212009084802481200910480242120090048024212009004882421200900484242120091048424012000f848024012109004882441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a288 : G x288 [x284,x286,x287,x285] := by decide +kernel
def c288 := ticket x288 [c284,c286,c287,c285] a288
def x289 : Box := ⟨(70,⟨[47,127,1531,9343,131071,253951,524287,1048447,3471613],[],1393797427314066336359351646389362259476033,141,3471614⟩), unpack 31 0x48c244123091048c244121090048024212009004802441210900480240122091048424212009004842401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a289 : G x289 [] := by decide +kernel
def c289 := ticket x289 [] a289
def x290 : Box := ⟨(70,⟨[47,127,9343,131071,253951,524287,1048447,1735807,3135487],[],1427248521497348793833791955047769120302487599,151,3135488⟩), unpack 29 0x1230910488242122090048024212209004802441220910484242120090848024012109004842441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a290 : G x290 [] := by decide +kernel
def c290 := ticket x290 [] a290
def x291 : Box := ⟨(66,⟨[71,127,191,1756483,2096893,3135487,16777183,32505727,67108351],[],187072210571244973603059534080184272436511484538017,168,67108352⟩), unpack 52 0x940488244123091048424212009004802401210900480248121090048824212009084802421200900488244121090848024012009204882421210900480242120090848024012209084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a291 : G x291 [] := by decide +kernel
def c291 := ticket x291 [] a291
def x292 : Box := ⟨(65,⟨[127,191,1531,2096893,4194271,16777183,260045791,498841171],[],182687705137054798107495547858667360371851023491,158,498841172⟩), unpack 31 0x4882461230920484240121090848424012209104882441200900484240121090048024012109004802421210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a292 : G x292 [] := by decide +kernel
def c292 := ticket x292 [] a292
def x293 : Box := ⟨(67,⟨[71,127,191,1531,1756483,2096893,4194271,8126431,16777183],[],1427247704732814722408119113666532877800255973,151,16777184⟩), unpack 37 0x126091048424012009384882421210910484240120091048024001f09104842421200900488242121090048024212009084802401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a293 : G x293 [x292] := by decide +kernel
def c293 := ticket x293 [c292] a293
def x294 : Box := ⟨(69,⟨[71,127,191,1531,253951,524287,1756483,2096893,4194271],[],1393796841244051154558113492091980115612837,141,4194272⟩), unpack 51 0x48c24a1260910484240120091048424012009104842401200908484240120090007c248121090848c2441210900480242120090048c2401200900480240121090048024612009084802401220908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a294 : G x294 [x293] := by decide +kernel
def c294 := ticket x294 [c293] a294
def x295 : Box := ⟨(69,⟨[71,127,191,131071,253951,524287,1756483,2096893,3135487],[],89202990657953511142208046743547889870862849,147,3135488⟩), unpack 49 0x125090848024a12300f848424212209104842401210900480248120090848024012009084802441220910488242121090048424012009004842421200910484240120090048c2401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a295 : G x295 [x291] := by decide +kernel
def c295 := ticket x295 [c291] a295
def x296 : Box := ⟨(70,⟨[47,71,127,191,9343,131071,253951,524287,2096893,3135487],[],22300760360738591700732395186331716815923163,145,3135488⟩), unpack 54 0x246122091848c242120091848c24412109084802401210908480240121090048024412109004802441210910484242122090848024012009004802421210900488246122090848424012009084842401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a296 : G x296 [] := by decide +kernel
def c296 := ticket x296 [] a296
def x297 : Box := ⟨(71,⟨[47,127,191,1531,9343,131071,253951,524287,1048447,1163263],[],89203035749584347388025738634652331241578453,147,1163264⟩), unpack 53 0x12604f84940fe05f091048824212009084802401220908480240121090048c07e122091049024412209084842401200900488244121090848424012009084842401210900480240121090048003e1210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a297 : G x297 [x262,x258,x256,x257,x263] := by decide +kernel
def c297 := ticket x297 [c262,c258,c256,c257,c263] a297
def x298 : Box := ⟨(71,⟨[47,71,127,9343,131071,253951,524287,1048447,1169683],[],21778085002557117000290882191409187258923,135,1169684⟩), unpack 51 0x49824612209104842401220900480242120090848424012001f807c24412309084802421210900480242121090048c24812209104842421200900484240122090848424012009084842401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a298 : G x298 [x272,x273] := by decide +kernel
def c298 := ticket x298 [c272,c273] a298
def x299 : Box := ⟨(71,⟨[127,191,1531,9343,131071,253951,524287,1048447,1708543],[],2787595631969691595133133658347157365658939,142,1708544⟩), unpack 49 0x12409180fc246122092807c2441210908484240120091048424412209084802401200900484242120090048824012009104842401200900484242120091048424412109084842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a299 : G x299 [x277,x278] := by decide +kernel
def c299 := ticket x299 [c277,c278] a299
def x300 : Box := ⟨(71,⟨[71,127,191,1531,131071,253951,524287,1048447,1756483],[],21778091222657844522206510659124189937623,135,1756484⟩), unpack 44 0x92049007e01f0910488242120090048424012009104882461230908484240122091048424612209084802401210900480240120090048424212009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a300 : G x300 [x294,x295] := by decide +kernel
def c300 := ticket x300 [c294,c295] a300
def x301 : Box := ⟨(71,⟨[47,71,127,191,1531,9343,131071,253951,1048447,1048573],[],10889041426045931655485670564248453825479,134,1048574⟩), unpack 33 0x12602f849007e12109084802401220900480242121090848424001f0910488244121090048424012309004802401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a301 : G x301 [x220,x210,x219] := by decide +kernel
def c301 := ticket x301 [c220,c210,c219] a301
def x302 : Box := ⟨(71,⟨[47,127,1531,9343,131071,253951,524287,1048447,1735807],[],696898914399084098693292456061254447294187,140,1735808⟩), unpack 33 0x12709204842441210908480244120090048c242121090048024212003f848824212109004800be03f00f84882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a302 : G x302 [x289,x290,x288,x279] := by decide +kernel
def c302 := ticket x302 [c289,c290,c288,c279] a302
def x303 : Box := ⟨(68,⟨[127,191,1531,8191,1048573,1163263,1756483,32505727,67108351],[],365375409771923929581745662704025051173758076461,159,67108352⟩), unpack 39 0x4902481220910484240120091048824212109004802401220900480240120092048c2441210900480240120091048024012009004842441200900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a303 : G x303 [] := by decide +kernel
def c303 := ticket x303 [] a303
def x304 : Box := ⟨(66,⟨[127,191,9343,1048573,1163263,4194271,32505727,98554111,100335583],[],95780972066465962582671093747625242773649305442624253,177,100335584⟩), unpack 36 0x91849024612209084842401200908480240123091048c24212109004842401200900484240120090848424012009104842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a304 : G x304 [] := by decide +kernel
def c304 := ticket x304 [] a304
def x305 : Box := ⟨(67,⟨[127,191,9343,1048573,1163263,3135487,4194271,32505727,98554111],[],2993155406908505845034574022672098587284047971041117,172,98554112⟩), unpack 38 0x2481230918488242121090048424012109084802401220908480240122090848024001f0910488246122090848024212009084802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a305 : G x305 [x304] := by decide +kernel
def c305 := ticket x305 [c304] a305
def x306 : Box := ⟨(63,⟨[127,191,9343,253951,98554111,100335583,148897663,1073733343,2147477503],[],50216813923644566967453261881173959834026805834285969041407,196,2147477504⟩), unpack 27 0x490248122090848024012309104802401210900480242121090048024412209084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a306 : G x306 [] := by decide +kernel
def c306 := ticket x306 [] a306
def x307 : Box := ⟨(65,⟨[127,191,9343,253951,1048573,33554167,98554111,100335583,148897663],[],766247772122147856958722864377013979441557404606934853,180,148897664⟩), unpack 48 0x91849403e1240910488242120090848024012209184882421210900480242121090048024012109004802421210900484242120090048c244121090848024212009084802401220908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a307 : G x307 [x306] := by decide +kernel
def c307 := ticket x307 [c306] a307
def x308 : Box := ⟨(66,⟨[127,191,9343,253951,1048573,1163263,33554167,98554111,100335583],[],5986310759908475410587034098606359004889985352928453,173,100335584⟩), unpack 44 0x91807c248126091848024212009084802481200908480242120090048c240121090048024612109004882421200900480240120091048424012009084802401210910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a308 : G x308 [x307] := by decide +kernel
def c308 := ticket x308 [c307] a308
def x309 : Box := ⟨(66,⟨[9343,253951,1048573,1163263,3135487,33554167,98554111,99356671],[],766247777193042759962077492626086340893977112523530651,180,99356672⟩), unpack 35 0x48c24612309104842421210900484240121090848024012109084802401240918480240120091048424012009084802401210910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a309 : G x309 [] := by decide +kernel
def c309 := ticket x309 [] a309
def x310 : Box := ⟨(67,⟨[47,8191,9343,253951,1048573,1163263,3135487,33554167,99356671],[],2993155410031003400780721434123766194373572370288757,172,99356672⟩), unpack 54 0x2441230928488242121090848024212209084802401230910484244121090848024012109104882421200900480242121091048024012009104842401200908480240122091848824212009004842401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a310 : G x310 [] := by decide +kernel
def c310 := ticket x310 [] a310
def x311 : Box := ⟨(68,⟨[47,127,191,8191,9343,253951,1048573,1163263,3135487,33554167],[],730750839881924480870921690074944203564547215819,160,33554168⟩), unpack 38 0x24812402f80fc244122092048c2441210908480244120090048424012009104842401200908480240121090048024212000f84882441200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a311 : G x311 [x310,x308,x309] := by decide +kernel
def c311 := ticket x311 [c310,c308,c309] a311
def x312 : Box := ⟨(64,⟨[127,191,8191,1048573,1163263,4605247,33554167,260045791,306151423,2147483647],[],1645504557629142522402301605238148630565759768870803175158521339,211,2147483648⟩), unpack 21 0x12309104902461230900480240121090848024212009004802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a312 : G x312 [] := by decide +kernel
def c312 := ticket x312 [] a312
def x313 : Box := ⟨(64,⟨[127,191,1048573,1163263,4605247,260045791,612228103,1073733343],[],5986310714615529433734235080484750287851232936234283,173,1073733344⟩), unpack 54 0x24a124092048824212109084842401200910484240120091048c242120090848424012009004842401210900484240121090049024812109004842421210900484240120090848024212009084802461200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a313 : G x313 [] := by decide +kernel
def c313 := ticket x313 [] a313
def x314 : Box := ⟨(65,⟨[127,191,8191,1048573,1163263,4605247,33554167,260045791,306151423],[],766247770933150450389577101742721038082838434238751237,180,306151424⟩), unpack 42 0x24e123091048c24612209004802421210900484240120090048024012000f849424012209004842401210900484242120090048424212009084842401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a314 : G x314 [x312] := by decide +kernel
def c314 := ticket x314 [c312] a314
def x315 : Box := ⟨(66,⟨[127,191,8191,9343,1048573,4605247,8126431,33554167,148897663],[],93536104887260802329851197656285977182782266644997,167,148897664⟩), unpack 41 0x127091048424412109004802401230908480242120090048c244122091048424012009004802401210900490248120090048024012009084802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a315 : G x315 [] := by decide +kernel
def c315 := ticket x315 [] a315
def x316 : Box := ⟨(67,⟨[127,191,8191,9343,1048573,1163263,4605247,8126431,33554167],[],730750824339463693937423945594392537078132971397,160,33554168⟩), unpack 42 0x24805f09280fc24601f090848c240120090048c2441200900480240122090848024012109004802481230910484240120090848024012209084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a316 : G x316 [x313,x314,x315] := by decide +kernel
def c316 := ticket x316 [c313,c314,c315] a316
def x317 : Box := ⟨(70,⟨[47,127,191,8191,9343,131071,253951,1048573,1163263,3135487],[],2854496233930162046109878896406905637246448947,152,3135488⟩), unpack 54 0x24412409200fc24412309184882421210908480242121090848024212109084802401230910484240120090848024012009084802441220900480240121090007c244121090848424012009084802421220908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a317 : G x317 [x311,x305] := by decide +kernel
def c317 := ticket x317 [c311,c305] a317
def x318 : Box := ⟨(70,⟨[127,191,1531,8191,131071,253951,1048573,1163263,1756483],[],5575186560925646577327395876074097358337453,143,1756484⟩), unpack 43 0x49824c01f0900480242122090848024012109184882421200900484240120090848024412109004802481220908484244121090048024012109004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a318 : G x318 [x303] := by decide +kernel
def c318 := ticket x318 [c303] a318
def x319 : Box := ⟨(70,⟨[71,127,8191,131071,253951,1048573,1169683,1756483],[],1361129537898249962007532420465531427923,131,1756484⟩), unpack 48 0x92048424a12409184842401210900480242120090848024012309104842401200908480240124091848824212009004842401200908480242120090048824412109004802421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a319 : G x319 [] := by decide +kernel
def c319 := ticket x319 [] a319
def x320 : Box := ⟨(70,⟨[127,8191,9343,131071,253951,1048573,1169683,1708543],[],174224578067821342745491215729690830256839,138,1708544⟩), unpack 41 0x1230918490246122090048424012109104842401200900488244120090048424012109084802401230910484240120090848024012109004882441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a320 : G x320 [] := by decide +kernel
def c320 := ticket x320 [] a320
def x321 : Box := ⟨(69,⟨[127,8191,131071,253951,1048573,1735807,1756483,3135487],[],89202981818812093873417942302188991221484599,147,3135488⟩), unpack 27 0x484248123091048024012109084842401200910488246121090048424012109004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a321 : G x321 [] := by decide +kernel
def c321 := ticket x321 [] a321
def x322 : Box := ⟨(67,⟨[47,127,8191,9343,253951,1048573,3135487,3471613,33554167],[],11417981821765135143252430129352502811809064159,154,33554168⟩), unpack 43 0x4882461240920480246122090848024012209084842401200900488244121090848024012009004882421200900484240120090848824212209084802401200900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a322 : G x322 [] := by decide +kernel
def c322 := ticket x322 [] a322
def x323 : Box := ⟨(70,⟨[47,127,1531,8191,9343,131071,253951,1048573,3471613],[],21778084804278286979191427408502335387971,135,3471614⟩), unpack 52 0x918488244122092849024a12009084802421200900480244121090048024612209004802401200910480240123091048424012009084882401200900488242120090048424012009004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a323 : G x323 [] := by decide +kernel
def c323 := ticket x323 [] a323
def x324 : Box := ⟨(70,⟨[127,1531,8191,131071,253951,1048573,1735807,1756483],[],43556157357565608060311801536619780455187,136,1756484⟩), unpack 34 0x24801f09204882461220908480240121090048024412109084802401210910484240120091048024012009104842441200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a324 : G x324 [x321] := by decide +kernel
def c324 := ticket x324 [c321] a324
def x325 : Box := ⟨(71,⟨[47,127,1531,8191,9343,131071,253951,1048573,1735807],[],10889045538733689638358115963867577775169,134,1735808⟩), unpack 42 0x24c05f0918488246122091848c24212009084802401210908488242120090048024412009000fc2401210910484240120090848424012000f84882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a325 : G x325 [x323,x322,x324] := by decide +kernel
def c325 := ticket x325 [c323,c322,c324] a325
def x326 : Box := ⟨(71,⟨[47,127,191,1531,8191,9343,131071,253951,1048573,1163263],[],1393797433746999458965776158663382284992511,141,1163264⟩), unpack 41 0x12502f80fc244122091807c244122091048c2441210900480242120090048c24412109004802421200900480242120090848424012009104882401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a326 : G x326 [x316,x317,x318] := by decide +kernel
def c326 := ticket x326 [c316,c317,c318] a326
def x327 : Box := ⟨(71,⟨[47,71,127,8191,9343,131071,253951,1048573,1169683],[],340282578203954960888724595687658022401,129,1169684⟩), unpack 21 0x12501f807c2441220908484240120090048824612109084842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a327 : G x327 [x319,x320] := by decide +kernel
def c327 := ticket x327 [c319,c320] a327
def x328 : Box := ⟨(72,⟨[71,127,191,1531,8191,9343,131071,253951,524287,770047],[],696899075571444552915093903913152175775453,140,770048⟩), unpack 55 0x49c17e12504f848824412109084842421200900480244120090048024007f092017c24a122090848424012001f8490242121090048424012209084802401210900480240121090848024001f09104842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a328 : G x328 [x189,x185,x186,x190,x175,x191] := by decide +kernel
def c328 := ticket x328 [c189,c185,c186,c190,c175,c191] a328
def x329 : Box := ⟨(72,⟨[47,127,191,1531,8191,9343,131071,253951,524287,1163263],[],696899381489808630722696354852879778567509,140,1163264⟩), unpack 47 0x49024612309184882421200900490244120090848024612109004842401200908484240120090848024412209004802401200908480240122091048424212109004802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a329 : G x329 [] := by decide +kernel
def c329 := ticket x329 [] a329
def x330 : Box := ⟨(72,⟨[47,71,127,191,1531,8191,9343,131071,253951,1048573],[],85070717280646733874085316274221858887,127,1048574⟩), unpack 39 0x4a00be03f09184882421210900480242120090007c246122091048824412109084802401200900484240121090048024412109084802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a330 : G x330 [x325,x327,x326] := by decide +kernel
def c330 := ticket x330 [c325,c327,c326] a330
def x331 : Box := ⟨(72,⟨[47,71,127,191,1531,9343,131071,253951,524287,1048447],[],5444525905337390310316607201518758456301,133,1048448⟩), unpack 32 0x95037c17e09f03f817c07e12500f848824212009004882421210908480240121090048024412109084802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a331 : G x331 [x296,x300,x302,x299,x298,x297,x301] := by decide +kernel
def c331 := ticket x331 [c296,c300,c302,c299,c298,c297,c301] a331
def x332 : Box := ⟨(62,⟨[127,191,770047,2096893,33554167,65011447,100335583,148897663,306151423],[],100433628003855797955724829184040305108653750014769338885357,197,306151424⟩), unpack 32 0x9284882441200900488242121090848024212009184842401220908480240120091048824412109004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a332 : G x332 [] := by decide +kernel
def c332 := ticket x332 [] a332
def x333 : Box := ⟨(63,⟨[127,191,9343,770047,2096893,33554167,65011447,100335583,148897663],[],3064991098996213779807703454857005745912054723286358637,182,148897664⟩), unpack 43 0x49424612209004802441210900488242120090048003e1240918488242121090048024212009004882421200900484240120091848824212009004842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a333 : G x333 [x332] := by decide +kernel
def c333 := ticket x333 [c332] a333
def x334 : Box := ⟨(64,⟨[127,191,9343,770047,1163263,2096893,33554167,65011447,100335583],[],23945243121724701818459357176125222831784099348653037,175,100335584⟩), unpack 37 0x12400f848824812309184842401220900484240120090848424012009104842401200908480240122091048424012009084802441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a334 : G x334 [x333] := by decide +kernel
def c334 := ticket x334 [c333] a334
def x335 : Box := ⟨(65,⟨[127,191,9343,770047,1163263,2096893,3135487,33554167,65011447],[],748288855011758093144838501153647022324694423855693,170,65011448⟩), unpack 42 0x24812309184882421210900480242120090048824612209084842401200908480240122090848024012000f8488244121091048824212009004842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a335 : G x335 [x334] := by decide +kernel
def c335 := ticket x335 [c334] a335
def x336 : Box := ⟨(66,⟨[127,191,9343,770047,1163263,2096893,3135487,8126431,33554167],[],93536108315233413165424591853316738593390927470789,167,33554168⟩), unpack 29 0x12500f8488244122090848824212009004802421200908480244122091048424212109004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a336 : G x336 [x335] := by decide +kernel
def c336 := ticket x336 [c335] a336
def x337 : Box := ⟨(70,⟨[127,191,1531,9343,131071,253951,770047,1163263,2096893],[],5575190469344849758331153908744059470042161,143,2096894⟩), unpack 38 0x246122090848c24a12109084802481210900484244120090048424012009104842401200910484240120090007c24412109004842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a337 : G x337 [x336] := by decide +kernel
def c337 := ticket x337 [c336] a337
def x338 : Box := ⟨(69,⟨[127,9343,131071,253951,770047,1735807,2096893,3135487],[],89203044353517132293888951157198866382911363,147,3135488⟩), unpack 50 0x246122090848c244120090048c2441230920480244121090048024212009004902461220908480240121090048024412109004802421200900480242121090048424212109004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a338 : G x338 [] := by decide +kernel
def c338 := ticket x338 [] a338
def x339 : Box := ⟨(71,⟨[127,191,1531,9343,131071,253951,770047,1048447,1163263],[],2787596564065595952951830790679821487881019,142,1163264⟩), unpack 40 0x9204882441240910484240120091848824212109004842401210908480240122090849024212009084842401210900480240120090848024001f0908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a339 : G x339 [x337] := by decide +kernel
def c339 := ticket x339 [c337] a339
def x340 : Box := ⟨(73,⟨[47,71,127,191,1531,8191,9343,131071,507901],[],162259661056107567026716502384569,108,507902⟩), unpack 48 0x9400fc24c1240910488242120090048024012009004802421200918480240120090848024001f091848824212009004882421200900480246120090048024012209104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a340 : G x340 [x137,x138] := by decide +kernel
def c340 := ticket x340 [c137,c138] a340
def x341 : Box := ⟨(73,⟨[47,71,1531,8191,9343,131071,253951,388111],[],1298076499616029422602993323439837,111,388112⟩), unpack 36 0x94037c2480bf09184882441220908480240121090048013e1200908488244120090848024012003f817c07e01f09104842421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a341 : G x341 [x121,x122,x119,x118,x100,x101,x120] := by decide +kernel
def c341 := ticket x341 [c121,c122,c119,c118,c100,c101,c120] a341
def x342 : Box := ⟨(73,⟨[47,127,191,8191,9343,131071,253951,434803],[],324519214695107034602417963051357,109,434804⟩), unpack 36 0x92848c242120090848024001f0910484240120091848c24612209084842401210900480244120090048424212109004802441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a342 : G x342 [x127] := by decide +kernel
def c342 := ticket x342 [c127] a342
def x343 : Box := ⟨(73,⟨[47,71,127,191,1531,8191,9343,131071,253951,524287],[],42535399205318498724116077958771545453,126,524288⟩), unpack 36 0x9401fc0be03f00f848c2421210900484242120090048424012309184882441210908480240121090048424212009004842421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a343 : G x343 [x329,x330,x331,x328] := by decide +kernel
def c343 := ticket x343 [c329,c330,c331,c328] a343
def x344 : Box := ⟨(73,⟨[71,127,191,1531,8191,9343,131071,253951,770047],[],1329232034308393213860145118824522019,121,770048⟩), unpack 34 0x24812401f84882441210908480240120091848c03e12209084802401210900488242121090048024212009084842401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a344 : G x344 [x338,x339] := by decide +kernel
def c344 := ticket x344 [c338,c339] a344
def x345 : Box := ⟨(67,⟨[31,47,71,262111,3135487,33554167,306151423,397425151],[],89202980941042715322583349764604914335963473,147,397425152⟩), unpack 49 0x127092848424012109004882401220908484240120090848424012109084842401220908484240120090848424012309104842421210900484240121090848024212009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a345 : G x345 [] := by decide +kernel
def c345 := ticket x345 [] a345
def x346 : Box := ⟨(68,⟨[47,71,9343,262111,776221,3135487,33554167,260046847],[],44601490556918619956759393756126545129593011,146,260046848⟩), unpack 56 0x93048c2401200908484242120093848424012109004882401200918484240121090048824412109004802401220908488240120090848024212109004842401230908484240121090048824212009104802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a346 : G x346 [] := by decide +kernel
def c346 := ticket x346 [] a346
def x347 : Box := ⟨(69,⟨[31,47,71,9343,262111,776221,3135487,33554167],[],5316912022642125011650463143050232403,123,33554168⟩), unpack 40 0x9200fc24a01f091848424012109004842401210900484240120091048824412209084802401210900484240121090049024612109004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a347 : G x347 [x345,x346] := by decide +kernel
def c347 := ticket x347 [c345,c346] a347
def x348 : Box := ⟨(71,⟨[31,71,1531,131071,262111,776221,1756483],[],40564820232089072491226594063461,106,1756484⟩), unpack 41 0x1230928480240123092048824212109004842401220910488242120090048424012109004842401200908484240121090048824212009004802421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a348 : G x348 [] := by decide +kernel
def c348 := ticket x348 [] a348
def x349 : Box := ⟨(70,⟨[9343,131071,262111,388111,1163263,1491967,3135487],[],174224577793827570140229270234808497956207,138,3135488⟩), unpack 55 0x48c2461240918484242121090848824012009084802401240908480242120090848024012209104842401200900480244123091848424012109004802421210900480242120090848424212009104842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a349 : G x349 [] := by decide +kernel
def c349 := ticket x349 [] a349
def x350 : Box := ⟨(72,⟨[31,47,71,1531,9343,131071,262111,776221],[],10141210831607926522158149672807,104,776222⟩), unpack 56 0x93048c2441210900484240121090848024003f091049403e1230908480244123091848c24612009004802421210900480242120090048424212009004802421200910480242120090848424212009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a350 : G x350 [x347,x348] := by decide +kernel
def c350 := ticket x350 [c347,c348] a350
def x351 : Box := ⟨(72,⟨[31,71,1531,9343,131071,262111,388111,770047],[],83076798274421675530343680511279437,117,770048⟩), unpack 53 0x1240918488246121090048424012109084802401220900480242120091048c2441210900480244123091048c246121090048424012009084802421200910480240121090048424012109004842401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a351 : G x351 [] := by decide +kernel
def c351 := ticket x351 [] a351
def x352 : Box := ⟨(72,⟨[31,47,1531,9343,131071,262111,388111,1163263],[],83076834742712582780439147123246661,117,1163264⟩), unpack 53 0x1260918484242121090848424001f09004902421210908480242123091048424012009104802401210900480240125091848024212109084802401220908484240120091048424012009084802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a352 : G x352 [x349] := by decide +kernel
def c352 := ticket x352 [c349] a352
def x353 : Box := ⟨(72,⟨[31,47,127,191,9343,131071,262111,434803,524287],[],664614165517115091156115956104874659,120,524288⟩), unpack 53 0x1240938484240122092048824412109004882421210900480240121090048024012009104882441200900480242122090848024012109004842401210900480244121091048824212009004842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a353 : G x353 [] := by decide +kernel
def c353 := ticket x353 [] a353
def x354 : Box := ⟨(66,⟨[127,1531,524221,1735807,16777183,260046847,306151423,1577046271,2147483647],[],205688069787604303555083338441332195614083614967641693344401873,208,2147483648⟩), unpack 31 0x4902481230908480242120090048824212109004802421200900488246122091048024012009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a354 : G x354 [] := by decide +kernel
def c354 := ticket x354 [] a354
def x355 : Box := ⟨(67,⟨[127,1531,524221,1735807,16777183,260046847,306151423,1577046271],[],95780971405741421021905150014551983041984773245466159,177,1577046272⟩), unpack 33 0x125091848c2441210900480244122090048024012009104802401200918488242120090048024001f09104842421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a355 : G x355 [x354] := by decide +kernel
def c355 := ticket x355 [c354] a355
def x356 : Box := ⟨(69,⟨[47,127,1531,9343,131071,524221,1735807,16777183,260046847],[],11417981598297443916370231273790310312307797793,154,260046848⟩), unpack 53 0x126093007c246122091048824212109084802401200900484240120091848824212109004802421200900488244121090048024212009084802401220908484242120090048c24212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a356 : G x356 [x355] := by decide +kernel
def c356 := ticket x356 [c355] a356
def x357 : Box := ⟨(70,⟨[31,47,127,1531,9343,131071,524221,1735807,16777183],[],1361129479671102343369220583118624082689,131,16777184⟩), unpack 40 0x940484246121090848024012000f84982481210900484240121090048024612109004842401200910484240120090048424012009184802401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a357 : G x357 [x356] := by decide +kernel
def c357 := ticket x357 [c356] a357
def x358 : Box := ⟨(68,⟨[31,71,127,191,524221,1756483,16777183,67108351,3210739711],[],45671926183745405272543468727940567835120431041,156,3210739712⟩), unpack 33 0x12609184882421200900484242121090848024012309084842401220908480240121090048824412009004842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a358 : G x358 [] := by decide +kernel
def c358 := ticket x358 [] a358
def x359 : Box := ⟨(68,⟨[31,71,127,191,1531,524221,1756483,16777183,67108351,2147483647],[],46768052404943353621268189677225924535416583870267,166,2147483648⟩), unpack 26 0x24c120091048024012309184842421200908484240121090048424212209004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a359 : G x359 [] := by decide +kernel
def c359 := ticket x359 [] a359
def x360 : Box := ⟨(68,⟨[71,127,191,1531,524221,1756483,67108351,4160741383],[],174224571941350057882566128702407711000931,138,4160741384⟩), unpack 13 0x123091048424012209084802401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a360 : G x360 [] := by decide +kernel
def c360 := ticket x360 [] a360
def x361 : Box := ⟨(69,⟨[31,71,127,191,1531,524221,1756483,16777183,67108351],[],21778071497902937754602696482012337547461,135,67108352⟩), unpack 45 0x12c090848824412009004800be1220908480242122090848024012209084802401220908484242121090848024003f0910488240120090007c24412109084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a361 : G x361 [x360,x358,x359] := by decide +kernel
def c361 := ticket x361 [c360,c358,c359] a361
def x362 : Box := ⟨(69,⟨[71,127,191,131071,524221,1756483,16777183,97200127],[],87112286393480122259941251695172770561567,137,97200128⟩), unpack 23 0x49424812109004842441200900488240120090048424012209084802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a362 : G x362 [] := by decide +kernel
def c362 := ticket x362 [] a362
def x363 : Box := ⟨(70,⟨[31,71,127,191,1531,131071,524221,1756483,16777183],[],42535296528171821036602881668092829381,126,16777184⟩), unpack 47 0x4b007e01f0910488244121090848024012009084802461220908480240122090848424012009084802441210908480240120092048c240120090048024012009184802401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a363 : G x363 [x362,x361] := by decide +kernel
def c363 := ticket x363 [c362,c361] a363
def x364 : Box := ⟨(68,⟨[31,191,9343,524221,524287,3390391,67108351,100335583],[],89202981308264638052414711943758910126159451,147,100335584⟩), unpack 34 0x24a12209104882421200908480240120092048824212009004882401200908480240123091048024212009084802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a364 : G x364 [] := by decide +kernel
def c364 := ticket x364 [] a364
def x365 : Box := ⟨(68,⟨[31,47,71,127,191,9343,524221,4194271,16777183,100335583],[],22300745590823231448328227444482651001233371,145,100335584⟩), unpack 28 0x940484240121090848024812209084802401210900484240120091848824012009004802401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a365 : G x365 [] := by decide +kernel
def c365 := ticket x365 [] a365
def x366 : Box := ⟨(68,⟨[31,47,71,9343,524221,3135487,4194271,16777183,99356671],[],2854495435345074985382781075196000474267925957,152,99356672⟩), unpack 27 0x488246123091048824412209104842401200908480242120090048024212009004882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a366 : G x366 [] := by decide +kernel
def c366 := ticket x366 [] a366
def x367 : Box := ⟨(68,⟨[31,47,127,191,524221,3135487,4194271,16777183,42454591],[],44601490575600315764075035952612844122877293,146,42454592⟩), unpack 24 0x9284842401230918480242120090048c244121090048024212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a367 : G x367 [] := by decide +kernel
def c367 := ticket x367 [] a367
def x368 : Box := ⟨(69,⟨[47,71,127,191,9343,524221,3135487,4194271,32505793],[],43556145422384638198372201578069179995579,136,32505794⟩), unpack 39 0x48c246125091048424012009104842401200910484240120090848024012109084882421210900480248120091048424012009004842401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a368 : G x368 [] := by decide +kernel
def c368 := ticket x368 [] a368
def x369 : Box := ⟨(69,⟨[31,47,71,127,191,9343,524221,3135487,4194271,16777183],[],696898306658900477054330056418953323268219,140,16777184⟩), unpack 38 0x25405f091048024212009104882401200900484246120090848024012209184882441200900484240121090048024212109000fc03e1200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a369 : G x369 [x365,x366,x367] := by decide +kernel
def c369 := ticket x369 [c365,c366,c367] a369
def x370 : Box := ⟨(69,⟨[31,47,71,127,191,9343,524221,524287,3135487,33554167],[],174224581857001385104943549514350401001107,138,33554168⟩), unpack 18 0x24c1230908480242121090048424012109004842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a370 : G x370 [] := by decide +kernel
def c370 := ticket x370 [] a370
def x371 : Box := ⟨(69,⟨[31,191,9343,524221,524287,3135487,4194271,13561567],[],696898296809616880150986771366756631180003,140,13561568⟩), unpack 17 0x1230918488242120090048424212009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a371 : G x371 [] := by decide +kernel
def c371 := ticket x371 [] a371
def x372 : Box := ⟨(70,⟨[31,47,71,127,191,9343,524221,524287,3135487,4194271],[],21778073381167443569840273083373041886491,135,4194272⟩), unpack 48 0x96048c2481230900480240120090048424012109004800fe05f09184882441210900480240123090048424012009004882441230900484240120090848024212001f807c2421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a372 : G x372 [x370,x368,x369,x371] := by decide +kernel
def c372 := ticket x372 [c370,c368,c369,c371] a372
def x373 : Box := ⟨(70,⟨[31,191,9343,131071,524221,524287,3135487,3390391],[],5444518037509102819262074556067847559419,133,3390392⟩), unpack 44 0x91849003e1240918480242120090048c24212009084802401220908480240121090048824412109004802401210900488246122091048424012009004842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a373 : G x373 [x364] := by decide +kernel
def c373 := ticket x373 [c364] a373
def x374 : Box := ⟨(70,⟨[31,71,127,191,9343,524221,524287,4194271,4605247],[],680564862433506297953933560766310841493,130,4605248⟩), unpack 43 0x4982461220908480240121090048024412209084842441210908480240121090048424012409104842421210908480240121090848024612009004802401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a374 : G x374 [] := by decide +kernel
def c374 := ticket x374 [] a374
def x375 : Box := ⟨(71,⟨[31,127,191,1531,9343,131071,524221,524287,1708543],[],170141193535987661982518617183317571537,128,1708544⟩), unpack 51 0x498242122090848424012009184942461220900484242120090848424012009284802421200910484242120090048424012009104882421200900480242121090048024012009084802441200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a375 : G x375 [] := by decide +kernel
def c375 := ticket x375 [] a375
def x376 : Box := ⟨(71,⟨[31,47,127,1531,9343,131071,524221,524287,1735807],[],42535298775028157843782150547056324321,126,1735808⟩), unpack 44 0x94007c2481210900488244121090048024412109004802441220908484240120090848024212109004842401230908480242121090048024412009004842401230900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a376 : G x376 [x357] := by decide +kernel
def c376 := ticket x376 [c357] a376
def x377 : Box := ⟨(71,⟨[31,71,127,191,1531,131071,524221,524287,1756483],[],1329228095733688995096340966246799909,121,1756484⟩), unpack 44 0x94807c2421220910488242120090048024212009104842401200920480248121090048824212109004802421200900484240122090048024212009084802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a377 : G x377 [x363] := by decide +kernel
def c377 := ticket x377 [c363] a377
def x378 : Box := ⟨(71,⟨[31,47,71,127,191,9343,131071,524221,524287,3135487],[],680564955422050219488090882375217999291,130,3135488⟩), unpack 43 0x4a407e01f0908488244122091048824212109004802421200900480240124091048424012109004882421220908484240120090048424212009004842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a378 : G x378 [x372,x373] := by decide +kernel
def c378 := ticket x378 [c372,c373] a378
def x379 : Box := ⟨(71,⟨[31,191,1531,9343,131071,524221,524287,3390391],[],2658456920863150259047553424823599847,122,3390392⟩), unpack 31 0x4882441220918488244121090048024212009104882441220908480240121090048024412009004802401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a379 : G x379 [] := by decide +kernel
def c379 := ticket x379 [] a379
def x380 : Box := ⟨(71,⟨[31,127,191,1531,9343,131071,524221,770047,1163263],[],170141250426559536421924042936745716177,128,1163264⟩), unpack 30 0x24612409104842421220918484240121090048024012009084802461200900484242120090048c2421210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a380 : G x380 [] := by decide +kernel
def c380 := ticket x380 [] a380
def x381 : Box := ⟨(72,⟨[31,47,71,127,191,1531,9343,131071,524221,524287],[],332307213122286549437541007478729383,119,524288⟩), unpack 55 0x4ac17e09f03f8484246122091848c2421200908480240120090048424012109004800be03f0938488244121090048424012000f848424212009004802421200900484240124091048424212009004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a381 : G x381 [x374,x379,x378,x377,x376,x375] := by decide +kernel
def c381 := ticket x381 [c374,c379,c378,c377,c376,c375] a381
def x382 : Box := ⟨(72,⟨[31,71,127,191,1531,9343,131071,524221,770047],[],10384606731483531313173897088198409,114,770048⟩), unpack 44 0x92807c246124090848024212109004802421200900484242120092048c248121090848024012109004802441210900484240120091048424012009004802461210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a382 : G x382 [x380] := by decide +kernel
def c382 := ticket x382 [c380] a382
def x383 : Box := ⟨(67,⟨[71,191,1531,9343,262111,770047,1048573,32251903,33554167,2147483647],[],24519928656567706528831659552584482148542065703221221807,185,2147483648⟩), unpack 25 0x128091048024012109104842401200910484240121090848024412009084802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a383 : G x383 [] := by decide +kernel
def c383 := ticket x383 [] a383
def x384 : Box := ⟨(67,⟨[31,191,1531,262111,1048573,33554167,42454591,195591937],[],178405962108295533282160079340989040404629369,148,195591938⟩), unpack 46 0x24a12209104882401200908484240123090848c2421200908484240120091848424212009104802401210900484242121090048c240121090048024412109084802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a384 : G x384 [] := by decide +kernel
def c384 := ticket x384 [] a384
def x385 : Box := ⟨(67,⟨[127,191,1531,262111,770047,1048573,33554167,42454591,260046847],[],748288841442922130073462097541557274337947327751961,170,260046848⟩), unpack 28 0x92048c246122091048424412109004802401210900484242120090048424212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a385 : G x385 [] := by decide +kernel
def c385 := ticket x385 [] a385
def x386 : Box := ⟨(68,⟨[31,127,191,1531,262111,770047,1048573,33554167,42454591],[],89202981510214526970508990727306436076405753,147,42454592⟩), unpack 32 0x93048c24012109004802481230910488242120090048424012109084802401220908484240120090848024003f00f8480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a386 : G x386 [x385,x384] := by decide +kernel
def c386 := ticket x386 [c385,c384] a386
def x387 : Box := ⟨(68,⟨[127,1531,9343,262111,770047,1048573,33554167,53810047],[],178405963907229502571329034703683073032145383,148,53810048⟩), unpack 30 0x24612309104842401200908480240122091048c2461220900480242120090048424212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a387 : G x387 [] := by decide +kernel
def c387 := ticket x387 [] a387
def x388 : Box := ⟨(69,⟨[71,191,1531,9343,262111,770047,1048573,4194271,32251903],[],1427247736064151301874493152173035392658150953,151,32251904⟩), unpack 44 0x91049824e1220908480240121091048424012009104802421200908480242120090048003e12009084802461220910484246122090048024212009004802401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a388 : G x388 [x383] := by decide +kernel
def c388 := ticket x388 [c383] a388
def x389 : Box := ⟨(69,⟨[31,71,127,191,1531,9343,262111,770047,1048573,33554167],[],1393796618927393202527096551841258022968399,141,33554168⟩), unpack 30 0x25403f00f8488242121090848c24412109004802421200900480242120091048424012109004842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a389 : G x389 [x387,x386] := by decide +kernel
def c389 := ticket x389 [c387,c386] a389
def x390 : Box := ⟨(70,⟨[31,71,127,191,1531,9343,262111,770047,1048573,4194271],[],174224582558262179924077023923370981888887,138,4194272⟩), unpack 39 0x4a02441230918488242120090048824212009004842421200908484240121090048824212009000fc03e126091048024012009004802401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a390 : G x390 [x389,x388] := by decide +kernel
def c390 := ticket x390 [c389,c388] a390
def x391 : Box := ⟨(68,⟨[31,127,191,9343,131071,262111,770047,3135487,16777183,148897663],[],374144422367210641164015697042388547041999569491937,169,148897664⟩), unpack 42 0x24c1230900484240120091848024412109004802401240910480242120091048424012009084802401240918484240121090048024212009084802401230900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a391 : G x391 [] := by decide +kernel
def c391 := ticket x391 [] a391
def x392 : Box := ⟨(68,⟨[31,127,191,9343,131071,262111,770047,1163263,16777183,100335583],[],93536105287760576894922595066645488160022486543233,167,100335584⟩), unpack 32 0x9404802401210910480240123092048824212009004802401200908480244120090048c24212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a392 : G x392 [] := by decide +kernel
def c392 := ticket x392 [] a392
def x393 : Box := ⟨(68,⟨[127,191,9343,262111,770047,1163263,3135487,32505793,67108351],[],93536107523862082797654206485756604055586045990177,167,67108352⟩), unpack 43 0x4902441230910484242121090848024012109084802401210908480244123091848c24212009084802401210908480240122090848024012009084842421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a393 : G x393 [] := by decide +kernel
def c393 := ticket x393 [] a393
def x394 : Box := ⟨(69,⟨[31,127,191,9343,131071,262111,770047,1163263,3135487,16777183],[],2923003319374787984901928190697123489424528746337,162,16777184⟩), unpack 44 0x948494240122090048024012009004882421210900480244121090048424003f00f848424012309104882421210900480242120090848424012009104882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a394 : G x394 [x391,x392] := by decide +kernel
def c394 := ticket x394 [c391,c392] a394
def x395 : Box := ⟨(70,⟨[31,127,191,9343,131071,262111,524287,770047,1163263,3135487],[],91343859174990787681118887796361450125442268993,157,3135488⟩), unpack 52 0x9300fc24412209084882441210900480240120090049424612309084802421200900488244121090048024012000f848424212009104842401200908480242120091848424212009084802441220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a395 : G x395 [x393,x394] := by decide +kernel
def c395 := ticket x395 [c393,c394] a395
def x396 : Box := ⟨(68,⟨[31,127,9343,131071,262111,770047,3135487,3471613,16777183],[],45671926659671325606416653554998963258814208157,156,16777184⟩), unpack 44 0x92048c248124091048424012009184882421200900484244121090848024012009084802401200900480242120090048c242120090848024212009104882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a396 : G x396 [] := by decide +kernel
def c396 := ticket x396 [] a396
def x397 : Box := ⟨(69,⟨[31,127,9343,262111,524287,770047,1735807,3135487,4194271],[],22835965824318426548660031369294309330851761247,155,4194272⟩), unpack 43 0x49024812109004902441210900480246122091048c2401210900480244121090048024012209104842421200900480242120090848024012009084802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a397 : G x397 [] := by decide +kernel
def c397 := ticket x397 [] a397
def x398 : Box := ⟨(71,⟨[31,127,1531,9343,131071,262111,524287,770047,1735807],[],348449379759975830646426120191379233881211,139,1735808⟩), unpack 51 0x49024612601f8484242121090048c2421200910488244122091048424012009004842401200900484240120091048024012000f84842421200910490246121090048424012009004802401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a398 : G x398 [x397,x396] := by decide +kernel
def c398 := ticket x398 [c397,c396] a398
def x399 : Box := ⟨(71,⟨[31,71,127,9343,131071,262111,524287,770047,1169683],[],10889040081292788933820396424661253362619,134,1169684⟩), unpack 42 0x24c1260910480240125091048024212009104842401200910480240120090048824212009004842401210900484240121090048824412109004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a399 : G x399 [] := by decide +kernel
def c399 := ticket x399 [] a399
def x400 : Box := ⟨(71,⟨[31,127,191,1531,9343,131071,262111,524287,770047,1163263],[],44601507962530508319694202915282181090864709,146,1163264⟩), unpack 27 0x49003e125091048c24212009084842401200908480246121090048824012009004802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a400 : G x400 [x395] := by decide +kernel
def c400 := ticket x400 [c395] a400
def x401 : Box := ⟨(71,⟨[31,47,127,1531,9343,131071,262111,1048573,1735807],[],42535339350064461181643387808999010369,126,1735808⟩), unpack 47 0x49824812209084902441200900488240120091048824012009004842401200908480240120091848824012009084802401230910484240120090048024612109004842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a401 : G x401 [] := by decide +kernel
def c401 := ticket x401 [] a401
def x402 : Box := ⟨(71,⟨[71,127,191,1531,9343,131071,262111,1048573,1491967],[],340282682761151076207775259075585141897,129,1491968⟩), unpack 41 0x123091848c2441210900480242123091848c2441200900484240120091848824212009004842401200900484244121090048024012009104802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a402 : G x402 [] := by decide +kernel
def c402 := ticket x402 [] a402
def x403 : Box := ⟨(71,⟨[31,47,127,191,1531,9343,131071,262111,1048573,1163263],[],5444521893015433595866664990103269901311,133,1163264⟩), unpack 23 0x49c244120090048c2401200900488240120091048824212009004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a403 : G x403 [] := by decide +kernel
def c403 := ticket x403 [] a403
def x404 : Box := ⟨(72,⟨[31,47,71,127,191,1531,9343,131071,262111,1048573],[],332307530114940288917066230334268487,119,1048574⟩), unpack 52 0x95017c2501230908480240121090048824012009184802401200908480244120090048424012009000fc244122090048024001f091048c2441200900480240121090048424212009104842401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a404 : G x404 [x401,x402,x403] := by decide +kernel
def c404 := ticket x404 [c401,c402,c403] a404
def x405 : Box := ⟨(72,⟨[31,71,127,191,1531,9343,131071,262111,524287,770047],[],2722262347671735532461952634086216837853,132,770048⟩), unpack 31 0x49824c07f090048824212209184882421210900480242120090048024012009004800be03f00f848c2421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a405 : G x405 [x398,x399,x400,x390] := by decide +kernel
def c405 := ticket x405 [c398,c399,c400,c390] a405
def x406 : Box := ⟨(72,⟨[31,47,127,191,1531,9343,131071,262111,524287,1163263],[],2722263542665491705085050051514079674709,132,1163264⟩), unpack 26 0x24a125090848024412109004882421200900484240120090048824212009004842441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a406 : G x406 [] := by decide +kernel
def c406 := ticket x406 [] a406
def x407 : Box := ⟨(73,⟨[31,47,71,127,191,1531,9343,131071,524221],[],633826917551429940924610008409,100,524222⟩), unpack 50 0x25203f0910484242121090048003e1250920480244120090848024212009004842421200908488240120090848024012509004802421200900480242122090848424012009004882421210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a407 : G x407 [x382,x381] := by decide +kernel
def c407 := ticket x407 [c382,c381] a407
def x408 : Box := ⟨(73,⟨[31,47,71,127,191,1531,9343,131071,262111,524287],[],166153923514501803170081532428607853,118,524288⟩), unpack 50 0x254122091048824412309084802421210908480240120090848024012002f80fc03e1250908480240121090048024012109104882421200900480240123091048424412009004802421210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a408 : G x408 [x406,x404,x405] := by decide +kernel
def c408 := ticket x408 [c406,c404,c405] a408
def x409 : Box := ⟨(73,⟨[31,47,127,191,9343,131071,262111,434803],[],1267653337803750791372122436957,101,434804⟩), unpack 43 0x49824612609104882401210908480240123090848424012109084802421200908480244121090848024012209084842401200908480242120090007c2421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a409 : G x409 [x353] := by decide +kernel
def c409 := ticket x409 [c353] a409
def x410 : Box := ⟨(71,⟨[31,47,9343,131071,388111,434803,524287,1048447],[],42535318707148476580465473923320534189,126,1048448⟩), unpack 52 0x92049024a121090848024412109004842401210900484240120091048824412209104842401200900484240121090048024212109004802441240908488242121090048024212009084802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a410 : G x410 [] := by decide +kernel
def c410 := ticket x410 [] a410
def x411 : Box := ⟨(71,⟨[31,47,8191,9343,131071,434803,524287,776221],[],664614132485155345227806965057369687,120,776222⟩), unpack 30 0x244122091048c244121090048024212109084802401220908480240122091848824212009084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a411 : G x411 [] := by decide +kernel
def c411 := ticket x411 [] a411
def x412 : Box := ⟨(71,⟨[31,8191,9343,131071,388111,434803,524287,770047],[],5444518917081287626150866715029555055517,133,770048⟩), unpack 25 0x122091048c24612009084802401210908480242120091048c24212009104802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a412 : G x412 [] := by decide +kernel
def c412 := ticket x412 [] a412
def x413 : Box := ⟨(72,⟨[31,47,8191,9343,131071,388111,434803,524287],[],332307494351410392390452447196585517,119,524288⟩), unpack 37 0x12702f80fc03e12309104902421200908480242120090048424212009004802441220908484242121090048024012109184842421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a413 : G x413 [x410,x411,x412] := by decide +kernel
def c413 := ticket x413 [c410,c411,c412] a413
def x414 : Box := ⟨(68,⟨[71,1531,9343,524287,770047,776221,1048447,4194271,260046847],[],93536105511629669885874352825075808253412462424041,167,260046848⟩), unpack 46 0x246123091048424212009004842441210900480240123091848c2441220918484240121090048424212009004882421210900480242120090048824212009004802421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a414 : G x414 [] := by decide +kernel
def c414 := ticket x414 [] a414
def x415 : Box := ⟨(69,⟨[31,71,1531,9343,524287,770047,776221,1048447,4194271],[],11150372728266610232971234362158407772795593,144,4194272⟩), unpack 34 0x24e1220900484240123091848424412009004842401200918484240120090048003e122090848424212109004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a415 : G x415 [x414] := by decide +kernel
def c415 := ticket x415 [c414] a415
def x416 : Box := ⟨(67,⟨[31,1531,8191,9343,770047,4194271,99356287,1191178927],[],356811923454644286395793525078674860631576213,149,1191178928⟩), unpack 25 0x124092848c24212009084802421200908484240122090048424012209004802401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a416 : G x416 [] := by decide +kernel
def c416 := ticket x416 [] a416
def x417 : Box := ⟨(66,⟨[71,1531,8191,770047,1048573,4194271,260046847,306151423,397425151],[],24519928704263066961943809493459271072828032706304551497,185,397425152⟩), unpack 50 0x248124091848824212109004802421220908480240120091048424412109004802421200908480240123091048824412109004802401210900484240120091048c24412009004802401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a417 : G x417 [] := by decide +kernel
def c417 := ticket x417 [] a417
def x418 : Box := ⟨(68,⟨[31,71,1531,8191,9343,770047,1048573,4194271,99356287],[],22300745234636842560296270823833013257486377,145,99356288⟩), unpack 56 0x93048c24012009004902441230900484240120090848024612309104802401200900484240120090048003e1240920490246121090848024212009004882401200900480240121090048024212009004802461210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a418 : G x418 [x416] := by decide +kernel
def c418 := ticket x418 [c416] a418
def x419 : Box := ⟨(68,⟨[71,1531,8191,9343,770047,776221,1048573,4194271,260046847],[],1461501648786717247145314573048575241977389470267,161,260046848⟩), unpack 30 0x24612500f8488242120090048424012109004802461240910484240120090848024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a419 : G x419 [x417] := by decide +kernel
def c419 := ticket x419 [c417] a419
def x420 : Box := ⟨(68,⟨[31,8191,9343,524287,770047,776221,1163263,3135487,67108351],[],46768052876274548422179829795553350997861752201469,166,67108352⟩), unpack 54 0x24e121090048024a120091048424212009004882401200908480240124091848824412109004802401210900480246122090848024012109004802441210900480240122091048424012009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a420 : G x420 [] := by decide +kernel
def c420 := ticket x420 [] a420
def x421 : Box := ⟨(68,⟨[31,8191,9343,131071,524287,770047,776221,1163263,100335583],[],2923003319191365403999957831821007005776907779741,162,100335584⟩), unpack 38 0x2481240928488242120090048c2441210908480240121090048024212009084802401210910484240120090848424012009104842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a421 : G x421 [] := by decide +kernel
def c421 := ticket x421 [] a421
def x422 : Box := ⟨(66,⟨[31,1531,8191,9343,770047,776221,16777183,33554167,148897663],[],46768052842937383614930056384391906213921985167641,166,148897664⟩), unpack 46 0x2481240910484242120090048c246123090848424012109084842401200910484240120090848024212109084802401220908480240121090048824412109004802401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a422 : G x422 [] := by decide +kernel
def c422 := ticket x422 [] a422
def x423 : Box := ⟨(66,⟨[8191,9343,770047,776221,1163263,16777183,33554167,97200127],[],748288842814087758436024554075804180090844705837787,170,97200128⟩), unpack 23 0x49024612209084802401210900480246122091048424012009004842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a423 : G x423 [] := by decide +kernel
def c423 := ticket x423 [] a423
def x424 : Box := ⟨(67,⟨[31,1531,8191,9343,770047,776221,1163263,16777183,33554167],[],365375415289317668310579073224788504559171826841,159,33554168⟩), unpack 49 0x12601f849024612209004802421210900480244121090848024012209084802401200920488242120090048c24612109084802401200908480240122090848024012000f84882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a424 : G x424 [x422,x423] := by decide +kernel
def c424 := ticket x424 [c422,c423] a424
def x425 : Box := ⟨(69,⟨[31,8191,9343,131071,524287,770047,776221,1163263,3135487],[],91343854635113614045493868134726977103650449149,157,3135488⟩), unpack 40 0x9280fc248124091048424012009104842401200908480240123092048824212009004842401210900480242120090048424012000f84882441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a425 : G x425 [x421,x420] := by decide +kernel
def c425 := ticket x425 [c421,c420] a425
def x426 : Box := ⟨(70,⟨[31,71,1531,8191,9343,131071,770047,776221,1048573],[],5444519232432373407816852810482944154491,133,1048574⟩), unpack 51 0x48824e124091048424012109004842421210900488242121090848024012109000fc248122090048024212109004882441210900480240121090007c242123090048024012109004842401210908484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a426 : G x426 [x419,x418] := by decide +kernel
def c426 := ticket x426 [c419,c418] a426
def x427 : Box := ⟨(70,⟨[31,71,1531,9343,131071,524287,770047,776221,1048447],[],348449230835735904963168249996832504429993,139,1048448⟩), unpack 35 0x48c03e122091048c242120091048c240121092848824212009004842401210910480240121090848024212009004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a427 : G x427 [x415] := by decide +kernel
def c427 := ticket x427 [c415] a427
def x428 : Box := ⟨(65,⟨[31,1531,770047,1048447,3104887,4194271,2147477503,21736750591],[],5986310706780387617826646951265331781655041266583853,173,21736750592⟩), unpack 52 0x91848424212109004902461220908480242120091848c244121090048024012109004842401200908480244122091848824212109004802421220908484240121090048024012109004842421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a428 : G x428 [] := by decide +kernel
def c428 := ticket x428 [] a428
def x429 : Box := ⟨(63,⟨[31,770047,1048447,1048573,3104887,4194271,2147483647,21736750591,102743670781],[],421249166681140623726221221106027760011048860317749858286994656431,219,102743670782⟩), unpack 40 0x910488248123090848024012209084842401200918488242121090848424012109004902421200918484240121090048024212009004842401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a429 : G x429 [] := by decide +kernel
def c429 := ticket x429 [] a429
def x430 : Box := ⟨(65,⟨[31,1531,770047,1048447,1048573,3104887,4194271,2147483647,21736750591],[],6277101735672960089553574050566688605578640554591409474681,193,21736750592⟩), unpack 41 0x124091048424212009004902461220908484240120091048c244122090048024212009004842421210900484242120090848424001f09084842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a430 : G x430 [x429] := by decide +kernel
def c430 := ticket x430 [c429] a430
def x431 : Box := ⟨(66,⟨[31,1531,770047,1048447,1048573,3104887,4194271,42454591,2147483647],[],12259964328050270278841621866637080510733523697778138681,184,2147483648⟩), unpack 40 0x92848c24612009104882421210900480240121090048c2401210910480240120090048c242121090048c24212109084802461200900480240121090007c240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a431 : G x431 [x430] := by decide +kernel
def c431 := ticket x431 [c430] a431
def x432 : Box := ⟨(66,⟨[31,1531,770047,1048447,3104887,4194271,42454591,2147477503],[],11692013099718336053124685052764453153561331215853,164,2147477504⟩), unpack 33 0x1250918490240121090048424212009084802481200908484240120090048024612109084802461210900480240121090007c240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a432 : G x432 [x428] := by decide +kernel
def c432 := ticket x432 [c428] a432
def x433 : Box := ⟨(66,⟨[71,9343,388111,770047,1048573,4194271,65003713,100335583],[],1461501640114698284050206126567313174122275327749,161,100335584⟩), unpack 49 0x126091048424012209084902421200910480242121090048424012009004882441220910488242121090048024012109104842401200900484242120090848424212009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a433 : G x433 [] := by decide +kernel
def c433 := ticket x433 [] a433
def x434 : Box := ⟨(67,⟨[31,71,9343,388111,770047,1048447,1048573,4194271,100335583],[],730750831299027291354036658586175126019928941861,160,100335584⟩), unpack 55 0x48c24a1230910488242120090048824212009004902481220908480240121090048424012009104842401200908480242120091048024012209084882421200900480242122090048024212009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a434 : G x434 [] := by decide +kernel
def c434 := ticket x434 [] a434
def x435 : Box := ⟨(67,⟨[71,9343,388111,770047,1048573,3135487,4194271,65003713],[],45671926708776037894370222149126946144212175461,156,65003714⟩), unpack 51 0x48c03e122092849424212009084802441210918480240120091048824012009084802421220910484240120090848024212009104842401200908480242120090049024412109004802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a435 : G x435 [x433] := by decide +kernel
def c435 := ticket x435 [c433] a435
def x436 : Box := ⟨(69,⟨[31,71,1531,9343,131071,770047,1048447,1048573,3104887],[],2787593881649603955899462317868566002848209,142,3104888⟩), unpack 49 0x123092049407e01f09204802481220908484240120091048824212109004802421200908484240120090048424012109004842401210910480240122090848024012109004882401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a436 : G x436 [x431,x432] := by decide +kernel
def c436 := ticket x436 [c431,c432] a436
def x437 : Box := ⟨(68,⟨[31,9343,131071,524287,770047,1048447,1163263,3104887,3135487],[],46768054154411748915901978904128142261381155456151,166,3135488⟩), unpack 56 0x9204882421220908480240121090048c24612109084842401220908480240120091048424212009004802461230918488242120090048824212109004802421200910484242120090048424012209084842401200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a437 : G x437 [] := by decide +kernel
def c437 := ticket x437 [] a437
def x438 : Box := ⟨(65,⟨[9343,388111,770047,1163263,3135487,16777183,33554167,65003713],[],95780972883557685320018209311784406479536181318691111,177,65003714⟩), unpack 38 0x246123091048424012009184882421200900484240120090848424012209184882421200900488242120090048424012109084842401220908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a438 : G x438 [] := by decide +kernel
def c438 := ticket x438 [] a438
def x439 : Box := ⟨(68,⟨[31,9343,388111,524287,770047,1048447,1163263,3135487,4194271],[],187072232266693979992242813699381673134487842437903,168,4194272⟩), unpack 53 0x123091849003e123091848c24612309084802421200900488242120090048024412209084802401200900484242121090048024412209084802401200900484242121090848024012109104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a439 : G x439 [x438] := by decide +kernel
def c439 := ticket x439 [c438] a439
def x440 : Box := ⟨(69,⟨[31,1531,9343,131071,524287,770047,1048447,1163263,3104887],[],22835971225651513653300405870673418771047224563,155,3104888⟩), unpack 44 0x92007c2461220918488242122090848024012009084842401210900480242120090048824412209104882421210908484242120090048024012209084842401200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a440 : G x440 [x437] := by decide +kernel
def c440 := ticket x440 [c437] a440
def x441 : Box := ⟨(70,⟨[31,71,1531,9343,131071,388111,524287,770047,2096893],[],348449513566206119021014467566719435157497,139,2096894⟩), unpack 42 0x246124091848c244123090848824212009004842421200900480242121090048024412209104842421210900480242120090048424012109004842401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a441 : G x441 [] := by decide +kernel
def c441 := ticket x441 [] a441
def x442 : Box := ⟨(70,⟨[31,1531,9343,131071,388111,524287,770047,1048447,1163263],[],2854497322562410360021499598173115875923957739,152,1163264⟩), unpack 37 0x125091048824412209104842401210900484240121090848024412209104882421210900480240120090848424012001f848803e1210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a442 : G x442 [x439,x440] := by decide +kernel
def c442 := ticket x442 [c439,c440] a442
def x443 : Box := ⟨(67,⟨[31,8191,9343,770047,1048573,1163263,3104887,3135487,67108351],[],374144427702945882654416304501253325049457440412997,169,67108352⟩), unpack 53 0x1230918490248120091048024012109004802461220908484244121090048024012109004802461220908480240121090048024412109004802461210910484240120090848024012109004882441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a443 : G x443 [] := by decide +kernel
def c443 := ticket x443 [] a443
def x444 : Box := ⟨(71,⟨[31,71,1531,8191,9343,131071,388111,770047,1048573],[],2722263123283911251668283338288124050681,132,1048574⟩), unpack 52 0x91849024812200f8484242120090848024212109184882421200900490246122091048424012009084802421210900480244121090048024212009004802401220900480240120091048c2401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a444 : G x444 [x443] := by decide +kernel
def c444 := ticket x444 [c443] a444
def x445 : Box := ⟨(71,⟨[31,71,1531,9343,131071,388111,524287,770047,1048447],[],174224839870202297813586842760657931345363,138,1048448⟩), unpack 40 0x928494244120090027c2441240918488242120090048424012003f817c24412209084842401200900484242120090048007e01f091048c2401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a445 : G x445 [x441,x442,x434,x435,x436] := by decide +kernel
def c445 := ticket x445 [c441,c442,c434,c435,c436] a445
def x446 : Box := ⟨(66,⟨[71,1531,1048447,1048573,1756483,67108351,260046847,397425151],[],374144420784989224090916067367142107108972090270267,169,397425152⟩), unpack 38 0x24a123092048424212009084842401210908480244121090048424012109084842401200918484244121090048024212109084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a446 : G x446 [] := by decide +kernel
def c446 := ticket x446 [] a446
def x447 : Box := ⟨(67,⟨[71,1531,776221,1048447,1048573,1756483,67108351,260046847],[],730750823684395154228864998853055511633267077457,160,260046848⟩), unpack 45 0x12409204902461210900484242120091048824012009004882421210900488244121090048024012109004802441210908480242120090848024001f09084882421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a447 : G x447 [x446] := by decide +kernel
def c447 := ticket x447 [c446] a447
def x448 : Box := ⟨(68,⟨[31,71,1531,776221,1048447,1048573,1756483,67108351],[],87112286865051856526046689443016860960561,137,67108352⟩), unpack 31 0x498242121090048c24212109084802441220900484240120090848424001f091048424412109004802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a448 : G x448 [x447] := by decide +kernel
def c448 := ticket x448 [c447] a448
def x449 : Box := ⟨(64,⟨[47,71,9343,1048447,1048573,3135487,260046847,397425151,1073733343],[],3064991083229387642525868126205844088112481995050824069,182,1073733344⟩), unpack 48 0x92848c24412009084802421220908480242120090048c246120091048c2421200908480240120090048424212109004842421200910484240120092048024412109004842401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a449 : G x449 [] := by decide +kernel
def c449 := ticket x449 [] a449
def x450 : Box := ⟨(65,⟨[47,71,9343,1048447,1048573,3135487,33554167,260046847,397425151],[],95780971440122049246122070856365283711310561067701261,177,397425152⟩), unpack 54 0x24c01f0910484242121090048424012309184842421210900490240122090848024212009084802401200908488244121090048024012109084802441210910488242121090048024212009084842421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a450 : G x450 [x449] := by decide +kernel
def c450 := ticket x450 [c449] a450
def x451 : Box := ⟨(63,⟨[31,47,71,1048447,1048573,3135487,306151423,397425151,1073733343,2147483647],[],25711008723623419574500093416293605921079482698667190581991579,205,2147483648⟩), unpack 37 0x124091848824012009084802421200920490242120090848024212109084802401230900484244121090048024012209084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a451 : G x451 [] := by decide +kernel
def c451 := ticket x451 [] a451
def x452 : Box := ⟨(64,⟨[31,47,71,1048447,1048573,3135487,306151423,397425151,1073733343],[],11972621425798181910206691979663585266444398073997157,174,1073733344⟩), unpack 56 0x9284882421210900480246122091848c242120090048024012009104842401200910488240120090048c24612009084882421200900480244121090048024001f091048c244122090048024012109084802401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a452 : G x452 [x451] := by decide +kernel
def c452 := ticket x452 [c451] a452
def x453 : Box := ⟨(66,⟨[47,71,9343,776221,1048447,1048573,3135487,33554167,260046847],[],187072210314698923490813795934617929824167557585031,168,260046848⟩), unpack 47 0x49c2461210900484242120090848024a1210908480244122090048024012109084802421200910484242120090007c2461210900488246121090048024012009084802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a453 : G x453 [x450] := by decide +kernel
def c453 := ticket x453 [c450] a453
def x454 : Box := ⟨(66,⟨[31,47,9343,776221,1048573,3135487,33554167,297758947],[],89202981188683750167666493675914946616990653,147,297758948⟩), unpack 47 0x4942481230900480240123091048024012109004802461210900480240120091848c244120090848024612309004802401210908480240121090048424212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a454 : G x454 [] := by decide +kernel
def c454 := ticket x454 [] a454
def x455 : Box := ⟨(66,⟨[31,47,71,776221,1048447,1048573,3135487,33554167,306151423],[],730750821964972995538643767629788927377115535143,160,306151424⟩), unpack 44 0x92849803e1210908484240123091048424412109084802401210900484242120090048824212209084802401210900484240120091848424012109084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a455 : G x455 [x452] := by decide +kernel
def c455 := ticket x455 [c452] a455
def x456 : Box := ⟨(67,⟨[31,47,776221,1048447,1048573,3135487,4194271,42454591],[],178405964091206605067478881678158497537377593,148,42454592⟩), unpack 45 0x123091848824012009084802401240908484240122091048c2481210910488242120090048024412009084802401200908484240121090048424012109104802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a456 : G x456 [] := by decide +kernel
def c456 := ticket x456 [] a456
def x457 : Box := ⟨(67,⟨[31,47,71,9343,776221,1048447,1048573,3135487,33554167],[],22300745372066236312471912701072494928381863,145,33554168⟩), unpack 34 0x24a05f01f807c2441230910488244120090848024012109004842401200910484240120092048c24212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a457 : G x457 [x455,x454,x453] := by decide +kernel
def c457 := ticket x457 [c455,c454,c453] a457
def x458 : Box := ⟨(69,⟨[31,47,71,9343,131071,776221,1048447,1048573,3135487],[],87112309975154312718059908018049531158319,137,3135488⟩), unpack 46 0x24412601f807c2441210900488242122090848024012009104882481220908484240120090848024212009004802441210900480242122091048424012009084802421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a458 : G x458 [x456,x457] := by decide +kernel
def c458 := ticket x458 [c456,c457] a458
def x459 : Box := ⟨(69,⟨[31,71,1531,131071,776221,1048447,1048573,1756483],[],170141187818625015636659968473754674481,128,1756484⟩), unpack 40 0x920488244123091848c242122091048424012009084802401200908480240120090048024212000f8488246122090848024012209084802401200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a459 : G x459 [x448] := by decide +kernel
def c459 := ticket x459 [c448] a459
def x460 : Box := ⟨(68,⟨[31,47,9343,524287,776221,1048447,1163263,3135487,4194271],[],22835966088743415045762910514148010021965397933,155,4194272⟩), unpack 53 0x1230918490246122091048424012009004842421210908480240123091048824012209084802401210900488244121091048424012009004842401200910488244121090048024012009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a460 : G x460 [] := by decide +kernel
def c460 := ticket x460 [] a460
def x461 : Box := ⟨(69,⟨[1531,9343,131071,524287,776221,1048447,1163263,1491967],[],356811929850481337821669892194921890995391599,149,1491968⟩), unpack 33 0x12409204882441200908480242121090048c24412109084842401210900484240120090848024012209084802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a461 : G x461 [] := by decide +kernel
def c461 := ticket x461 [] a461
def x462 : Box := ⟨(70,⟨[31,47,71,1531,9343,131071,776221,1048447,1048573],[],42535321170829683800746014630465325547,126,1048574⟩), unpack 53 0x12709184882461210918490240122090848024412109004802401200908488240120090048424012009104842401200908488242120090048007e12309184802421210908480240120090007c2421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a462 : G x462 [x458,x459] := by decide +kernel
def c462 := ticket x462 [c458,c459] a462
def x463 : Box := ⟨(70,⟨[71,1531,9343,131071,524287,776221,1048447,1491967],[],21778090611825679133040905062603602332983,135,1491968⟩), unpack 43 0x48c244123091848c246122091048424012209004802441210900480242120090048424212009004882421200900488242120090048024212109004842421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a463 : G x463 [] := by decide +kernel
def c463 := ticket x463 [] a463
def x464 : Box := ⟨(70,⟨[31,47,1531,9343,131071,524287,776221,1048447,1163263],[],348449383794783201777367081797386400088129,139,1163264⟩), unpack 41 0x12701f848824412109084842401220908480240120091848c244121090848024012109084842401210908480242120090048803e12109084802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a464 : G x464 [x460,x461] := by decide +kernel
def c464 := ticket x464 [c460,c461] a464
def x465 : Box := ⟨(68,⟨[1531,8191,9343,776221,1048573,1163263,1491967,67108351],[],2854495396595385096056589028550211781051906253,152,67108352⟩), unpack 36 0x93048c240120090048c246122090048424212009084802401220908480240121090048c242121090048424212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a465 : G x465 [] := by decide +kernel
def c465 := ticket x465 [] a465
def x466 : Box := ⟨(70,⟨[31,47,1531,8191,9343,131071,776221,1048573,1163263],[],5444521622417487694456459015688005107523,133,1163264⟩), unpack 48 0x93049003e1230920484242120091048824212009004842401210908480240120090048c244121090048024212209084802401200910484240120090048824212209004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a466 : G x466 [x465] := by decide +kernel
def c466 := ticket x466 [c465] a466
def x467 : Box := ⟨(71,⟨[31,47,71,1531,9343,131071,524287,776221,1048447],[],21267680867894540895904935347908799993,125,1048448⟩), unpack 45 0x12702f80fc03e1230918488242120090048024012209004802401230918488242123091048424012109084802401210900480240120091048024012009184882401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a467 : G x467 [x463,x464,x462] := by decide +kernel
def c467 := ticket x467 [c463,c464,c462] a467
def x468 : Box := ⟨(66,⟨[9343,388111,1048447,1048573,1163263,1491967,67108351,100335583],[],11972621527023836332012113200758915201215760407533363,174,100335584⟩), unpack 55 0x4902481220918488246120090848024012109004842401200910484240120091048424012009084802401250910484242120090048c24012109004802441210900480242120090048824612209084802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a468 : G x468 [] := by decide +kernel
def c468 := ticket x468 [] a468
def x469 : Box := ⟨(67,⟨[31,47,1531,9343,131071,1048573,1163263,2096893,6209773],[],11150373308101194868829104588020012663461977,144,6209774⟩), unpack 49 0x1230928490244120090048824212009084802421200900488246123090848024212009004842401200910484240120091048c2441210900480242120090048824212009004842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a469 : G x469 [] := by decide +kernel
def c469 := ticket x469 [] a469
def x470 : Box := ⟨(69,⟨[1531,9343,131071,388111,1048447,1048573,1163263,1491967],[],356812049245295051977833629448605168170516511,149,1491968⟩), unpack 49 0x12309084842421210910484240120092048c03e122091849024612009084802401220908480240121090048024212209084802401200908480242121090848024412109084842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a470 : G x470 [x468] := by decide +kernel
def c470 := ticket x470 [c468] a470
def x471 : Box := ⟨(69,⟨[31,47,1531,9343,131071,388111,1048573,1163263,2096893],[],696898668434492346457130173802010980889139,140,2096894⟩), unpack 46 0x24a12309284882401200918480242120090048c244120090048424012009184882421200900484240120090007c2441200900484242122091048424012009084802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a471 : G x471 [x469] := by decide +kernel
def c471 := ticket x471 [c469] a471
def x472 : Box := ⟨(69,⟨[31,1531,131071,388111,1048447,1048573,1163263,1756483],[],1393797208049525391541846955306062596047363,141,1756484⟩), unpack 26 0x248121090848824212009004842461230910484240120090848024012209104802401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a472 : G x472 [] := by decide +kernel
def c472 := ticket x472 [] a472
def x473 : Box := ⟨(69,⟨[31,1531,9343,131071,388111,1048573,1708543,2096893],[],21778089363539820738163592293845063728957,135,2096894⟩), unpack 46 0x248124091048c24c1200910480240123090048424012009104842401200908480240123090848824212009004842441210900480240120090048424212009084802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a473 : G x473 [] := by decide +kernel
def c473 := ticket x473 [] a473
def x474 : Box := ⟨(69,⟨[31,71,1531,131071,388111,1048573,1756483,2096893],[],170141325870581449471238681411394190849,128,2096894⟩), unpack 56 0x918490244123091848424612109004842401200908488242120090048024212309104842441210900480246121090048424012009104842401200908480240121090848c242120090848024012109004842401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a474 : G x474 [] := by decide +kernel
def c474 := ticket x474 [] a474
def x475 : Box := ⟨(70,⟨[31,47,1531,9343,131071,388111,1048447,1048573,1163263],[],348449500391359119023211370028035291681681,139,1163264⟩), unpack 33 0x12702f80fc03e1250918480242121090848424012009104842421210900480244121090048024212009004882401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a475 : G x475 [x471,x472,x470] := by decide +kernel
def c475 := ticket x475 [c471,c472,c470] a475
def x476 : Box := ⟨(70,⟨[71,1531,9343,131071,388111,1048447,1048573,1491967],[],21778097899113054133438601323046436566887,135,1491968⟩), unpack 19 0x48c2461230910480240121090048024212009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a476 : G x476 [] := by decide +kernel
def c476 := ticket x476 [] a476
def x477 : Box := ⟨(70,⟨[31,1531,131071,388111,524287,1048447,1163263,1756483],[],696899268640963975760676953017624562423297,140,1756484⟩), unpack 53 0x1230918490246122091048424212009004882441230910480240122090848024012109004802421200918480242120090048824212009004842421200908480240122090048024012209184842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a477 : G x477 [] := by decide +kernel
def c477 := ticket x477 [] a477
def x478 : Box := ⟨(70,⟨[1531,9343,131071,388111,524287,1048447,1163263,1491967],[],178406194764377880144064800526735723506723509,148,1491968⟩), unpack 41 0x123091848c244123091848824212009004882441210900480242120090048424212009004802421220908484242120090048024212009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a478 : G x478 [] := by decide +kernel
def c478 := ticket x478 [] a478
def x479 : Box := ⟨(71,⟨[31,47,71,1531,9343,131071,388111,1048447,1048573],[],21267687984390887916703279715756888777,125,1048574⟩), unpack 50 0x24c07f02f848c07e12309184842401210900480240121090048424012300f848c2461210900484240120090048024212009184902461210900484240120090848024212109004802421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a479 : G x479 [x474,x473,x476,x475] := by decide +kernel
def c479 := ticket x479 [c474,c473,c476,c475] a479
def x480 : Box := ⟨(72,⟨[31,47,71,1531,9343,131071,388111,524287,1048447],[],10633854133448358343372004059169015363,124,1048448⟩), unpack 41 0x12602f849007e01f091048c24612109004842401200908480242121090048024212009104842421210900480244121090848424012009104842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a480 : G x480 [x477,x478,x479] := by decide +kernel
def c480 := ticket x480 [c477,c478,c479] a480
def x481 : Box := ⟨(72,⟨[31,71,1531,8191,9343,131071,388111,524287,770047],[],1361132859721881050154266099337924678739,131,770048⟩), unpack 40 0x92849017e09f09181fc24612402f84842421200908484242120090048424412109084802401200908484240122090048007e01f09104842441200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a481 : G x481 [x444,x445,x424,x425,x426,x427] := by decide +kernel
def c481 := ticket x481 [c444,c445,c424,c425,c426,c427] a481
def x482 : Box := ⟨(72,⟨[31,47,71,1531,8191,9343,131071,524287,776221],[],166153915256492874201897974275019129,118,776222⟩), unpack 32 0x9300fc24a01f0910484240120091048824012009004882441200900480240123091048424012009084882401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a482 : G x482 [x466,x467] := by decide +kernel
def c482 := ticket x482 [c466,c467] a482
def x483 : Box := ⟨(73,⟨[31,47,8191,9343,131071,388111,434803],[],633827453954437917381992014291,100,434804⟩), unpack 50 0x24a01f0918484240122091848c2401210908484240120090048024412009084802401220918488244121090848024012009184802401200910480240120091848824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a483 : G x483 [x413] := by decide +kernel
def c483 := ticket x483 [c413] a483
def x484 : Box := ⟨(73,⟨[31,47,71,1531,8191,9343,131071,388111,524287],[],83077064655700768079416589726188739,117,524288⟩), unpack 38 0x24c05f01f807c24812309104882421210900480242120091048824612109004842401200900480242120090848024212009084802441210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a484 : G x484 [x480,x482,x481] := by decide +kernel
def c484 := ticket x484 [c480,c482,c481] a484
def x485 : Box := ⟨(74,⟨[31,47,71,127,191,8191,9343,131071,195967],[],1267654620888620281248771752023,101,195968⟩), unpack 56 0x9481fc0be1220908484242120090848007e12600f848824412209004802421200900484240123091048c2441220908480240120090048024212009104842421200908480240121090848024412009004882401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a485 : G x485 [x59,x60,x61,x62] := by decide +kernel
def c485 := ticket x485 [c59,c60,c61,c62] a485
def x486 : Box := ⟨(74,⟨[47,71,127,191,1531,8191,9343,131071,253951],[],81129990263574146839643321232019,107,253952⟩), unpack 55 0x4ac24a0df090848424212109002fc24412209104842401210900488240120090048424212004f81fc0be03f00f8490246122091048824212009004802421200908484242120090048824012009004842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a486 : G x486 [x344,x343,x340,x342,x341,x70,x69] := by decide +kernel
def c486 := ticket x486 [c344,c343,c340,c342,c341,c70,c69] a486
def x487 : Box := ⟨(74,⟨[31,47,71,127,191,1531,8191,9343,131071,524287],[],5192329919413089377271987181471693,113,524288⟩), unpack 55 0x4942441210908484242120090048c248123091048424212009084802401210900484240120090048c2421200900480240125092848824412009004802421200908480240120090848424012009004802461210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a487 : G x487 [] := by decide +kernel
def c487 := ticket x487 [] a487
def x488 : Box := ⟨(74,⟨[31,47,71,127,191,1531,9343,131071,262111],[],316914063317423096834522947219,99,262112⟩), unpack 53 0x12b09382fc13e07f091048824212109004802421200910488246121090048424012009004802441220918484240121090048024012009084800be03f00f8484240123090848024012009084842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a488 : G x488 [x408,x407,x409,x352,x350,x351] := by decide +kernel
def c488 := ticket x488 [c408,c407,c409,c352,c350,c351] a488
def x489 : Box := ⟨(74,⟨[31,47,127,191,8191,9343,131071,434803],[],39614317941446649442904169917,96,434804⟩), unpack 40 0x92049024412209084802421200900488244123091048c24212109004802401200900480240120091048c242120090848024212009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a489 : G x489 [] := by decide +kernel
def c489 := ticket x489 [] a489
def x490 : Box := ⟨(74,⟨[31,47,191,1531,8191,9343,131071,144271],[],158456537874783373776983648357,98,144272⟩), unpack 35 0x49807e12400f84942441210908480240120091048424012009084802401210900484240122090048024412109004802441220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a490 : G x490 [x27,x28] := by decide +kernel
def c490 := ticket x490 [c27,c28] a490
def x491 : Box := ⟨(74,⟨[31,47,71,1531,8191,9343,131071,388111],[],158457227922303562894782036797,98,388112⟩), unpack 31 0x49407e01f0910484244122091848824012009004802421200900484242121090048424412209084802421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a491 : G x491 [x484,x483] := by decide +kernel
def c491 := ticket x491 [c484,c483] a491
def x492 : Box := ⟨(73,⟨[47,127,191,1531,9343,140863,524221],[],309485963722285257322370177,89,524222⟩), unpack 51 0x48c246121092849c24012209084842401200918480242121090048024212009104802421200900480244124091848024012009004802401230900480240122090848024012109004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a492 : G x492 [] := by decide +kernel
def c492 := ticket x492 [] a492
def x493 : Box := ⟨(74,⟨[47,1531,8191,9343,140863,388111],[],77371734355722914305108741,87,388112⟩), unpack 50 0x246123091848824412009004842401230910488242120090048424212009084802401210900488244122091048024012209004802421200908480242122091048424012009084802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a493 : G x493 [] := by decide +kernel
def c493 := ticket x493 [] a493
def x494 : Box := ⟨(74,⟨[47,127,191,1531,9343,140863,262111],[],154743277047680102632332107,88,262112⟩), unpack 34 0x2481250918484240120090048c24412009084802421200900484242120090848424012000f848c24412109004802441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a494 : G x494 [x492] := by decide +kernel
def c494 := ticket x494 [c492] a494
def x495 : Box := ⟨(73,⟨[47,191,1531,8191,9343,144271,253951,524287],[],5192313097786547799043002538600709,113,524288⟩), unpack 54 0x2481230918480244122090848424212009004842401210900488240121090048024612409084802461210908480242120090048c24212009084802401200910484242122090848024012009084842401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a495 : G x495 [] := by decide +kernel
def c495 := ticket x495 [] a495
def x496 : Box := ⟨(74,⟨[31,47,191,1531,9343,144271,262111],[],38685825749345753362131707,86,262112⟩), unpack 53 0x1230920494244121090848024212209104842401200900488246121090048424212009004802401210900484240120090848024212009284842421200910488242120090048024612209004802401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a496 : G x496 [] := by decide +kernel
def c496 := ticket x496 [] a496
def x497 : Box := ⟨(74,⟨[47,191,1531,8191,9343,144271,253951],[],9903570177758647075061946107,94,253952⟩), unpack 42 0x24a12309084802441210900480240124092048424212009004802421200910488242121091048424212009004802401220910484240120090848024001f0908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a497 : G x497 [x495] := by decide +kernel
def c497 := ticket x497 [c495] a497
def x498 : Box := ⟨(68,⟨[47,191,9343,195967,262111,1048573,16252861,590938111],[],11150372609615466775840806308313299473578617,144,590938112⟩), unpack 28 0x930484240123091048424212009004842401200920488242121090048024212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a498 : G x498 [] := by decide +kernel
def c498 := ticket x498 [] a498
def x499 : Box := ⟨(70,⟨[47,71,127,191,9343,195967,262111,1048573,8126431],[],85070597187350391456506113120542528229,127,8126432⟩), unpack 55 0x48c25001f0910484242120090848024412209104842401200900488240120091048824212109004802401220908480242120091048424212109004842401220918484240121090048424012009104802401210910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a499 : G x499 [x498] := by decide +kernel
def c499 := ticket x499 [c498] a499
def x500 : Box := ⟨(72,⟨[47,71,127,191,9343,195967,253951,262111,524287],[],1329229512275308288583160047279656471,121,524288⟩), unpack 30 0x24c12300f8484240120090848824212309084802421200900480242120091048424412109084802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a500 : G x500 [x499] := by decide +kernel
def c500 := ticket x500 [c499] a500
def x501 : Box := ⟨(71,⟨[47,71,9343,195967,388111,507901,1048447],[],324518996348954255094021618025493,109,1048448⟩), unpack 30 0x24a122091048c244121090848024012009084802401210910488242120090048424012209004802441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a501 : G x501 [] := by decide +kernel
def c501 := ticket x501 [] a501
def x502 : Box := ⟨(68,⟨[71,9343,195967,388111,524287,770047,1048447,260045791],[],1427247692931347669194416049012097283390561481,151,260045792⟩), unpack 51 0x48c246123090848824212009004842461230910484240121090048424012009084842401200900484242121090048424012109004882461220910484244121090848024012009084802441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a502 : G x502 [] := by decide +kernel
def c502 := ticket x502 [] a502
def x503 : Box := ⟨(68,⟨[71,8191,9343,195967,388111,770047,1048573,260045791],[],22300745204608210253392044314819615953635547,145,260045792⟩), unpack 54 0x246125091048024212109004942441200928484240120091048024012009004882401200910484242120090048c244120091048424012009084802401210900488242121090048024012009084882421200900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a503 : G x503 [] := by decide +kernel
def c503 := ticket x503 [] a503
def x504 : Box := ⟨(68,⟨[71,8191,195967,388111,770047,1048573,8126431,306151423],[],22835963102743549028071306317973216649652819547,155,306151424⟩), unpack 37 0x125091048c248120090048024212109004882401200900484242120090048c2421210900484240120091848824212109004842401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a504 : G x504 [] := by decide +kernel
def c504 := ticket x504 [] a504
def x505 : Box := ⟨(70,⟨[71,8191,9343,195967,253951,388111,770047,1048573],[],21778074252528315684444833201675455270267,135,1048574⟩), unpack 35 0x48825003f00f84942461200908480240121090048824212009004842401200918484240121090048024212009104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a505 : G x505 [x504,x503] := by decide +kernel
def c505 := ticket x505 [c504,c503] a505
def x506 : Box := ⟨(68,⟨[47,71,9343,195967,524287,1048447,8126431,99356287],[],696898290428254935384295369509375067727657,140,99356288⟩), unpack 23 0x49424412209104802401210900484242120090848024612109004842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a506 : G x506 [] := by decide +kernel
def c506 := ticket x506 [] a506
def x507 : Box := ⟨(67,⟨[47,71,8191,9343,195967,1048573,99356287,260045791],[],348449143914110427457614896340876142511099,139,260045792⟩), unpack 45 0x12409104802441230908480244121090048024012009184882421210900480240122092048424012209004842401210900480242120090848c24212209084802401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a507 : G x507 [] := by decide +kernel
def c507 := ticket x507 [] a507
def x508 : Box := ⟨(68,⟨[71,9343,195967,776221,1048573,8126431,98554111],[],21778071576594866553178507226711347355071,135,98554112⟩), unpack 50 0x248123091048424212109004842401210910488242120090048424012009284802461200900480244120090048424012009184882441210908480240121090048824412109004802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a508 : G x508 [] := by decide +kernel
def c508 := ticket x508 [] a508
def x509 : Box := ⟨(68,⟨[47,8191,9343,776221,1048573,8126431,222618511],[],1361129481233986173417011227844751917431,131,222618512⟩), unpack 49 0x1230918490246121090048c2441210908480240121090048024012209084802401210900480248122090848424212009004882421200900484240120090048424612209084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a509 : G x509 [] := by decide +kernel
def c509 := ticket x509 [] a509
def x510 : Box := ⟨(68,⟨[47,71,8191,9343,195967,1048573,8126431,99356287],[],10889035789189482844253429503445731416059,134,99356288⟩), unpack 48 0x94007c24c12009004882441210900484240122090848024212009104842401200908480240124090848024412109004802421200900488242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a510 : G x510 [x507] := by decide +kernel
def c510 := ticket x510 [c507] a510
def x511 : Box := ⟨(70,⟨[47,71,9343,195967,253951,524287,776221,1048447],[],170141206835786887643058937621017571451,128,1048448⟩), unpack 47 0x48c24a01f09184882441230910484240120090848424012009004842401210908480240123091048824212109084802401200908484240120091048424012009084802441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a511 : G x511 [x506] := by decide +kernel
def c511 := ticket x511 [c506] a511
def x512 : Box := ⟨(70,⟨[47,8191,9343,195967,253951,524287,776221,1163263],[],21778076525184936226173984687786915723859,135,1163264⟩), unpack 36 0x91048824212109084842401220910488244122091048424012009104842401200908480244122090848024012009084802421210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a512 : G x512 [] := by decide +kernel
def c512 := ticket x512 [] a512
def x513 : Box := ⟨(70,⟨[47,71,9343,195967,253951,388111,1048447,1048573],[],170141263767677320154294809749929384939,128,1048574⟩), unpack 21 0x12209084882441210900480246121091848824212009004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a513 : G x513 [] := by decide +kernel
def c513 := ticket x513 [] a513
def x514 : Box := ⟨(71,⟨[71,8191,9343,195967,253951,388111,524287,770047],[],10889047510888906204194203231255067045673,134,770048⟩), unpack 53 0x124091849807e121091048024212009104842401220908484242120090048424012109004802441220908484240120090048003e12209104882421200900488244121091048424012009004842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a514 : G x514 [x505,x502] := by decide +kernel
def c514 := ticket x514 [c505,c502] a514
def x515 : Box := ⟨(71,⟨[47,71,9343,195967,253951,388111,524287,1048447],[],85070713013747482675726690387184514041,127,1048448⟩), unpack 50 0x24c01f091848824412109004802401220910484240120091048024012009104882421210900484242120091048424212109004802441220908480242120091048424212109004802421220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a515 : G x515 [x513] := by decide +kernel
def c515 := ticket x515 [c513] a515
def x516 : Box := ⟨(71,⟨[47,71,8191,9343,195967,253951,524287,776221],[],1329229446211330087915074160213873403,121,776222⟩), unpack 31 0x49413e12209301fc0be03f0910484246122090848024012009104842401200908480242120090048424001f0908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a516 : G x516 [x512,x509,x510,x508,x511] := by decide +kernel
def c516 := ticket x516 [c512,c509,c510,c508,c511] a516
def x517 : Box := ⟨(72,⟨[47,71,8191,9343,195967,253951,388111,524287],[],664615579324091375717491986682615673,120,524288⟩), unpack 36 0x93817c07e01f09204882441210908480242121090048024212209084802401210910484240120090048824212209084802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a517 : G x517 [x515,x516,x514] := by decide +kernel
def c517 := ticket x517 [c515,c516,c514] a517
def x518 : Box := ⟨(72,⟨[47,71,8191,9343,195967,388111,507901],[],2535307077128633401092407220629,102,507902⟩), unpack 34 0x24e121091048824212209084842401200910484242120090048024612109004802401240908480240120090007c2441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a518 : G x518 [x501] := by decide +kernel
def c518 := ticket x518 [c501] a518
def x519 : Box := ⟨(71,⟨[47,71,127,191,9343,195967,507901,524287,1048447],[],10633845588834825560505645736375265317,124,1048448⟩), unpack 49 0x126093048024212309084882421200900484240121090848024412309004842421200900480242123090048024012109004802441210908480240121090048824412109084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a519 : G x519 [] := by decide +kernel
def c519 := ticket x519 [] a519
def x520 : Box := ⟨(73,⟨[47,71,8191,9343,195967,253951,388111],[],1267656034431697478132190931079,101,388112⟩), unpack 56 0x9280fc03e1230910484242121090048024412209104882421210900480240121090848024212009004882461220910484248120090848424012209084842401200900480242120090848024212009004842441210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a520 : G x520 [x517,x518] := by decide +kernel
def c520 := ticket x520 [c517,c518] a520
def x521 : Box := ⟨(73,⟨[47,71,127,191,9343,195967,253951,262111],[],2535308928650354268908365165033,102,262112⟩), unpack 42 0x2501220908488242120091048424412109004802401200920480240121090048024a12109084802421200910484242120090048424012000f84882401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a521 : G x521 [x500] := by decide +kernel
def c521 := ticket x521 [c500] a521
def x522 : Box := ⟨(73,⟨[47,71,127,191,8191,9343,195967,253951,524287],[],41538580735059002452337612489623351,116,524288⟩), unpack 38 0x246124091848c24412109004802441220908480240120090048424012009104802401200900490246121090848024012109004802401200918480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a522 : G x522 [] := by decide +kernel
def c522 := ticket x522 [] a522
def x523 : Box := ⟨(71,⟨[31,47,71,9343,195967,262111,388111,1048573],[],5192304898210141032105885461813867,113,1048574⟩), unpack 30 0x24a1230910488244123091048424012009084802401210908480240121090848024012109004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a523 : G x523 [] := by decide +kernel
def c523 := ticket x523 [] a523
def x524 : Box := ⟨(72,⟨[31,47,71,9343,195967,388111,524221],[],9903545091143160546853286069,94,524222⟩), unpack 50 0x24e12309184902401210900484240120091048824212009004842401210900484242120090848c244120090048024012209084842421210900480248120090048024012309084802421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a524 : G x524 [] := by decide +kernel
def c524 := ticket x524 [] a524
def x525 : Box := ⟨(73,⟨[31,47,71,127,191,9343,195967,524221],[],618973163027741149787097403,90,524222⟩), unpack 38 0x246127091048024012309184882421200900484244120090048024012009284882401200908480240121090048024212009084802401200900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a525 : G x525 [] := by decide +kernel
def c525 := ticket x525 [] a525
def x526 : Box := ⟨(73,⟨[31,47,71,9343,195967,262111,388111],[],4951781991535297048565894279,93,388112⟩), unpack 37 0x12401f849c2461200908484242121090048024a120090048024012000f848c2421200908480240121090048424012109004882421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a526 : G x526 [x523,x524] := by decide +kernel
def c526 := ticket x526 [c523,c524] a526
def x527 : Box := ⟨(74,⟨[47,71,127,191,8191,9343,195967,253951],[],79228706290751062781143939273,97,253952⟩), unpack 43 0x4980fe05f09184982481220908480242121090048424012009000fc2481210900480242121090048024212009004802461220900480240120091848024012000f8484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a527 : G x527 [x522,x519,x520,x521] := by decide +kernel
def c527 := ticket x527 [c522,c519,c520,c521] a527
def x528 : Box := ⟨(74,⟨[31,47,71,8191,9343,195967,388111],[],154743777608210331213887399,88,388112⟩), unpack 37 0x122091848c24412209084842401200908480244121090848424012009004882441220910480240120090848024212109004842421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a528 : G x528 [] := by decide +kernel
def c528 := ticket x528 [] a528
def x529 : Box := ⟨(71,⟨[47,9343,253951,262111,388111,434803,524287],[],664614906618624282314067107231772307,120,524288⟩), unpack 29 0x1250910488246121090048424012009084802401220908484240120091048424012009084882421210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a529 : G x529 [] := by decide +kernel
def c529 := ticket x529 [] a529
def x530 : Box := ⟨(70,⟨[47,71,1531,9343,262111,507901,524287,776221],[],664614270390871245298784627450525909,120,776222⟩), unpack 29 0x122091048c244122091048424212009004802401220910484242121090848024012109004882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a530 : G x530 [] := by decide +kernel
def c530 := ticket x530 [] a530
def x531 : Box := ⟨(70,⟨[71,1531,9343,262111,388111,507901,524287,770047],[],5444520046804900610478287448117166955719,133,770048⟩), unpack 21 0x12209104802401220910488244123090048424012009104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a531 : G x531 [] := by decide +kernel
def c531 := ticket x531 [] a531
def x532 : Box := ⟨(71,⟨[47,71,1531,9343,262111,388111,507901,524287],[],332307563304357173902994895196665719,119,524288⟩), unpack 39 0x49c07e01f092848024012309004842421200900480240123090048c24412109084882421200900480242121090048024012109084842401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a532 : G x532 [x530,x531] := by decide +kernel
def c532 := ticket x532 [c530,c531] a532
def x533 : Box := ⟨(66,⟨[71,9343,388111,524221,524287,770047,100335583,260045791],[],365375411225005114133459402480826071640853654267,159,260045792⟩), unpack 35 0x48824812309084882461230908480246120090848024012009084882401200900480242122090848024212009004842401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a533 : G x533 [] := by decide +kernel
def c533 := ticket x533 [] a533
def x534 : Box := ⟨(67,⟨[71,9343,388111,524221,524287,770047,8126431,100335583],[],11417981644688990696460388491970100351251037947,154,100335584⟩), unpack 33 0x123092048424612209004802461210908488242120090048424212009004842421200910480240122090848024012000f8484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a534 : G x534 [x533] := by decide +kernel
def c534 := ticket x534 [c533] a534
def x535 : Box := ⟨(69,⟨[71,1531,9343,253951,524221,524287,770047,3104887],[],43556149015963152958611897305746237041103,136,3104888⟩), unpack 54 0x24612209204942421210900488242120090048824212209004802421210900484240121090048c2421210900484244122090048424212109004842401220908480240122090848424012009004842401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a535 : G x535 [] := by decide +kernel
def c535 := ticket x535 [] a535
def x536 : Box := ⟨(66,⟨[47,71,9343,524221,524287,776221,65011447,100335583],[],11150372643551172760755195620872114289331929,144,100335584⟩), unpack 40 0x920498240120090048024012009204902461220920480242121090048424012009004802421200908480242120090048c24212009084802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a536 : G x536 [] := by decide +kernel
def c536 := ticket x536 [] a536
def x537 : Box := ⟨(69,⟨[47,71,9343,253951,524221,524287,776221,3135487],[],1361129675086411717526485248791118087473,131,3135488⟩), unpack 44 0x9104902441210908480242120091848c24a12009084802421200900484242120090848024001f09084802441220908484242120090048024212109084802441210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a537 : G x537 [x536] := by decide +kernel
def c537 := ticket x537 [c536] a537
def x538 : Box := ⟨(68,⟨[47,71,9343,253951,524221,1048573,3104887,3135487],[],10889037537268298830980292201912339383449,134,3135488⟩), unpack 44 0x9104902481240910480240120090848024012509104802401210900480242120090048024212109004842401210900480244122091848824212009004842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a538 : G x538 [] := by decide +kernel
def c538 := ticket x538 [] a538
def x539 : Box := ⟨(69,⟨[47,1531,9343,253951,524221,524287,1163263,3104887],[],43556168135841941098353047670969697571959,136,3104888⟩), unpack 54 0x2481220910488244122090848424212009004842401210900480244121091048424212109004842401200910488244121090848024612209084802401220908484240120090048024212109004842441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a539 : G x539 [] := by decide +kernel
def c539 := ticket x539 [] a539
def x540 : Box := ⟨(70,⟨[71,1531,9343,253951,388111,524221,524287,770047],[],5444520380527367101578840735662997656359,133,770048⟩), unpack 51 0x48c07e123092049424412209104842401200908480240122091848824012009004802441200900488242120090048424012000f84882441210908480240121090048024412209104842401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a540 : G x540 [x534,x535] := by decide +kernel
def c540 := ticket x540 [c534,c535] a540
def x541 : Box := ⟨(70,⟨[47,1531,9343,253951,388111,524221,524287,1163263],[],5444522770512985368428190682826048192527,133,1163264⟩), unpack 36 0x92048c242121090048c24412109184842461220908480240121090048024212009004802421210900484242120090848424001f0908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a541 : G x541 [x539] := by decide +kernel
def c541 := ticket x541 [c539] a541
def x542 : Box := ⟨(70,⟨[47,71,1531,9343,253951,388111,524221,1048573],[],664614533518748700867376647462646661,120,1048574⟩), unpack 26 0x24c1210908480242121090049003e1220908484240121090048424412109004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a542 : G x542 [x538] := by decide +kernel
def c542 := ticket x542 [c538] a542
def x543 : Box := ⟨(71,⟨[47,71,1531,9343,253951,388111,524221,524287],[],332307583673186511698903462484966359,119,524288⟩), unpack 44 0x9381fc24605f090848824412209084842401200900484242120090848424003f00f848824412209084842421200900484240120091048824412109084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a543 : G x543 [x541,x542,x537,x540] := by decide +kernel
def c543 := ticket x543 [c541,c542,c537,c540] a543
def x544 : Box := ⟨(64,⟨[71,1531,9343,262111,770047,8126431,2147477503,2147483647,12717604831],[],25108406941960598765819428125875176570678619155611380145667,195,12717604832⟩), unpack 54 0x2481270918484240121090048024812009004802401240920480244121090048024412109004802401210900488242120090048424012309084802441210900480242120090848024212009004842401210900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a544 : G x544 [] := by decide +kernel
def c544 := ticket x544 [] a544
def x545 : Box := ⟨(69,⟨[71,1531,9343,253951,262111,770047,776221,1048573],[],10889037119998939895736086273625335262661,134,1048574⟩), unpack 41 0x122093048024c12109104802401210910480240123091807c240120090048424012209084802441210908480240121090048024412109004802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a545 : G x545 [x544] := by decide +kernel
def c545 := ticket x545 [c544] a545
def x546 : Box := ⟨(71,⟨[71,1531,9343,253951,262111,388111,524287,770047],[],2722265383226556582742643892681453010669,132,770048⟩), unpack 51 0x49024601f091048824212109004882441220908488242120090048024212109004842401200908480246123091048424012109004842421210908484240120090848824212009004802421210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a546 : G x546 [x545] := by decide +kernel
def c546 := ticket x546 [c545] a546
def x547 : Box := ⟨(72,⟨[47,71,1531,9343,262111,388111,507901],[],633827585471997539330547763337,100,507902⟩), unpack 42 0x24a126091048024212009104802401230900488242121090848424212009084802401210908480242121090048003e122091048024012109084802421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a547 : G x547 [x532] := by decide +kernel
def c547 := ticket x547 [c532] a547
def x548 : Box := ⟨(72,⟨[47,71,1531,9343,253951,262111,388111,524287],[],166154108790305214342636570178220669,118,524288⟩), unpack 39 0x49003e123092048c24212109004842401200908484240121090848024012109084842401200918488244121091048424012009004802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a548 : G x548 [x546] := by decide +kernel
def c548 := ticket x548 [c546] a548
def x549 : Box := ⟨(72,⟨[47,9343,253951,262111,388111,434803],[],1267654751345397239134418948461,101,434804⟩), unpack 38 0x24a1240910484240121090848024612209084882421200900484240121090048024212009004902421200908480242122090848024012000f8484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a549 : G x549 [x529] := by decide +kernel
def c549 := ticket x549 [c529] a549
def x550 : Box := ⟨(70,⟨[47,127,191,9343,434803,507901,524221,524287],[],166153510672043161906074789576620549,118,524288⟩), unpack 56 0x9084942421200918484240121090048024a1240918480240121090048c244121090048024412109004802401210908480242120090848024412109004802421200900488244121090848024012309104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a550 : G x550 [] := by decide +kernel
def c550 := ticket x550 [] a550
def x551 : Box := ⟨(70,⟨[71,127,191,1531,9343,507901,524221,524287,770047],[],680565461140970884515864242233228559483,130,770048⟩), unpack 35 0x494242123092048c2421200908480240122090848424012109004842401200908484240120090848024412109004802441210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a551 : G x551 [] := by decide +kernel
def c551 := ticket x551 [] a551
def x552 : Box := ⟨(72,⟨[47,71,127,191,1531,9343,507901,524221],[],79228501186943205227984130709,97,524222⟩), unpack 49 0x126093807c24c12209004802421200908480246120090848024212009084802421200910484242122090848024012109004882401200900484242121090048024612109004802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a552 : G x552 [x551] := by decide +kernel
def c552 := ticket x552 [c551] a552
def x553 : Box := ⟨(73,⟨[47,71,127,191,1531,9343,253951,524221],[],39614328589479866963939425159,96,524222⟩), unpack 32 0x9104982481230910484240121090048024212109004842401200900490244121090048024012009004842401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a553 : G x553 [] := by decide +kernel
def c553 := ticket x553 [] a553
def x554 : Box := ⟨(73,⟨[47,71,127,191,1531,9343,262111,507901],[],39614326161315304929623476519,96,507902⟩), unpack 30 0x24601f0930490246122090048024012109004842401200900490244121090048024012009004842401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a554 : G x554 [x552] := by decide +kernel
def c554 := ticket x554 [c552] a554
def x555 : Box := ⟨(73,⟨[47,71,1531,9343,253951,262111,388111],[],316914416703647457103907917187,99,388112⟩), unpack 27 0x4940fe05f09200fc2441220908484242120090048424212109084802421210908484240121090007c242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a555 : G x555 [x548,x543,x547,x549] := by decide +kernel
def c555 := ticket x555 [c548,c543,c547,c549] a555
def x556 : Box := ⟨(70,⟨[8191,9343,388111,434803,507901,524287,770047],[],680566037098460811219935059926945785417,130,770048⟩), unpack 24 0x92048024612209104842401200910488242120090048424012109104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a556 : G x556 [] := by decide +kernel
def c556 := ticket x556 [] a556
def x557 : Box := ⟨(72,⟨[47,8191,9343,388111,434803,507901],[],79228568237434715308504581991,97,507902⟩), unpack 50 0x24612400f848824612309104842461230900480240121090848024012109004842401200900480242120091848c24412009084802421200900488242120090048424012109084802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a557 : G x557 [x556] := by decide +kernel
def c557 := ticket x557 [c556] a557
def x558 : Box := ⟨(71,⟨[71,1531,8191,9343,388111,507901,524287,770047],[],170141900581734230537549559108651352039,128,770048⟩), unpack 37 0x123091848c246120090848024012209084802401200908484240120091048c2441220908484240120090848024212009004882421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a558 : G x558 [] := by decide +kernel
def c558 := ticket x558 [] a558
def x559 : Box := ⟨(73,⟨[47,71,1531,8191,9343,388111,507901],[],19807187613648919139816782697,95,507902⟩), unpack 37 0x123091807c24412209184882441210900480242120090848024212009084842401210900484242122091048424012009084802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a559 : G x559 [x558] := by decide +kernel
def c559 := ticket x559 [c558] a559
def x560 : Box := ⟨(74,⟨[47,71,1531,8191,9343,253951,388111],[],9903613305887873157319264547,94,388112⟩), unpack 41 0x12309180fc24612209104882441210908484240120090048024212209084802401210908484242120090048424212000f848c24412109084842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a560 : G x560 [x559,x557] := by decide +kernel
def c560 := ticket x560 [c559,c557] a560
def x561 : Box := ⟨(74,⟨[47,71,127,191,1531,9343,253951,262111],[],19807202078736176936416371469,95,262112⟩), unpack 38 0x24a07f091848c24405f090048c240121090048024012209184842401210908480240120091048424012001f807c24412209184842401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a561 : G x561 [x553,x554,x550,x555] := by decide +kernel
def c561 := ticket x561 [c553,c554,c550,c555] a561
def x562 : Box := ⟨(75,⟨[31,127,191,1531,8191,9343,106783],[],2417867450349492114087931,82,106784⟩), unpack 54 0x24c05f093048824212109084802401210900488242122090848424012009000fc244121090848424012109004802481200908480242120090848003e1230910488244121090048424012009084802421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a562 : G x562 [x26,x24,x25] := by decide +kernel
def c562 := ticket x562 [c26,c24,c25] a562
def x563 : Box := ⟨(75,⟨[31,47,71,127,191,1531,9343,262111],[],2417880868517239487258989,82,262112⟩), unpack 49 0x124091848824412409104802421200910488240120090048824012009004802441210908480242120090848824412109084802421200908484242120090848424012209084842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a563 : G x563 [] := by decide +kernel
def c563 := ticket x563 [] a563
def x564 : Box := ⟨(75,⟨[31,47,191,1531,8191,9343,144271],[],1208936666957476282144667,81,144272⟩), unpack 46 0x24812509184802421200900498242120090049024812209104842401200900484240120090048024012009104802401200900484242120090848024212001f807c2461210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a564 : G x564 [x496,x497] := by decide +kernel
def c564 := ticket x564 [c496,c497] a564
def x565 : Box := ⟨(75,⟨[31,47,71,127,191,1531,8191,9343,131071],[],9903602262526229674342463539,94,131072⟩), unpack 39 0x4ac24a122090848824812009004802401200900484242121090048824212209104802421200900480242120090037c17e09f03f817c07e01f0900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a565 : G x565 [x487,x489,x491,x488,x486,x485,x490] := by decide +kernel
def c565 := ticket x565 [c487,c489,c491,c488,c486,c485,c490] a565
def x566 : Box := ⟨(75,⟨[31,47,71,127,191,8191,9343,195967],[],9671511019894715697971113,84,195968⟩), unpack 31 0x4900fe12402f80fc24a1210908480246122090048024012009204842401210900480240120090048003e1230900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a566 : G x566 [x528,x525,x526,x527] := by decide +kernel
def c566 := ticket x566 [c528,c525,c526,c527] a566
def x567 : Box := ⟨(75,⟨[47,127,191,1531,8191,9343,140863],[],4835745856898595330457067,83,140864⟩), unpack 27 0x490248123090048424212009004902401220900480242120090048424212009000fc03e1220908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a567 : G x567 [x493,x494] := by decide +kernel
def c567 := ticket x567 [c493,c494] a567
def x568 : Box := ⟨(73,⟨[31,191,8191,13723,36067,131071,195967],[],158457846931384312257358799599,98,195968⟩), unpack 42 0x24612409004882441220908488244123092048c2401210900480240120090048424012009004842401200908480240121090848424012009104842421210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a568 : G x568 [] := by decide +kernel
def c568 := ticket x568 [] a568
def x569 : Box := ⟨(74,⟨[31,191,1531,8191,13723,36067,131071],[],1237958246296312042670532907,91,131072⟩), unpack 34 0x24801f091848c2441210918484240121091848024212009004842401210908480242121090848024012109084802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a569 : G x569 [x568] := by decide +kernel
def c569 := ticket x569 [c568] a569
def x570 : Box := ⟨(74,⟨[191,1531,8191,13723,36067,63487],[],19342940500018079994817909,85,63488⟩), unpack 17 0x1230908484240122091048424012009104842401200908484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a570 : G x570 [] := by decide +kernel
def c570 := ticket x570 [] a570
def x571 : Box := ⟨(71,⟨[71,127,191,13723,48991,63487,131071,262111,524287],[],340282553338957738172926502260341802883,129,524288⟩), unpack 34 0x24612209004802441250908488242120090048c24212109004842401200910480240121090048024412109004802421210910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a571 : G x571 [] := by decide +kernel
def c571 := ticket x571 [] a571
def x572 : Box := ⟨(68,⟨[48991,63487,131071,388111,524287,2096893,3897331],[],174224589138117104265417115710484222369769,138,3897332⟩), unpack 56 0x91848824212209084802401210900488246121091848c244121090848024012109004802441210900480240121091848c246122090848024012109004802441210900480242120091048824212009004802401200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a572 : G x572 [] := by decide +kernel
def c572 := ticket x572 [] a572
def x573 : Box := ⟨(69,⟨[71,13723,48991,63487,131071,524287,1048447,3104887],[],174224660815678581738210651642876216229381,138,3104888⟩), unpack 49 0x123091848024612209104842421200900480244122091048824212009004842401220910488242120090048424012109084802401210908480244121090048024412209104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a573 : G x573 [] := by decide +kernel
def c573 := ticket x573 [] a573
def x574 : Box := ⟨(68,⟨[8191,48991,63487,131071,1048573,3104887,3897331],[],10889038508254674848027159325085239252929,134,3897332⟩), unpack 54 0x2441200910488244122092048c244121090848024012109004802441210900480242120090048c2441210900480242120090048824412309104842401200908480240122090848024012109104842401200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a574 : G x574 [] := by decide +kernel
def c574 := ticket x574 [] a574
def x575 : Box := ⟨(70,⟨[71,13723,48991,63487,131071,388111,524287,1048447],[],21778089616090321495435638791288807340493,135,1048448⟩), unpack 22 0x2481230910484244121090048024003f0910488242120090848024212000f8484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a575 : G x575 [x573,x572] := by decide +kernel
def c575 := ticket x575 [c573,c572] a575
def x576 : Box := ⟨(71,⟨[71,8191,13723,48991,63487,131071,388111,524287],[],170141487405081824230612818139063415629,128,524288⟩), unpack 41 0x125091048c244122091048824012009004802401220908480240120090848007e123091807c2421210908480240121090048024412109084842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a576 : G x576 [x574,x575] := by decide +kernel
def c576 := ticket x576 [c574,c575] a576
def x577 : Box := ⟨(72,⟨[71,127,191,13723,48991,63487,131071,262111],[],649038700824086308020085377398909,110,262112⟩), unpack 37 0x12409184842401210920484244121090048024612209084802441210900480244122090848024012009004882421200900484240121090007c240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a577 : G x577 [x571] := by decide +kernel
def c577 := ticket x577 [c571] a577
def x578 : Box := ⟨(73,⟨[71,127,191,8191,13723,48991,63487,131071],[],20282536781936244373538383838429,105,131072⟩), unpack 41 0x12401f848c03e122091048824212009004842421200900484244121090048024412309184882421210900480242122090848424012009084802401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a578 : G x578 [x576,x577] := by decide +kernel
def c578 := ticket x578 [c576,c577] a578
def x579 : Box := ⟨(73,⟨[71,127,191,8191,13723,48991,131071,253951],[],81131105554042421202835952465117,107,253952⟩), unpack 26 0x248124091848824212109084802401210900480244121090048024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a579 : G x579 [] := by decide +kernel
def c579 := ticket x579 [] a579
def x580 : Box := ⟨(74,⟨[31,71,127,191,8191,13723,48991,131071],[],9903738406918323051643484477,94,131072⟩), unpack 44 0x92848c2461220908484240120090848024012109004802461230918488242121090848024012109004802421200900488242120090048003e12309104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a580 : G x580 [x579] := by decide +kernel
def c580 := ticket x580 [c579] a580
def x581 : Box := ⟨(75,⟨[31,71,127,191,8191,13723,48991],[],75560104118518383560387,77,48992⟩), unpack 51 0x49824a03f091048824012109004842401230910484244122090848024012109084802421200908480240121090048003e1220908480240122090848c244121090048024212009004802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a581 : G x581 [x580,x578] := by decide +kernel
def c581 := ticket x581 [c580,c578] a581
def x582 : Box := ⟨(75,⟨[31,191,1531,8191,13723,36067],[],9444943933412517205717,74,36068⟩), unpack 46 0x24c122091048824212009004802441210910484244120090048024003f00f8488246123091048424012009084802401210900480244121090048024212309104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a582 : G x582 [x569,x570] := by decide +kernel
def c582 := ticket x582 [c569,c570] a582
def x583 : Box := ⟨(75,⟨[71,127,191,1531,8191,13723,63487],[],4835869201449053908372559,83,63488⟩), unpack 34 0x24812409104882441210900480240122090848024012209184882421200900484240120090048424012009104842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a583 : G x583 [] := by decide +kernel
def c583 := ticket x583 [] a583
def x584 : Box := ⟨(71,⟨[47,191,16381,18541,131071,260046847,3561913231],[],85070591756002939914946528184915801543,127,3561913232⟩), unpack 40 0x920484244123092048424012209004802421200900484240120090048424412209084802421200908480244121091048824212009084842401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a584 : G x584 [] := by decide +kernel
def c584 := ticket x584 [] a584
def x585 : Box := ⟨(72,⟨[47,71,191,16381,18541,131071,3135487,260046847],[],5316911986242896127028595796286687681,123,260046848⟩), unpack 55 0x4a4246122090048c2421200908480240121090848424412009004802401230918484246121090048424012109004882401210900480242120090848024412209004802421200908484242122090848024001f0908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a585 : G x585 [x584] := by decide +kernel
def c585 := ticket x585 [c584] a585
def x586 : Box := ⟨(71,⟨[31,71,191,18541,4194271,18420991,33548287],[],5192296862920679820522039854667269,113,33548288⟩), unpack 48 0x93848824212209084802401210900484240125090848024212009104802421200908480242121090049424012209084802401220900488242122090048024012009004802441200900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a586 : G x586 [] := by decide +kernel
def c586 := ticket x586 [] a586
def x587 : Box := ⟨(72,⟨[31,71,191,16381,18541,4194271,18420991],[],2535301278169691827781595372047,102,18420992⟩), unpack 47 0x49803e12709004942421200910480244120090048424012009004942401230900480242120090848024012009004882401200900480242122091048c24212009004802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a587 : G x587 [x586] := by decide +kernel
def c587 := ticket x587 [c586] a587
def x588 : Box := ⟨(72,⟨[31,47,71,191,1531,18541,4194271,33548287],[],20282410721832683043236078983063,105,33548288⟩), unpack 38 0x24812509184802441210908480240120091048c244121090848024012109004802401220908484240120091048824212009004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a588 : G x588 [] := by decide +kernel
def c588 := ticket x588 [] a588
def x589 : Box := ⟨(73,⟨[31,47,71,191,1531,16381,18541,4194271],[],9903521155471848113474473669,94,4194272⟩), unpack 52 0x930488240121090848007e12209104842441210900480244121090048024612109184882441200908480240121090048024212109104882441200900480240122090848424012000f84902421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a589 : G x589 [x588,x587] := by decide +kernel
def c589 := ticket x589 [c588,c587] a589
def x590 : Box := ⟨(73,⟨[31,47,71,191,16381,18541,131071,3135487],[],633825302921399312093510865313,100,3135488⟩), unpack 45 0x12a00f84942441210908480240121090048824612209004802401200908480242120091048424012009104842401210900484240122090848024012109084802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a590 : G x590 [x585] := by decide +kernel
def c590 := ticket x590 [c585] a590
def x591 : Box := ⟨(73,⟨[31,71,191,16381,18541,131071,4605247],[],19807042732374794469782386799,95,4605248⟩), unpack 34 0x24812509284802461210900484240120090048424212009004802421200900480244121091048424012009104802401230900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a591 : G x591 [] := by decide +kernel
def c591 := ticket x591 [] a591
def x592 : Box := ⟨(72,⟨[31,47,191,16381,18541,195967,524287,1163263],[],2596148644473988271161604366320553,112,1163264⟩), unpack 56 0x9204882441210900480242120092049024612209104842401200910488244121090048024212009084802421210908484240120090848424012109004802461220908480240121090048024012009084882441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a592 : G x592 [] := by decide +kernel
def c592 := ticket x592 [] a592
def x593 : Box := ⟨(73,⟨[31,47,71,191,16381,18541,195967,524287],[],158456474380817723294279892001,98,524288⟩), unpack 44 0x93007c2421210900484242120091848824212109084842401210900490242121090048c24612209084802401210900480240120090848424212009004842401220900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a593 : G x593 [x592] := by decide +kernel
def c593 := ticket x593 [c592] a593
def x594 : Box := ⟨(72,⟨[47,71,191,1531,16381,18541,507901,524287],[],20282412418576530659322266855503,105,524288⟩), unpack 51 0x490242122092049024212009084882441210900480240122091848424012009004842421200900484240122090848024012109004802461220900480242122090848424012109084802441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a594 : G x594 [] := by decide +kernel
def c594 := ticket x594 [] a594
def x595 : Box := ⟨(71,⟨[1531,16381,18541,253951,524287,770047,1735807],[],21267652886863411321958128769147875811,125,1735808⟩), unpack 41 0x1220920484246121091048424212109004802421200900484242121090048824412309104842401200908480240122090848024012109004802441220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a595 : G x595 [] := by decide +kernel
def c595 := ticket x595 [] a595
def x596 : Box := ⟨(70,⟨[47,191,1531,16381,18541,1048573,1163263,8126431],[],10633825787746235115305775830024529191,124,8126432⟩), unpack 44 0x9204902441210900480244122091848824212109004802441210900480240122090848024012109004842421200908484240123090848824212109084802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a596 : G x596 [] := by decide +kernel
def c596 := ticket x596 [] a596
def x597 : Box := ⟨(70,⟨[47,1531,16381,18541,253951,1048573,3471613],[],5192298363493021943343770000075371,113,3471614⟩), unpack 34 0x24612209084842421220908480240120091848824412309104842441210900480240121090048024012109004842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a597 : G x597 [] := by decide +kernel
def c597 := ticket x597 [] a597
def x598 : Box := ⟨(71,⟨[47,71,191,1531,16381,253951,1048573,2373247],[],2596150331289674109611740203635029,112,2373248⟩), unpack 44 0x92848c2421200908484240120091048424412209104942461210900484242120090048424012209084802401210900480240120090848424012009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a598 : G x598 [] := by decide +kernel
def c598 := ticket x598 [] a598
def x599 : Box := ⟨(71,⟨[47,1531,16381,18541,253951,1048573,1735807],[],2596149929568685202068813365003769,112,1735808⟩), unpack 42 0x24c12209104882421200900484240121090848024412209084802401200910488246122090048024412109004802421200908484242120090007c2421210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a599 : G x599 [x597] := by decide +kernel
def c599 := ticket x599 [c597] a599
def x600 : Box := ⟨(71,⟨[47,191,1531,16381,18541,253951,1048573,1163263],[],332307096759197752834795136734755911,119,1163264⟩), unpack 25 0x1230910488244121091848424212109004842401200908480242120090848424001f0910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a600 : G x600 [x596] := by decide +kernel
def c600 := ticket x600 [c596] a600
def x601 : Box := ⟨(71,⟨[47,191,1531,16381,253951,524287,1163263,2373247],[],21267665513641254417421667727543890303,125,2373248⟩), unpack 33 0x12409184882441200900480242122090848024012009104842441210908488242121090048024212009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a601 : G x601 [] := by decide +kernel
def c601 := ticket x601 [] a601
def x602 : Box := ⟨(72,⟨[47,1531,16381,18541,253951,524287,1735807],[],1298076202728639072851439005865811,111,1735808⟩), unpack 52 0x918490246123091048024012109104842421220900480240120091048424412109004802401210900488244121091048424212109004802401210900488244121090048024212009084802421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a602 : G x602 [] := by decide +kernel
def c602 := ticket x602 [] a602
def x603 : Box := ⟨(72,⟨[47,71,191,1531,16381,18541,253951,1048573],[],20282433009476825491114610116687,105,1048574⟩), unpack 41 0x12802f8488244122091048424212009084802421200900480246121090848024412209104802421200908488242120090048024003f00f84842421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a603 : G x603 [x598,x599,x600] := by decide +kernel
def c603 := ticket x603 [c598,c599,c600] a603
def x604 : Box := ⟨(72,⟨[47,191,1531,16381,18541,253951,524287,1163263],[],166153706836423894416980255884192109,118,1163264⟩), unpack 34 0x248122091048824612009084802401210900484242120091048824212109104842441210900480240121090048424001f0908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a604 : G x604 [x601] := by decide +kernel
def c604 := ticket x604 [c601] a604
def x605 : Box := ⟨(72,⟨[71,191,1531,16381,18541,253951,524287,770047],[],166153633899825683925156531940713653,118,770048⟩), unpack 29 0x12400f848c246120090848424012009104882421220908480240120090848424012109084802421210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a605 : G x605 [x595] := by decide +kernel
def c605 := ticket x605 [c595] a605
def x606 : Box := ⟨(73,⟨[47,71,191,1531,16381,18541,507901],[],38685705383838490481973169,86,507902⟩), unpack 51 0x49c03e123090848424012209084802401200918484244121090048024612209004802421200908480242120091048424012109084802421210900488246122091048024012109004842421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a606 : G x606 [x594] := by decide +kernel
def c606 := ticket x606 [c594] a606
def x607 : Box := ⟨(73,⟨[47,71,191,1531,16381,18541,253951,524287],[],10141226176183800656949974483653,104,524288⟩), unpack 42 0x24e07f02f80fc2461220910488242121090048424012209104842401200908484240120091048824212109084802401210900480242121090848424001f0908484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a607 : G x607 [x602,x604,x603,x605] := by decide +kernel
def c607 := ticket x607 [c602,c604,c603,c605] a607
def x608 : Box := ⟨(74,⟨[31,47,71,191,16381,18541,195967],[],302232316232936775648223,79,195968⟩), unpack 29 0x12700f8488242120090048c24212109084802421220908484240120090048824212009004882421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a608 : G x608 [x593] := by decide +kernel
def c608 := ticket x608 [c593] a608
def x609 : Box := ⟨(74,⟨[47,71,191,1531,16381,18541,253951],[],19342890775822785338850619,85,253952⟩), unpack 28 0x940488242121090848024003f00f848c2441210910484240120090848024212009084802421210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a609 : G x609 [x607,x606] := by decide +kernel
def c609 := ticket x609 [c607,c606] a609
def x610 : Box := ⟨(74,⟨[31,47,71,191,1531,16381,18541,131071],[],309485109896058362485688869,89,131072⟩), unpack 24 0x92817c07e01f09184902421210900484240121090048024412109004802401220910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a610 : G x610 [x591,x589,x590] := by decide +kernel
def c610 := ticket x610 [c591,c589,c590] a610
def x611 : Box := ⟨(71,⟨[127,191,16381,20731,131071,507901,18420991],[],2596148584309436252946185640572179,112,18420992⟩), unpack 49 0x125090848424212109004902421210908480246123090848024212009004882441210900480242120091048424212009004802401220908488244122090848024012109004802441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a611 : G x611 [] := by decide +kernel
def c611 := ticket x611 [] a611
def x612 : Box := ⟨(69,⟨[47,127,191,1531,20731,524287,8126431,33548287,67108351],[],89202981487841271519402799966898725452706487,147,67108352⟩), unpack 35 0x48c244120090048c2441230918488242121090848024212109004842421200900488242120090048024412109084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a612 : G x612 [] := by decide +kernel
def c612 := ticket x612 [] a612
def x613 : Box := ⟨(67,⟨[47,1531,16381,524287,42457087,67108351,99356671,260045791],[],11692013100064502348976763626198066357294144599071,164,260045792⟩), unpack 43 0x4942441200908480242122090848424012009204902481220900480244120090048824212109004802421210900480240120091048424012009104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a613 : G x613 [] := by decide +kernel
def c613 := ticket x613 [] a613
def x614 : Box := ⟨(68,⟨[47,16381,524287,8126431,42457087,67108351,148549867],[],356811925781109091995633271261845942324386737,149,148549868⟩), unpack 24 0x91848c24012109004802461220910488242121090848024212009084802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a614 : G x614 [] := by decide +kernel
def c614 := ticket x614 [] a614
def x615 : Box := ⟨(68,⟨[47,1531,16381,524287,8126431,42457087,67108351,99356671],[],365375410782058279452396867333293537467684730911,159,99356672⟩), unpack 23 0x49003e12209104882421210910484242120090048424212009084802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a615 : G x615 [x613] := by decide +kernel
def c615 := ticket x615 [c613] a615
def x616 : Box := ⟨(69,⟨[47,127,191,1531,16381,131071,524287,42457087,65011447],[],1393796593795239819900714376127697787744649,141,65011448⟩), unpack 55 0x4902481230910488244121090048024012109084802421210900480244121090848024012109004802481230910484242120090048424012009104842401200908480240121091848824212109084842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a616 : G x616 [] := by decide +kernel
def c616 := ticket x616 [] a616
def x617 : Box := ⟨(70,⟨[127,16381,20731,131071,524287,8126431,27487573],[],170141186200735372473517036090717717979,128,27487574⟩), unpack 50 0x248125092048424012209004802401200920488240120091048424212009004802401220900480242120090048424212009184882401200910484240120090048424612009084882441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a617 : G x617 [] := by decide +kernel
def c617 := ticket x617 [] a617
def x618 : Box := ⟨(70,⟨[47,127,191,1531,16381,131071,524287,8126431,42457087],[],174224576904311090397289299349232809122977,138,42457088⟩), unpack 47 0x4980be121090049407e1240918488242120091048024412009004802401220908488240120090048424012000f84882441220908480240121090048024212009084842401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a618 : G x618 [x614,x615,x616] := by decide +kernel
def c618 := ticket x618 [c614,c615,c616] a618
def x619 : Box := ⟨(70,⟨[47,127,191,1531,20731,131071,524287,8126431,33548287],[],174224575814608278771738026977616881747127,138,33548288⟩), unpack 37 0x12609184882441220908480242120090048c248120090848424212009084802401210908484240121090048024001f09084842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a619 : G x619 [x612] := by decide +kernel
def c619 := ticket x619 [c612] a619
def x620 : Box := ⟨(69,⟨[127,191,16381,20731,131071,16777183,18420991,32505727],[],2787593235915857361734893517046396190904239,142,32505728⟩), unpack 31 0x49c2421200908488240120090848424012109084802441230910488240120090048424012009104882421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a620 : G x620 [] := by decide +kernel
def c620 := ticket x620 [] a620
def x621 : Box := ⟨(70,⟨[127,191,16381,20731,131071,253951,16777183,18420991],[],21778072825569103342003024376210670786607,135,18420992⟩), unpack 43 0x49803e1220910488240120090048424012409084802441220910484242120090048424012209084842401200900480246121091048424212109004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a621 : G x621 [x620] := by decide +kernel
def c621 := ticket x621 [c620] a621
def x622 : Box := ⟨(70,⟨[47,127,191,1531,16381,20731,131071,16777183,32505727],[],10889036668917396907601644928120725465253,134,32505728⟩), unpack 41 0x1250910484246123091048024012109004802441210900480240120091048c24612109084842401210908484240120090048024612009004802441210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a622 : G x622 [] := by decide +kernel
def c622 := ticket x622 [] a622
def x623 : Box := ⟨(71,⟨[47,127,191,1531,16381,20731,131071,524287,8126431],[],85070596195242344700337177272876619301,127,8126432⟩), unpack 44 0x93817c2441210910484242120090048007e01f09284842421210900494242121091048424012009084842401210908480242120090048024012009084802481210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a623 : G x623 [x618,x619,x617] := by decide +kernel
def c623 := ticket x623 [c618,c619,c617] a623
def x624 : Box := ⟨(71,⟨[47,127,191,1531,16381,20731,131071,253951,16777183],[],85070601593012882378614246380066698789,127,16777184⟩), unpack 41 0x12601f849024a120091048824212009004802441200900484240121090048824012009104842401210900488242120090007c24412109004802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a624 : G x624 [x622,x621] := by decide +kernel
def c624 := ticket x624 [c622,c621] a624
def x625 : Box := ⟨(67,⟨[127,191,16381,770047,3135487,4194271,16252861,42457087],[],713623859757873071984689877583183293349105577,150,42457088⟩), unpack 20 0x92048c2441210900480242120090048024412309104802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a625 : G x625 [] := by decide +kernel
def c625 := ticket x625 [] a625
def x626 : Box := ⟨(64,⟨[127,3135487,33548287,33554167,42457087,65011447,588315907],[],187072210255532918557825882908736921338386810434931,168,588315908⟩), unpack 31 0x494248123091048024012109004802441210900480242120090048c244121090048024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a626 : G x626 [] := by decide +kernel
def c626 := ticket x626 [] a626
def x627 : Box := ⟨(65,⟨[127,191,770047,3135487,33548287,33554167,42457087,65011447],[],46768052643378024880278047967754186106987929716241,166,65011448⟩), unpack 31 0x49424001f092048c244121090048024212009004882421200900484240120091848824212009004842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a627 : G x627 [x626] := by decide +kernel
def c627 := ticket x627 [c626] a627
def x628 : Box := ⟨(67,⟨[127,191,20731,770047,3135487,8126431,33548287,33554167],[],2854495511736869189182315961663780134116679309,152,33554168⟩), unpack 53 0x125092007c2441210908484240120091048c2461220900484240121090848024012309104842401200908480240121090848024212109084842401210900490242121090048424012109004802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a628 : G x628 [x627] := by decide +kernel
def c628 := ticket x628 [c627] a628
def x629 : Box := ⟨(68,⟨[127,191,16381,20731,770047,3135487,4194271,16252861],[],348449158479489340738675874116775200673101,139,16252862⟩), unpack 41 0x1270920484240121090048824212109004802421200920484240122090848024012309084882401200908480240121090848424001f09084802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a629 : G x629 [x625] := by decide +kernel
def c629 := ticket x629 [c625] a629
def x630 : Box := ⟨(72,⟨[47,127,191,1531,16381,20731,131071,253951,524287],[],2658456458238307650553524235377657221,122,524288⟩), unpack 44 0x9300fc03e1230918488242121090048024412209084802401200910484240120090848424012109084802441230908484240121090848024012109004882421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a630 : G x630 [x624,x623] := by decide +kernel
def c630 := ticket x630 [c624,c623] a630
def x631 : Box := ⟨(72,⟨[127,191,1531,16381,20731,131071,253951,770047],[],83076814891220010746338814057862283,117,770048⟩), unpack 41 0x123091048424803f091807c24612309084802421200900480240121090048824812409084802421200908480240120090048024412009004842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a631 : G x631 [x628,x629] := by decide +kernel
def c631 := ticket x631 [c628,c629] a631
def x632 : Box := ⟨(69,⟨[47,1531,16381,20731,524287,776221,16252801],[],41538377520344169601485473138054353,116,16252802⟩), unpack 39 0x490244124091848424012109084802401240910484240120091048424012009084802401210900484240121090048424212009104882421210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a632 : G x632 [] := by decide +kernel
def c632 := ticket x632 [] a632
def x633 : Box := ⟨(70,⟨[31,16381,20731,131071,524287,776221,4605247],[],664614018685644418091662048011266963,120,4605248⟩), unpack 50 0x24a12209084802401210908480246123091048c24212009084802401210908480242120090048824412209104802401200908480242120090048c246122090848024012209084802401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a633 : G x633 [] := by decide +kernel
def c633 := ticket x633 [] a633
def x634 : Box := ⟨(70,⟨[47,1531,16381,20731,524287,776221,8126401],[],20769190038055740680863633929595153,115,8126402⟩), unpack 31 0x49003e1230910484240120090848424612309104842401200910484240120090048424012009004882421210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a634 : G x634 [x632] := by decide +kernel
def c634 := ticket x634 [c632] a634
def x635 : Box := ⟨(67,⟨[31,20731,131071,1048573,6209773,18420991,33548287],[],87112287311808347191507869943571520652931,137,33548288⟩), unpack 37 0x122091848824812409104882401210908484240120091848424212109004882401200900488242120090048024012009004842401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a635 : G x635 [] := by decide +kernel
def c635 := ticket x635 [] a635
def x636 : Box := ⟨(69,⟨[31,47,1531,16381,20731,131071,1048573,6209773],[],166153516077806574916822485673966531,118,6209774⟩), unpack 50 0x248122090048024601f090848c24a1230910480240121090048024612209084802421200908484240120091048424012009084802401210918488242120090048424012009004802441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a636 : G x636 [x635] := by decide +kernel
def c636 := ticket x636 [c635] a636
def x637 : Box := ⟨(67,⟨[31,47,16381,388111,1048573,3135487,4194271,1358626783],[],44601490459764307180208123516264610750370537,146,1358626784⟩), unpack 39 0x48c248126091048c24012009004842401230908484240120090048424212009084802401200910484240120090048024812209084802421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a637 : G x637 [] := by decide +kernel
def c637 := ticket x637 [] a637
def x638 : Box := ⟨(68,⟨[31,47,16381,388111,1048573,3135487,4194271,42457087],[],1393796577893520879784408738714517520040393,141,42457088⟩), unpack 35 0x49024812209084842421200900488244121090048024212009184882421200900484240120090848003e12209104882401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a638 : G x638 [x637] := by decide +kernel
def c638 := ticket x638 [c637] a638
def x639 : Box := ⟨(70,⟨[31,47,1531,16381,20731,131071,1048573,3104887],[],83076771417292165587013924192846489,117,3104888⟩), unpack 46 0x24a12209084802401230908480242123091848824012009084802401240900488242120090048424012009184882421200900484240120090007c24412309004842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a639 : G x639 [x636] := by decide +kernel
def c639 := ticket x639 [c636] a639
def x640 : Box := ⟨(70,⟨[31,47,16381,20731,131071,388111,1048573,3135487],[],21267653549675047112472697521110277709,125,3135488⟩), unpack 40 0x91049003e123091048824412109004802441210900480240122090848c24412109004802421200900480242120090848424012009084882421220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a640 : G x640 [x638] := by decide +kernel
def c640 := ticket x640 [c638] a640
def x641 : Box := ⟨(71,⟨[1531,16381,20731,131071,388111,524287,1491967],[],5316916590064500301584657457453466213,123,1491968⟩), unpack 46 0x24612209084902401220908488240120090848024212109004802421220910488242123091048824212209084842421200900480242120090848424012009004842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a641 : G x641 [] := by decide +kernel
def c641 := ticket x641 [] a641
def x642 : Box := ⟨(71,⟨[31,1531,16381,20731,131071,388111,524287,770047],[],85070611985594417420603258889325131323,127,770048⟩), unpack 38 0x246123091048824212209084882401200900480242120091048824612309104802401210910484240120090048424212009004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a642 : G x642 [] := by decide +kernel
def c642 := ticket x642 [] a642
def x643 : Box := ⟨(71,⟨[31,47,1531,16381,20731,131071,388111,1048573],[],10384599771758740230527410863071617,114,1048574⟩), unpack 35 0x49824412209084842441210900480242120090848007e01f090848c2441210908484242121091048424012009004842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a643 : G x643 [x640,x639] := by decide +kernel
def c643 := ticket x643 [c640,c639] a643
def x644 : Box := ⟨(71,⟨[31,47,1531,16381,20731,131071,524287,776221],[],10384596296911526220552714325365553,114,776222⟩), unpack 30 0x24a123091048824212009004842421210900488244121090048024012109000fc03e12209084842421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a644 : G x644 [x634,x633] := by decide +kernel
def c644 := ticket x644 [c634,c633] a644
def x645 : Box := ⟨(73,⟨[31,47,1531,16381,20731,131071,388111],[],9903554422780998776935331029,94,388112⟩), unpack 39 0x48c24e07f02f80fc03e122091848c2421210908480242120090048024212009084802461220900484240121090048024012209104882401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a645 : G x645 [x641,x643,x644,x642] := by decide +kernel
def c645 := ticket x645 [c641,c643,c644,c642] a645
def x646 : Box := ⟨(73,⟨[47,127,191,1531,16381,20731,131071,253951],[],5070612962439098529152018332283,103,253952⟩), unpack 33 0x124092817c24612209004802441210908488242121090048024212009104842401200908484240121090848024003f00f8484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a646 : G x646 [x631,x630,x611] := by decide +kernel
def c646 := ticket x646 [c631,c630,c611] a646
def x647 : Box := ⟨(71,⟨[47,16381,20731,195967,253951,388111,524287],[],41538380081290106912269779515795761,116,524288⟩), unpack 46 0x24812309184802421200900484240120091848c24812109004842401220908480240120091848424412109004802421220908480240120090048424412109084802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a647 : G x647 [] := by decide +kernel
def c647 := ticket x647 [] a647
def x648 : Box := ⟨(73,⟨[47,127,191,16381,20731,195967,253951],[],4951782981977447713754920961,93,253952⟩), unpack 46 0x24612409104842461220920484240122090848424012009084802401220908480240120090048003e12109104842421220908480240120090848424012209084802401220908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a648 : G x648 [x647] := by decide +kernel
def c648 := ticket x648 [c647] a648
def x649 : Box := ⟨(74,⟨[47,127,191,1531,16381,20731,253951],[],38686001956489982750967173,86,253952⟩), unpack 31 0x48c244122091848c242120091048424212009004802421220908480240121090048024412109084802401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a649 : G x649 [] := by decide +kernel
def c649 := ticket x649 [] a649
def x650 : Box := ⟨(71,⟨[71,1531,16381,131071,149503,388111,745951],[],2596150384660921682450760169892281,112,745952⟩), unpack 48 0x91848c24212109004842441230918484242121090048424012009104842421200900484240123091848424012309104842401210900480240121090048824212109004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a650 : G x650 [] := by decide +kernel
def c650 := ticket x650 [] a650
def x651 : Box := ⟨(70,⟨[71,127,191,1531,16381,131071,149503,745951,1048573],[],170141263212808162371669496534492699931,128,1048574⟩), unpack 24 0x91048c244122091848c2421200908480240121090048024012109004802421200908484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a651 : G x651 [] := by decide +kernel
def c651 := ticket x651 [] a651
def x652 : Box := ⟨(71,⟨[71,127,191,1531,16381,131071,149503,524287,745951],[],85070712736312639201424684146530164489,127,745952⟩), unpack 36 0x92807c2441220918488242120090048824212009004842401200900484242121090048c244122091048424012109004802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a652 : G x652 [x651] := by decide +kernel
def c652 := ticket x652 [c651] a652
def x653 : Box := ⟨(67,⟨[71,73,131071,195967,745951,3104887,16777183,33548287],[],44601491301298617728069970394441111310695159,146,33548288⟩), unpack 49 0x123092849024012009004802481210900480242121090048024812509004802441200908480240120090848024212009004902461210900484240120090848024212009004882421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a653 : G x653 [] := by decide +kernel
def c653 := ticket x653 [] a653
def x654 : Box := ⟨(70,⟨[71,73,16381,131071,195967,388111,524287,745951],[],85070628460245075857544154241543947789,127,745952⟩), unpack 41 0x122092049003e121090048824812109084802461220900480244121090048024212009084842401200900480244121090048424012109004802421220908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a654 : G x654 [x653] := by decide +kernel
def c654 := ticket x654 [c653] a654
def x655 : Box := ⟨(71,⟨[71,73,127,191,16381,131071,195967,524287,745951],[],5316927978233455905852832178003539043,123,745952⟩), unpack 54 0x2481220910490242122090848824212009004842401230918488242122091048c24412109004802421200900480242121091048424012009004842401200910484240120090048424012009004802441200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a655 : G x655 [] := by decide +kernel
def c655 := ticket x655 [] a655
def x656 : Box := ⟨(72,⟨[71,73,16381,23311,131071,195967,388111],[],5070621059137864556781268480867,103,388112⟩), unpack 50 0x24612500f848424412109084842401200910488244123090048824212109004802421200900480240122091048424412209104802401210900488242121090048024012009004882421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a656 : G x656 [x654] := by decide +kernel
def c656 := ticket x656 [c654] a656
def x657 : Box := ⟨(72,⟨[127,191,16381,23311,131071,195967,331711],[],20282475351025981826994405720493,105,331712⟩), unpack 48 0x91848c24412209104842441210900480240122090848c24212009084802401200908480244121090848024012009104882461220908484242120090848024212009004842421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a657 : G x657 [] := by decide +kernel
def c657 := ticket x657 [] a657
def x658 : Box := ⟨(69,⟨[1531,16381,131071,331711,524287,745951,776221],[],85070696510567090692707447998377785299,127,776222⟩), unpack 53 0x123090848824412109084882421200900480244121091048c244121090048024212009004882421200900480244122090848824412209084802441210900480244121090048824212109084802401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a658 : G x658 [] := by decide +kernel
def c658 := ticket x658 [] a658
def x659 : Box := ⟨(73,⟨[71,127,191,1531,16381,23311,131071,149503],[],5070626082399249862243718380967,103,149504⟩), unpack 55 0x49424a121090848424003f0910484240120091048824212109004802401200910484242120090049403e1230918488242120090848024212009004842401220910484240120090848024212009004802461210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a659 : G x659 [x652,x650] := by decide +kernel
def c659 := ticket x659 [c652,c650] a659
def x660 : Box := ⟨(73,⟨[73,191,1531,16381,23311,131071,144271],[],39614256659540616278296915111,96,144272⟩), unpack 51 0x48c2481240910488242122091048424212009004882421200900480240120090848c2461220900480240120091048824412009004802401210900484240122091048024012009104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a660 : G x660 [] := by decide +kernel
def c660 := ticket x660 [] a660
def x661 : Box := ⟨(73,⟨[127,191,1531,16381,23311,131071,331711],[],158457647269289105702125537249,98,331712⟩), unpack 36 0x91048424612300f84882441220910488242121090048024212009084842401210900484242120090848024212109084842401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a661 : G x661 [x658] := by decide +kernel
def c661 := ticket x661 [c658] a661
def x662 : Box := ⟨(74,⟨[71,73,127,191,1531,16381,23311,131071],[],2475908202612290321557369697,92,131072⟩), unpack 53 0x12805f827c24a1220908484244121090848024012003f817c24603f0908484240122090048024212009104842441210908484240120090848424212000f8488242122091048424012009004842421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a662 : G x662 [x661,x655,x656,x657,x659,x660] := by decide +kernel
def c662 := ticket x662 [c661,c655,c656,c657,c659,c660] a662
def x663 : Box := ⟨(74,⟨[71,127,191,1531,16381,23311,149503],[],38686102054605899567743577,86,149504⟩), unpack 46 0x24812209104902481220910488240120090048024212009084882401200900488240120091048424012009084802421210900488242122090048024012209084842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a663 : G x663 [] := by decide +kernel
def c663 := ticket x663 [] a663
def x664 : Box := ⟨(74,⟨[71,191,1531,16381,23311,74167],[],151116559433008283627039,78,74168⟩), unpack 29 0x1240900488242120090048c248123090848424212009004882421200900484240120090048c2421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a664 : G x664 [] := by decide +kernel
def c664 := ticket x664 [] a664
def x665 : Box := ⟨(69,⟨[31,16381,48991,223087,770047,4194271,18466303],[],85070595574700462418954378720361795949,127,18466304⟩), unpack 46 0x2481230908480244120090048424012309084882421200900488240120090048c244123091048424212009004842401200908480244121090848024212109004802441220900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a665 : G x665 [] := by decide +kernel
def c665 := ticket x665 [] a665
def x666 : Box := ⟨(64,⟨[73,191,48991,524287,33554167,2147483647,33285865471,75637981183,100913249791],[],1684996666707303114074266788084353349784041396290208063115737199729,221,100913249792⟩), unpack 51 0x488246120090848c24812209004802441240900480242121090048024812209084802401220900480242120090048824612309104802421200910480240120090848024212009084802401200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a666 : G x666 [] := by decide +kernel
def c666 := ticket x666 [] a666
def x667 : Box := ⟨(65,⟨[73,191,36067,48991,524287,33554167,2147483647,33285865471,100913249791],[],803469022145071143064600852645926868836655013873136918787021,200,100913249792⟩), unpack 28 0x92849024012109004882421210900480240121090048c244121090048824212009004842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a667 : G x667 [] := by decide +kernel
def c667 := ticket x667 [] a667
def x668 : Box := ⟨(66,⟨[73,191,36067,48991,524287,33554167,197096191,2147483647,33285865471],[],1569275433892642813561264185091340058875830247469940425421,191,33285865472⟩), unpack 30 0x24c12401f84882441200900480242120090007c2461210900488242120090048024212009104882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a668 : G x668 [x667,x666] := by decide +kernel
def c668 := ticket x668 [c667,c666] a668
def x669 : Box := ⟨(66,⟨[47,191,16381,48991,253951,295460863,1073733343,1224734431],[],182687704751547910611419337283112207621209008851,158,1224734432⟩), unpack 42 0x24a12509104842401210900490244121090048024212209104802401210900480240121090048c2421220910484240120090048024012109004882401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a669 : G x669 [] := by decide +kernel
def c669 := ticket x669 [] a669
def x670 : Box := ⟨(68,⟨[73,191,36067,48991,253951,524287,33554167,197096191],[],5575186302559625887793609454240411572837683,143,197096192⟩), unpack 56 0x93049c2461220908480240121090048003e12509184882421210900484240120090048c24412009084842401200908480244120090048024012109104802401230910480240120090048824012009004802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a670 : G x670 [x668] := by decide +kernel
def c670 := ticket x670 [c668] a670
def x671 : Box := ⟨(68,⟨[47,73,191,16381,48991,253951,524287,33554167,295460863],[],178405961983257418008772324879466523996149699,148,295460864⟩), unpack 54 0x24812700f849c24a12109084802401210900480240123090048824012009004882401200908480242120090848024012209004802441200900480240120091048c2441200900480240121090048c2421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a671 : G x671 [x669] := by decide +kernel
def c671 := ticket x671 [c669] a671
def x672 : Box := ⟨(69,⟨[47,73,191,16381,36067,48991,524287,4194271,32505727],[],348449145342943350070627758072148281105791,139,32505728⟩), unpack 41 0x128092848c242120090048024a12209004802421200908480242120090048424012009004882421200900484240122090848024012209084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a672 : G x672 [] := by decide +kernel
def c672 := ticket x672 [] a672
def x673 : Box := ⟨(69,⟨[47,73,191,16381,36067,48991,253951,524287,33554167],[],21778071604868172659884200776289342663191,135,33554168⟩), unpack 37 0x12801f807c24612209084802401210900480244121090048024612209084802401210900480248122090848024012109004842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a673 : G x673 [x671,x670] := by decide +kernel
def c673 := ticket x673 [c671,c670] a673
def x674 : Box := ⟨(67,⟨[47,191,16381,36067,48991,131071,16252861,16777183,38273023],[],91343852653428816902351312643456491931468941867,157,38273024⟩), unpack 23 0x49424812209084802401210908484240122090048024012109004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a674 : G x674 [] := by decide +kernel
def c674 := ticket x674 [] a674
def x675 : Box := ⟨(67,⟨[47,73,16381,131071,524287,16252861,18466303,37429123],[],11150372692581952695717329534332310158544611,144,37429124⟩), unpack 35 0x48c24a12309004882401200900488244121090848024012009084802441200900480246122090848424012009084842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a675 : G x675 [] := by decide +kernel
def c675 := ticket x675 [] a675
def x676 : Box := ⟨(65,⟨[47,73,191,36067,524287,16252861,25083391,33548287,536866807],[],23384026262770798335366341019473054440240231026167,165,536866808⟩), unpack 21 0x1250918480240121090048c242121090848024212009104802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a676 : G x676 [] := by decide +kernel
def c676 := ticket x676 [] a676
def x677 : Box := ⟨(67,⟨[47,73,191,36067,131071,524287,16252861,25083391,33548287],[],5708990882514424678549370037256471172628721151,153,33548288⟩), unpack 51 0x48c24612209004802421210900480252125090848024012309004842401200900480244120090048c242120090848024001f09184882421200900484240120091848424012109004802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a677 : G x677 [x676] := by decide +kernel
def c677 := ticket x677 [c676] a677
def x678 : Box := ⟨(68,⟨[47,73,191,16381,48991,131071,524287,16252861,18466303],[],2787593247622070837794798158170753120041217,142,18466304⟩), unpack 48 0x9384902421200910484240120090848024001f09104882421210900484240121090048c244122091848424012009004802401210900480246123090848424212009084802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a678 : G x678 [x675] := by decide +kernel
def c678 := ticket x678 [c675] a678
def x679 : Box := ⟨(68,⟨[47,73,191,16381,36067,48991,131071,16252861,16777183],[],174224577026494709703794388621257430096317,138,16777184⟩), unpack 46 0x24a1260908484240123090848424012109004802421200908480242120090007c244121090848024012409184882441210900480242120090848024012109084842401210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a679 : G x679 [x674] := by decide +kernel
def c679 := ticket x679 [c674] a679
def x680 : Box := ⟨(68,⟨[47,73,191,16381,36067,131071,524287,16252861,25083391],[],2787593287444714857104842061840542090236413,142,25083392⟩), unpack 41 0x12400f848824a1230910484242120090048424012009184882421210900480242120090048c2421210900484242120090048024012009084842421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a680 : G x680 [x677] := by decide +kernel
def c680 := ticket x680 [c677] a680
def x681 : Box := ⟨(64,⟨[47,191,48991,16777183,38273023,147730423,260045791,4294148101],[],11972621413415287306592780126989843445615352296569763,174,4294148102⟩), unpack 30 0x24a1200918488242121091048024012109084802421210900480244122091048024012009084842401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a681 : G x681 [] := by decide +kernel
def c681 := ticket x681 [] a681
def x682 : Box := ⟨(67,⟨[47,191,16381,48991,131071,8126431,16777183,18466303,38273023],[],23384026451733509546907782504401251275145893389613,165,38273024⟩), unpack 52 0x91848c25201f091048824412109004802421200908480240122090848024012509104842401200910488240120090848024412009004842421200910480240120090848024012009084802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a682 : G x682 [x681] := by decide +kernel
def c682 := ticket x682 [c681] a682
def x683 : Box := ⟨(67,⟨[47,73,191,16381,48991,131071,16777183,18466303,65011447],[],356811930893279114277689492081961671878442531,149,65011448⟩), unpack 45 0x124092048c2441210908488244122090848024012109004842421200900484242120090848024412109084802401230910484240120090848024012209084802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a683 : G x683 [] := by decide +kernel
def c683 := ticket x683 [] a683
def x684 : Box := ⟨(67,⟨[47,16381,48991,131071,8126431,16777183,18466303,57110527],[],182687708228599433081695549777779327435649145107,158,57110528⟩), unpack 44 0x92048c2441210900480242120090048c24a12409084802461210900484242120090848024012009084802441210908480240121090048024212009004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a684 : G x684 [] := by decide +kernel
def c684 := ticket x684 [] a684
def x685 : Box := ⟨(67,⟨[47,73,191,48991,131071,8126431,16777183,18466303,33548287],[],91343852990964492807847920861521258376812553401,157,33548288⟩), unpack 34 0x24812409084842401220900480248121091048424012109004882401210900480240120092048424212009084842401210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a685 : G x685 [] := by decide +kernel
def c685 := ticket x685 [] a685
def x686 : Box := ⟨(62,⟨[73,191,16777183,33548287,65011447,295460863,802668511,1577046271,2147483647],[],105312291708027753552822555385302180144548463994461575424806240017,217,2147483648⟩), unpack 56 0x91848c24412109004802441210900480244121090848024012209104882421200900480242120091048c2461210908480244121090848024012009184882461210908480242121090048024212009084842421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a686 : G x686 [] := by decide +kernel
def c686 := ticket x686 [] a686
def x687 : Box := ⟨(63,⟨[73,191,16777183,33548287,65011447,295460863,802668511,1577046271],[],49039857348924321542376129388659405304681448870870761711,186,1577046272⟩), unpack 50 0x24a1230910488244122090048024012009184882441200900480244122090848024012109004802421210900484244123090048824412109004802421200908480242121090007c2441200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a687 : G x687 [x686] := by decide +kernel
def c687 := ticket x687 [c686] a687
def x688 : Box := ⟨(64,⟨[47,73,191,131071,16777183,33548287,65011447,295460863,802668511],[],191561942890704446678468280522471692840029170388770017,178,802668512⟩), unpack 35 0x49c03e1220900480248123090848c244120090848024212009004802421200910480240120090048c24412009004802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a688 : G x688 [x687] := by decide +kernel
def c688 := ticket x688 [c687] a688
def x689 : Box := ⟨(65,⟨[47,73,191,131071,16777183,25083391,33548287,65011447,295460863],[],5986310722792525121836592343215569045710766810269377,173,295460864⟩), unpack 27 0x49403e122091048c24412009004802401220900480242122090048024412109004802421210910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a689 : G x689 [x688] := by decide +kernel
def c689 := ticket x689 [c688] a689
def x690 : Box := ⟨(64,⟨[47,73,191,36067,16777183,25083391,33548287,260045791,536866807],[],11972621423519969222888812063316140785824550344794493,174,536866808⟩), unpack 53 0x127090848024a12109004842441210900480246120091048c240120090048024212009084842401210908480248121090848024612209084802401210908480240121090048024212009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a690 : G x690 [] := by decide +kernel
def c690 := ticket x690 [] a690
def x691 : Box := ⟨(65,⟨[47,73,191,36067,16777183,25083391,33548287,67108351,260045791],[],1496577680727610619664962140075189636040452299662549,171,260045792⟩), unpack 50 0x24c122090848424012000f84882441210908480240120092848424212009204902421200910488242121090848024012109004842401200908480244121090048024012209004802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a691 : G x691 [x690] := by decide +kernel
def c691 := ticket x691 [c690] a691
def x692 : Box := ⟨(65,⟨[47,73,191,8126431,16777183,25083391,33548287,67108351,295460863],[],383123886442862978310607304326827224634931494916984601,179,295460864⟩), unpack 31 0x4902401250910484242120090848424012309104802421200900480244120090048024012209184882401200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a692 : G x692 [] := by decide +kernel
def c692 := ticket x692 [] a692
def x693 : Box := ⟨(66,⟨[47,73,191,36067,8126431,16777183,25083391,33548287,67108351],[],46768052702583282709523100679346751623439461175509,166,67108352⟩), unpack 35 0x49c07e01f09184882421210900480242120090048824412109004802421200920488242120090048824212009004802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a693 : G x693 [x692,x691] := by decide +kernel
def c693 := ticket x693 [c692,c691] a693
def x694 : Box := ⟨(65,⟨[47,191,16381,36067,16777183,25083391,38273023,67108351,260045791],[],383123887676055796719665991755254577004797400820047737,179,260045792⟩), unpack 42 0x24a1230920494242121090048424012109004842401200900480240121091848024012009004902441210900480244121090048024212009004842421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a694 : G x694 [] := by decide +kernel
def c694 := ticket x694 [] a694
def x695 : Box := ⟨(66,⟨[47,191,16381,36067,131071,16777183,25083391,38273023,65011447],[],187072211408793146313118038075202138624199068453409,168,65011448⟩), unpack 43 0x48c246123091048c246122091048424012009084802421210900480242121090048024212109004842401200910484240120090848024412209104842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a695 : G x695 [] := by decide +kernel
def c695 := ticket x695 [] a695
def x696 : Box := ⟨(64,⟨[47,16381,36067,16777183,25083391,57110527,65011447,536866807],[],5986310716318227523323540129857305474669067405202967,173,536866808⟩), unpack 52 0x920488246122091048824012109004842401200910488244122090048024012109004802401220910488244121090048424012109004802401230900484244122090048024012009104882401200900488240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a696 : G x696 [] := by decide +kernel
def c696 := ticket x696 [] a696
def x697 : Box := ⟨(67,⟨[47,73,191,36067,131071,8126431,16777183,25083391,33548287],[],91343854295872855645341402132540227102821131989,157,33548288⟩), unpack 52 0x92049424212009104802401220908480240121090048024c03f0918488242120090048424012009184882421200900484240120090848824212009004942441210900480240120090848024012000f8484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a697 : G x697 [x693,x689] := by decide +kernel
def c697 := ticket x697 [c693,c689] a697
def x698 : Box := ⟨(67,⟨[47,16381,36067,131071,8126431,16777183,25083391,57110527],[],182687710838416190851880595635100419875049159623,158,57110528⟩), unpack 51 0x488244126091048424412209104842421200900484242120090848024001f09184882441210900480242120090848424012009104842401200908480240121090048824412109104842421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a698 : G x698 [x696] := by decide +kernel
def c698 := ticket x698 [c696] a698
def x699 : Box := ⟨(66,⟨[47,73,36067,131071,16777183,33548287,37429123,65011447],[],5708990880749286766273863603855700354865842519,153,65011448⟩), unpack 44 0x908498248123092048824212009004802421200900480242120091048024212009084802401230908480242120090048c244121090048024212109084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a699 : G x699 [] := by decide +kernel
def c699 := ticket x699 [] a699
def x700 : Box := ⟨(67,⟨[47,73,36067,131071,8126431,16777183,33548287,37429123],[],713623871070556346874384747660587879092935487,150,37429124⟩), unpack 29 0x123091048824612309084882421200900484242120090048c2421200908480240120090848024212000f8484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a700 : G x700 [x699] := by decide +kernel
def c700 := ticket x700 [c699] a700
def x701 : Box := ⟨(68,⟨[47,73,191,16381,48991,131071,8126431,16777183,18466303],[],44601492047715859730345003654957993338693163,146,18466304⟩), unpack 52 0x9401fc2481230908480242120090048c2441210900480242120090048424212009084800be03f00f8490248122091048824212009004842401200908484242120090848424012009084802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a701 : G x701 [x683,x684,x682,x685] := by decide +kernel
def c701 := ticket x701 [c683,c684,c682,c685] a701
def x702 : Box := ⟨(68,⟨[47,73,191,16381,36067,131071,8126431,16777183,25083391],[],44601492684878165264483921588400071221857407,146,25083392⟩), unpack 49 0x12503f848c0be1250920488242121090848024412109004802441210908480240122090848024012109000fc24412209084802401200910480240120090848003e12209104842401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a702 : G x702 [x698,x694,x695,x697] := by decide +kernel
def c702 := ticket x702 [c698,c694,c695,c697] a702
def x703 : Box := ⟨(68,⟨[47,73,191,36067,48991,131071,8126431,16777183,33548287],[],178405972534140502411373351867587530967974389,148,33548288⟩), unpack 38 0x24a01f091048424a12209104842401200908480246122090848024012109004802441210900480242120090048424212009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a703 : G x703 [x700] := by decide +kernel
def c703 := ticket x703 [c700] a703
def x704 : Box := ⟨(65,⟨[47,73,191,131071,524287,25083391,33548287,65011447,147730423],[],93536105237021659002030739289262568161018682111913,167,147730424⟩), unpack 55 0x49c246122090848424012209084842421200900484240120092848c244121090848024012109004802441210908480240122090848024012109004802461220908480240121090048024412109004802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a704 : G x704 [] := by decide +kernel
def c704 := ticket x704 [] a704
def x705 : Box := ⟨(65,⟨[47,73,191,524287,8126431,25083391,33548287,67108351,147730423],[],5986310738046595096345322179731102832177795446751169,173,147730424⟩), unpack 55 0x49424a12309184802421230908480244121090048024212009004842401200910484242121090048024812109004842421200908480240120090048c2401210900480246122090848024012109004802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a705 : G x705 [] := by decide +kernel
def c705 := ticket x705 [] a705
def x706 : Box := ⟨(67,⟨[47,191,16381,131071,524287,8126431,18466303,25083391,38273023],[],374144430612502716144114149520919736683742403029357,169,38273024⟩), unpack 53 0x1230918490240121090048024012209184882421200900484240120090848024012309184902421210900488242120090048424012009184882421210900480242120090048424012109104842421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a706 : G x706 [] := by decide +kernel
def c706 := ticket x706 [] a706
def x707 : Box := ⟨(67,⟨[47,16381,131071,524287,8126431,18466303,25083391,57110527],[],2923003389351080203031108298652675837600551232723,162,57110528⟩), unpack 50 0x2441220918490242121090048c2421210908480242122091048424012009084802401210908480240124091848824012009084802401220908480240121090048024212009084802441210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a707 : G x707 [] := by decide +kernel
def c707 := ticket x707 [] a707
def x708 : Box := ⟨(67,⟨[47,73,191,131071,524287,8126431,18466303,25083391,33548287],[],1461501676702176167033920842693656146103093815289,161,33548288⟩), unpack 46 0x24a1220900488240120091048c24412209004802401210900480244122090848024012009100fc24012300f848c2441220908480240121090048824412109004802401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a708 : G x708 [x705,x704] := by decide +kernel
def c708 := ticket x708 [c705,c704] a708
def x709 : Box := ⟨(67,⟨[47,73,131071,524287,8126431,18466303,33548287,37429123],[],11417981999380546717875027843369466050639529387,154,37429124⟩), unpack 34 0x24612209104882421200900480240122090849024812009184882401200900480244120090048024412109004802421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a709 : G x709 [] := by decide +kernel
def c709 := ticket x709 [] a709
def x710 : Box := ⟨(68,⟨[47,73,191,48991,131071,524287,8126431,18466303,33548287],[],2854495576109159746350037600753618530035937689,152,33548288⟩), unpack 26 0x24a01f091048824412309104842401200908480240120090048424212009104842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a710 : G x710 [x709] := by decide +kernel
def c710 := ticket x710 [c709] a710
def x711 : Box := ⟨(69,⟨[47,73,191,16381,48991,131071,524287,8126431,18466303],[],1393796709568036836126982159713401317346507,141,18466304⟩), unpack 45 0x12609281fc0be03f09104882441200900480242120090848424001f0910488244122091048824212009004802421200900484242120090848424212009104842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a711 : G x711 [x710,x707,x706,x708] := by decide +kernel
def c711 := ticket x711 [c710,c707,c706,c708] a711
def x712 : Box := ⟨(69,⟨[47,73,191,16381,36067,48991,131071,8126431,16777183],[],87112293873059914206668938922066314288607,137,16777184⟩), unpack 42 0x24e05f01f807c246122091048c24612209084802401210900480246122090848024012109004802401200908484240121090848024012209084802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a712 : G x712 [x703,x702,x701] := by decide +kernel
def c712 := ticket x712 [c703,c702,c701] a712
def x713 : Box := ⟨(70,⟨[47,73,191,16381,36067,48991,253951,524287,4194271],[],2722259031738801187058083327598860598783,132,4194272⟩), unpack 56 0x9380fc24a122090848424012209004842401210900484240122090848024012000f8490244121090048024612109084842401210900480242120090048c2441220908488244121090048024212009004802401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a713 : G x713 [x673,x672] := by decide +kernel
def c713 := ticket x713 [c673,c672] a713
def x714 : Box := ⟨(70,⟨[47,73,191,16381,36067,48991,131071,524287,8126431],[],2722259345792733097068312241729340481023,132,8126432⟩), unpack 54 0x24c12704f81fc0be1240910488244121090048024012009084802421200900488242121090048024212009000fc03e123091848824212009004882421200900484240121090848024012209084842421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a714 : G x714 [x711,x712,x680,x678,x679] := by decide +kernel
def c714 := ticket x714 [c711,c712,c680,c678,c679] a714
def x715 : Box := ⟨(71,⟨[47,73,191,16381,36067,48991,131071,253951,524287],[],85070615024407438238704661628137585183,127,524288⟩), unpack 47 0x49007e01f09184902461230918484242120090848024012109004802441210900480240122091848424212009004802421200908484240120090848424212009084842401210908484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a715 : G x715 [x714,x713] := by decide +kernel
def c715 := ticket x715 [c714,c713] a715
def x716 : Box := ⟨(72,⟨[31,47,16381,36067,48991,131071,223087],[],316913168648836608571197031561,99,223088⟩), unpack 41 0x123091049c240121090848424212000f84882421200908480244121091048824212109084802401210900480242120090048824212109084842421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a716 : G x716 [x665] := by decide +kernel
def c716 := ticket x716 [c665] a716
def x717 : Box := ⟨(70,⟨[47,191,16381,36067,48991,149503,253951,1048573],[],2658456684794427030423011540753726837,122,1048574⟩), unpack 55 0x4882481240908484240121091848c24412109004802421200900484244121090048024012109004802461220910488246122090848024212009084802401200900484240122091048424012009004802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a717 : G x717 [] := by decide +kernel
def c717 := ticket x717 [] a717
def x718 : Box := ⟨(73,⟨[31,47,73,191,16381,36067,48991,131071],[],19807161826869018962593966529,95,131072⟩), unpack 47 0x49807e12409084882421220908480240121090848003e12109084802441210908480240121090848024812109004882441220908484242121090048024012109004842441200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a718 : G x718 [x715,x716] := by decide +kernel
def c718 := ticket x718 [c715,c716] a718
def x719 : Box := ⟨(72,⟨[47,191,1531,16381,36067,63487,131071,149503],[],2596159049346275267449060901542883,112,149504⟩), unpack 35 0x48824612309084842401210908484240120092048824212009104882421210908480240121090048824212009004842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a719 : G x719 [] := by decide +kernel
def c719 := ticket x719 [] a719
def x720 : Box := ⟨(74,⟨[31,47,73,191,16381,36067,48991],[],151117805058853743105599,78,48992⟩), unpack 52 0x9300fc244123090048803e12009004882401200910488244122091848c24412209084802421200900484242120090048424212109084802401210908480240121090848024012209084842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a720 : G x720 [x717,x718] := by decide +kernel
def c720 := ticket x720 [c717,c718] a720
def x721 : Box := ⟨(74,⟨[47,73,191,1531,16381,36067,63487],[],9671584598777580778867643,84,63488⟩), unpack 36 0x92049003e12309084802441220908484244122090848024012009004842401200908484242120090048824212109004802441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a721 : G x721 [x719] := by decide +kernel
def c721 := ticket x721 [c719] a721
def x722 : Box := ⟨(68,⟨[127,191,16381,63487,106783,131071,149503,16777183,25083391],[],5708990960477370128202194924876811676290902461,153,25083392⟩), unpack 54 0x24c1230910484240120090848024012309104842401200908480240121092048c24012109004802441210900480242120090048424812309104802401210900484240122090848024012109004802441210908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a722 : G x722 [] := by decide +kernel
def c722 := ticket x722 [] a722
def x723 : Box := ⟨(69,⟨[127,191,16381,48991,63487,106783,131071,149503,16777183],[],11150373414214483199291265346246043082180061,144,16777184⟩), unpack 35 0x4a003e12309004802401220900480246123090848424012109084842401200908480244120090048c24212009084802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a723 : G x723 [x722] := by decide +kernel
def c723 := ticket x723 [c722] a723
def x724 : Box := ⟨(72,⟨[73,127,191,16381,48991,63487,106783,131071],[],324521386344240847946162012055397,109,131072⟩), unpack 49 0x124091049803e12509104842401200908480244121090048024012009104842421200900484242120090848424012009084802421220908480240121091048824212109004802421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a724 : G x724 [x723] := by decide +kernel
def c724 := ticket x724 [c723] a724
def x725 : Box := ⟨(70,⟨[47,191,16381,48991,63487,131071,144271,149503,524287],[],174225018934571536316980073303824491517853,138,524288⟩), unpack 55 0x4882421210920488244123091048424012009084802401220908480240123092048c24412109004802421200900488242120090048424012009184882421200900484240120091048424012009104802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a725 : G x725 [] := by decide +kernel
def c725 := ticket x725 [] a725
def x726 : Box := ⟨(73,⟨[47,71,191,16381,48991,63487,74167],[],618977595894933225483535021,90,74168⟩), unpack 48 0x918488242120090048824a1230908488244121090848024012109004842421210908484240122090848024012409104842401200900488244121090048024212009004802401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a726 : G x726 [] := by decide +kernel
def c726 := ticket x726 [] a726
def x727 : Box := ⟨(74,⟨[47,71,73,127,191,16381,48991,63487],[],77373242702845280697046573,87,63488⟩), unpack 55 0x4a00be12501f848824212109084842401200908480242120090049824612200f848024212109004802441210910484242120090048024212009104842401200908480240122090848024212009104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a727 : G x727 [x725,x724,x726] := by decide +kernel
def c727 := ticket x727 [c725,c724,c726] a727
def x728 : Box := ⟨(74,⟨[31,73,127,191,16381,48991,106783],[],1208964638126292476210491,81,106784⟩), unpack 29 0x124092048c246122090848024012109004802421200900484244121090048024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a728 : G x728 [] := by decide +kernel
def c728 := ticket x728 [] a728
def x729 : Box := ⟨(74,⟨[31,47,71,73,127,191,16381,48991,131071],[],4951927750932374302983608179,93,131072⟩), unpack 26 0x24c123090848024012009184842441210900480242120090048824212009004842401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a729 : G x729 [] := by decide +kernel
def c729 := ticket x729 [] a729
def x730 : Box := ⟨(75,⟨[31,47,71,191,1531,16381,18541],[],2361202019486067570139,72,18542⟩), unpack 54 0x24c05f09184902401200908484242120090048424212009000fc03e1210918488242120090048824212009004842421200918484242120092048c2441210900480240120090848024012009204842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a730 : G x730 [x609,x608,x610] := by decide +kernel
def c730 := ticket x730 [c609,c608,c610] a730
def x731 : Box := ⟨(75,⟨[31,47,127,191,1531,16381,20731],[],4722430943966314231013,73,20732⟩), unpack 48 0x9284942481210908484242120090848024412009004800fe05f092048424212009104842401200908484240120090048c07e12109184882421200908480242121090048024212000f8484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a731 : G x731 [x649,x648,x645,x646] := by decide +kernel
def c731 := ticket x731 [c649,c648,c645,c646] a731
def x732 : Box := ⟨(75,⟨[71,73,127,191,1531,16381,23311],[],18889824618811867778207,75,23312⟩), unpack 43 0x4a00be03f09204882401220910484240120090848024412209004802421210908480242120090007c2481210900488242120090048424012009104842401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a732 : G x732 [x663,x662,x664] := by decide +kernel
def c732 := ticket x732 [c663,c662,c664] a732
def x733 : Box := ⟨(75,⟨[31,47,71,73,127,191,16381,48991],[],37780498744439077316749,76,48992⟩), unpack 41 0x12902f849024412209104842441210900480242120090048824212009004882421200910484240120090048007e01f090848024612109004842401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a733 : G x733 [x729,x728,x727] := by decide +kernel
def c733 := ticket x733 [c729,c728,c727] a733
def x734 : Box := ⟨(75,⟨[31,47,73,191,1531,16381,36067],[],4722527801945358957659,73,36068⟩), unpack 40 0x9380fc03e124091048824412109004802401220908480240122091048824212009004802441210900480242120090048824212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a734 : G x734 [x721,x720] := by decide +kernel
def c734 := ticket x734 [c721,c720] a734
def x735 : Box := ⟨(75,⟨[47,71,73,127,191,1531,16381,63487],[],2417963188709275678128193,82,63488⟩), unpack 40 0x920488244122090848024012009084802441240910488242120090048024412009004802401210908480246122090848024212009104842401200910480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a735 : G x735 [] := by decide +kernel
def c735 := ticket x735 [] a735
def x736 : Box := ⟨(67,⟨[191,745951,1048573,2096893,25083391,84250303],[],170141184182970058331513332265003762089,128,84250304⟩), unpack 51 0x49024812009104842401200908480240124091848c244121090848024012309084802421210900480240121090848424012109004882421200900484240120091848824212009004842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a736 : G x736 [] := by decide +kernel
def c736 := ticket x736 [] a736
def x737 : Box := ⟨(70,⟨[71,191,18541,48991,745951,1048447,1048573],[],2596149812700320856981722243805647,112,1048574⟩), unpack 49 0x122091048c03e123091048c2421210900488242121090048024212109004882421200900488248123090848424012109084802401210900484240120090848424212009084802401220900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a737 : G x737 [x736] := by decide +kernel
def c737 := ticket x737 [c736] a737
def x738 : Box := ⟨(72,⟨[71,191,8191,18541,48991,524287,745951],[],10141229549910906328879724869829,104,745952⟩), unpack 54 0x24a12500f8488244122091848824212109004802441210900480242120090848024412009004842401220910480244121090048424012209084802401210908480240123090848024212209004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a738 : G x738 [x737] := by decide +kernel
def c738 := ticket x738 [c737] a738
def x739 : Box := ⟨(73,⟨[71,191,8191,18541,23311,48991,524287],[],316913848279542674294310573269,99,524288⟩), unpack 40 0x92807c248124091048424212009084802441220910484240120090048424212009084802401220908480240122090848024012109004882421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a739 : G x739 [x738] := by decide +kernel
def c739 := ticket x739 [c738] a739
def x740 : Box := ⟨(75,⟨[71,191,1531,8191,18541,23311],[],18889958952423099771767,75,23312⟩), unpack 49 0x12409204902421210900484240121090848024001f090848824212109004802401230910488242122091848824212009004802401220900480240120091848824212009004842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a740 : G x740 [x739] := by decide +kernel
def c740 := ticket x740 [c739] a740
def x741 : Box := ⟨(73,⟨[127,191,8191,20731,23311,48991,131071],[],158456920213114710668581809259,98,131072⟩), unpack 33 0x12409104802421200918484242120091048424412309104842441200900480244121090048024012109004802421200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a741 : G x741 [] := by decide +kernel
def c741 := ticket x741 [] a741
def x742 : Box := ⟨(75,⟨[127,191,1531,8191,20731,23311],[],37780133148705667708489,76,23312⟩), unpack 50 0x24812400f848c24412309104802401210900480246122090048424012109004802421210908480240121090848824212009004802461220918488242120090048424012009004842401200908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a742 : G x742 [x741] := by decide +kernel
def c742 := ticket x742 [c741] a742
def x743 : Box := ⟨(76,⟨[47,73,127,191,1531,8191,8803],[],2361205292951486187497,72,8804⟩), unpack 43 0x49c24e0ff06f82fc24812209084802401210908484240121090848024012209084802401210908480242121090027c0fe05f01f807c24612209084802421210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a743 : G x743 [x20,x23,x22,x19,x21,x9,x11,x10] := by decide +kernel
def c743 := ticket x743 [c20,c23,c22,c19,c21,c9,c11,c10] a743
def x744 : Box := ⟨(76,⟨[31,47,71,127,191,1531,8191,9343],[],75559065411313178920909,77,9344⟩), unpack 43 0x4ac248122090848024012009004801fe0df05f827c0fe12502f80fc244121091048424212009004842421200908488242121090848024012000f84882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a744 : G x744 [x563,x560,x561,x566,x564,x567,x565,x562] := by decide +kernel
def c744 := ticket x744 [c563,c560,c561,c566,c564,c567,c565,c562] a744
def x745 : Box := ⟨(76,⟨[31,47,71,191,1531,8191,18541],[],1180673081106793203529,71,18542⟩), unpack 34 0x24a01f091848c2441220910484240120090048024212009004842441210900480244121090048424012209084842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a745 : G x745 [x740] := by decide +kernel
def c745 := ticket x745 [c740] a745
def x746 : Box := ⟨(76,⟨[31,47,71,73,127,191,1531,16381],[],1180664684895924299809,71,16382⟩), unpack 30 0x2520bf04f81fc0be03f00f848824212209084802401220900484240121090848824212109004802441200908484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a746 : G x746 [x735,x733,x734,x732,x731,x730] := by decide +kernel
def c746 := ticket x746 [c735,c733,c734,c732,c731,c730] a746
def x747 : Box := ⟨(76,⟨[31,71,127,191,1531,8191,13723],[],2361301451398249581167,72,13724⟩), unpack 24 0x92017c07e01f09204882421210900480244122090848024012109004882421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a747 : G x747 [x583,x581,x582] := by decide +kernel
def c747 := ticket x747 [c583,c581,c582] a747
def x748 : Box := ⟨(76,⟨[71,73,127,191,1531,8191,23311],[],9445488886678957876277,74,23312⟩), unpack 23 0x49024412309184842441210900480242120090048424012009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a748 : G x748 [] := by decide +kernel
def c748 := ticket x748 [] a748
def x749 : Box := ⟨(73,⟨[47,127,191,1531,9343,70423,131071,524287],[],20282422869285894299476040500829,105,524288⟩), unpack 53 0x124091048c2481220918480242121090048024012009084842401200900480240122091048c2461220908480240123091048424012009084802401200908480240120090848024412209104842401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a749 : G x749 [] := by decide +kernel
def c749 := ticket x749 [] a749
def x750 : Box := ⟨(75,⟨[47,127,191,1531,9343,70423],[],295150912993894352477,69,70424⟩), unpack 35 0x49024601f09104842421210908480240121090048824612209004882441210900480240121090048424012209084802401210908484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a750 : G x750 [x749] := by decide +kernel
def c750 := ticket x750 [c749] a750
def x751 : Box := ⟨(77,⟨[47,73,127,191,1531,8803],[],288268256983455767,59,8804⟩), unpack 44 0x918490244125090048024212009084802401230900488240120090007c246122090848024012109004802421200918488242121090048024212009004882441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a751 : G x751 [x750] := by decide +kernel
def c751 := ticket x751 [c750] a751
def x752 : Box := ⟨(77,⟨[31,47,71,73,127,191,1531,8191],[],590368380073409189899,70,8192⟩), unpack 40 0x95037c17e09f03f817c24803f09104842421210900484240121090048003e12209104842401200908480246123091048424012009084802401210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a752 : G x752 [x748,x742,x745,x746,x747,x744,x743] := by decide +kernel
def c752 := ticket x752 [c748,c742,c745,c746,c747,c744,c743] a752
def x753 : Box := ⟨(77,⟨[71,73,127,191,1531,5827],[],288251535319014479,59,5828⟩), unpack 39 0x498244123090848424412009004842401200900488244122090048024012209104842401200900488242122090848024212009004882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a753 : G x753 [] := by decide +kernel
def c753 := ticket x753 [] a753
def x754 : Box := ⟨(77,⟨[31,73,127,191,1531,6673],[],144128902971589981,58,6674⟩), unpack 32 0x91848c2461210908484240122091048424012009004802421210908480242121090048c24412109004802421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a754 : G x754 [] := by decide +kernel
def c754 := ticket x754 [] a754
def x755 : Box := ⟨(78,⟨[31,47,71,73,127,191,1531],[],72075250894079989,57,1532⟩), unpack 51 0x4a413e07f091817c246122091048c24212209084842401200910484242121090048024012009004842421200900488244121090048024212001f807c244122090848424012109004842421210900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a755 : G x755 [x751,x752,x5,x754,x753] := by decide +kernel
def c755 := ticket x755 [c751,c752,c5,c754,c753] a755
def x756 : Box := ⟨(70,⟨[71,73,127,191,7927,131071,144061,2096893],[],10141205573853335476182159950447,104,2096894⟩), unpack 49 0x12609184842401200900494244121091048424012009084802441240908488240120090848424012109004802401210908480242120090048c244121090048024012009084882401200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a756 : G x756 [] := by decide +kernel
def c756 := ticket x756 [] a756
def x757 : Box := ⟨(69,⟨[73,127,7927,72031,131071,524221,524287,1735807],[],85070612324358345491956749749273060141,127,1735808⟩), unpack 47 0x48825412209084842401200908480246122090048024212109004802441210900480248123090848024212009004842401210900480246121090048424012009084802421200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a757 : G x757 [] := by decide +kernel
def c757 := ticket x757 [] a757
def x758 : Box := ⟨(71,⟨[71,73,127,191,7927,72031,131071,262111,524287],[],332307904741264249527398090218359113,119,524288⟩), unpack 53 0x1250918488240120091048424412209084802401220908480240120090049024612209084802421210900488244120090048424012009104842401200910488242120090048424012009104802421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a758 : G x758 [] := by decide +kernel
def c758 := ticket x758 [] a758
def x759 : Box := ⟨(71,⟨[71,73,127,191,7927,72031,131071,524221],[],1267654055257662697585491749189,101,524222⟩), unpack 34 0x24a12300f84882461210908484240122090048024012009004882441210910488240120091048424012009004802441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a759 : G x759 [x757] := by decide +kernel
def c759 := ticket x759 [c757] a759
def x760 : Box := ⟨(70,⟨[7927,8191,72031,131071,331711,388111,524287],[],10633834065198150827580400471092742823,124,524288⟩), unpack 56 0x91048c2461220910480244121090848024012009084942441210900480242120090848024212009004842441220928490242120090848024212009004842401210900484240120090848024212009084842421200900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a760 : G x760 [] := by decide +kernel
def c760 := ticket x760 [] a760
def x761 : Box := ⟨(71,⟨[127,191,7927,8191,72031,131071,331711,524287],[],664616341509288694792514961511775401,120,524288⟩), unpack 36 0x91049024612209104882441240900480242121090048024012009004842421200908484242120090048824212009004842401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a761 : G x761 [] := by decide +kernel
def c761 := ticket x761 [] a761
def x762 : Box := ⟨(70,⟨[71,73,7927,8191,72031,131071,524287,776221],[],332307888225243523236473816655982309,119,776222⟩), unpack 46 0x24812409104842461230908480242121090848024012209084802401200900488242121090848024012209084882441220908484240120090048024012009104842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a762 : G x762 [] := by decide +kernel
def c762 := ticket x762 [] a762
def x763 : Box := ⟨(71,⟨[71,73,7927,8191,72031,131071,388111,524287],[],166154158167567598721022865209998119,118,524288⟩), unpack 55 0x49003e123092048c244121090048424012209104802401200908480244122091048024012009084802421200900488244122091048424412009004802401210900484240122090848024012209084842421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a763 : G x763 [x762] := by decide +kernel
def c763 := ticket x763 [c762] a763
def x764 : Box := ⟨(72,⟨[71,73,127,191,7927,8191,131071,144061],[],39614140948266158972063940389,96,144062⟩), unpack 47 0x49824212109084882441200900488242120090048c24812209184842401210900480240121090048424012000f84882401200910488240121090048024412009004882441200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a764 : G x764 [x756] := by decide +kernel
def c764 := ticket x764 [c756] a764
def x765 : Box := ⟨(72,⟨[71,127,7927,8191,72031,131071,223087],[],316913906855478280196731781071,99,223088⟩), unpack 47 0x48c242121090848024612409084842421200908488242120090048824212209004802401210908480244121091848c2441210900480242120090048424012009084802421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a765 : G x765 [] := by decide +kernel
def c765 := ticket x765 [] a765
def x766 : Box := ⟨(72,⟨[71,73,127,191,7927,72031,131071,262111],[],633828236712457584352459798199,100,262112⟩), unpack 33 0x1260910484242121090048024c1200910488242120090848024012109004882441210900480242120090848424012001f807c240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a766 : G x766 [x758,x759] := by decide +kernel
def c766 := ticket x766 [c758,c759] a766
def x767 : Box := ⟨(72,⟨[127,191,7927,8191,72031,131071,331711],[],1267657488187364353479134446423,101,331712⟩), unpack 24 0x91848c07e1220918480242121090048024012209104842441210908480240120090848003e120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a767 : G x767 [x761,x760] := by decide +kernel
def c767 := ticket x767 [c761,c760] a767
def x768 : Box := ⟨(72,⟨[71,127,191,7927,8191,72031,131071,149503],[],40564890580685484770211309354209,106,149504⟩), unpack 23 0x49024812009084842401220908480240120091048424012009104882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a768 : G x768 [] := by decide +kernel
def c768 := ticket x768 [] a768
def x769 : Box := ⟨(71,⟨[71,73,127,191,7927,144061,524221],[],19342879140208230299195729,85,524222⟩), unpack 30 0x24a1260908480242122090048024212209104842401200900484242120090848424212009004842401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a769 : G x769 [] := by decide +kernel
def c769 := ticket x769 [] a769
def x770 : Box := ⟨(71,⟨[127,191,7927,144061,262111,331711],[],618971447237059453555205563,90,331712⟩), unpack 29 0x123090848c248122091048424012009004842401200900480240121091848c24412109004802421200900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a770 : G x770 [] := by decide +kernel
def c770 := ticket x770 [] a770
def x771 : Box := ⟨(72,⟨[71,73,7927,8191,144061,388111],[],4835734999129072422382357,83,388112⟩), unpack 42 0x244123091848c246121090048424012009084842401200910484240120090048824412209104842421200900484240122090848024012109084842401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a771 : G x771 [] := by decide +kernel
def c771 := ticket x771 [] a771
def x772 : Box := ⟨(72,⟨[127,191,7927,8191,144061,331711],[],19342931522594450381978203,85,331712⟩), unpack 37 0x122091849424012309004842421200908480244121090048424012109004802421220908484240120090848424012109084882441210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a772 : G x772 [] := by decide +kernel
def c772 := ticket x772 [] a772
def x773 : Box := ⟨(72,⟨[71,73,127,191,7927,144061,262111],[],9671458019268818784353339,84,262112⟩), unpack 35 0x49007e12509084802421210900488240120090848424012000f84942441220900480242120091848824012009084802401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a773 : G x773 [x769,x770] := by decide +kernel
def c773 := ticket x773 [c769,c770] a773
def x774 : Box := ⟨(73,⟨[71,73,127,191,7927,8191,144061],[],302234216174944564183259,79,144062⟩), unpack 51 0x49c2481200908480244120090048024812109004902441200900488242120090848024212009004802401230908480246123091048024012209004802421200908484240120090017c07e01f0910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a774 : G x774 [x771,x772,x773] := by decide +kernel
def c774 := ticket x774 [c771,c772,c773] a774
def x775 : Box := ⟨(73,⟨[71,127,191,7927,8191,72031,149503],[],309487915562446954476667679,89,149504⟩), unpack 48 0x91848c24812209004802461200900480242120090048c24612209004802421200908484240120090048c24412009004802401210910488244121090848024012109004842421210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a775 : G x775 [] := by decide +kernel
def c775 := ticket x775 [] a775
def x776 : Box := ⟨(73,⟨[71,73,127,191,7927,8191,72031,131071],[],19807207964990939233496488919,95,131072⟩), unpack 38 0x2520bf09184842401220908480240121090027c0fe05f01f848c03e12109084842401200918484242121090048824612209004802401200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a776 : G x776 [x763,x767,x766,x765,x768,x764] := by decide +kernel
def c776 := ticket x776 [c763,c767,c766,c765,c768,c764] a776
def x777 : Box := ⟨(73,⟨[71,73,127,191,7927,72031,262111],[],4835762576866412740823369,83,262112⟩), unpack 29 0x1240918488242122091048424212009004842421200908484240121090048024412109084842421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a777 : G x777 [] := by decide +kernel
def c777 := ticket x777 [] a777
def x778 : Box := ⟨(73,⟨[71,191,2251,7927,8191,74167,131071],[],4951803971080495489669183523,93,131072⟩), unpack 54 0x2441220920490242122090848c24412009004842401200900484246122090848824412109004802401200908480240121090048824212109084802401210900480240124091848424212009004802421200900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a778 : G x778 [] := by decide +kernel
def c778 := ticket x778 [] a778
def x779 : Box := ⟨(73,⟨[73,191,2251,7927,8191,131071,144271],[],9903672827036141321284376437,94,144272⟩), unpack 26 0x248122091048424412009084842421200908484240121090048824412109004802401220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a779 : G x779 [] := by decide +kernel
def c779 := ticket x779 [] a779
def x780 : Box := ⟨(74,⟨[71,73,127,191,7927,8191,72031],[],151118157067474416411689,78,72032⟩), unpack 55 0x4a82481210908480244121090048424212009004800fe05f09204882401200910480242121090848024412109184802401200910484240121090048424003f0910488242121090848024012000f84882421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a780 : G x780 [x777,x775,x774,x776] := by decide +kernel
def c780 := ticket x780 [c777,c775,c774,c776] a780
def x781 : Box := ⟨(74,⟨[71,73,127,191,2251,7927,8191,131071],[],618983842084583085263297699,90,131072⟩), unpack 40 0x93007c246123091048424212109004802421200900484240120090848824212009004902461220908480240121090048024412109004802421200900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a781 : G x781 [x779] := by decide +kernel
def c781 := ticket x781 [c779] a781
def x782 : Box := ⟨(75,⟨[71,73,127,191,2251,7927,8191],[],4722507969608708907869,73,8192⟩), unpack 41 0x128092048024212009184802421210908480240121090017c24403f091048424012000f848c2421220908480240121090048024412109004802421200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a782 : G x782 [x781,x778,x780] := by decide +kernel
def c782 := ticket x782 [c781,c778,c780] a782
def x783 : Box := ⟨(74,⟨[71,127,191,991,8191,9343,72031],[],2417936736086793275076167,82,72032⟩), unpack 34 0x24812409184882441210900480240123091048424012009084802401200908488242120090048424012009104842401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a783 : G x783 [] := by decide +kernel
def c783 := ticket x783 [] a783
def x784 : Box := ⟨(76,⟨[71,73,127,191,991,2251,8191],[],590387964915129371477,70,8192⟩), unpack 54 0x24a123091848c242121090048824012109084802421200910488242120090048024001f09104802401250910488242121090048024012209084882421200900480244121090048024412109004802401210900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a784 : G x784 [x783] := by decide +kernel
def c784 := ticket x784 [c783] a784
def x785 : Box := ⟨(74,⟨[71,127,191,2971,6007,8191,9343],[],604522011535306617987419,80,9344⟩), unpack 55 0x48c2461230908480242120090048c24612109004842401200900480246120090848024012309184882441200908480242120090848824212009004802461230908488242120090048424012009084802401200910484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a785 : G x785 [] := by decide +kernel
def c785 := ticket x785 [] a785
def x786 : Box := ⟨(68,⟨[6007,9343,16381,131071,290701,18023491],[],162259288415980765643709906566237,108,18023492⟩), unpack 40 0x920490242121090048024212209104842421200900480240123090848824012009084882441210908480242120090848424012009104842421210900480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a786 : G x786 [] := by decide +kernel
def c786 := ticket x786 [] a786
def x787 : Box := ⟨(69,⟨[71,191,761,6007,9343,16381,63463,131071,524287],[],10633841613086438733584172548810822707,124,524288⟩), unpack 54 0x248122091048424212009084802441200900488246124092848024612109004802401220900480242120090048c246120090048024412009004842401220910484240120090048424012109004802401210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a787 : G x787 [] := by decide +kernel
def c787 := ticket x787 [] a787
def x788 : Box := ⟨(72,⟨[71,191,761,6007,7933,9343,16381],[],19343334474649971489502081,85,16382⟩), unpack 53 0x12309204842441220910484240120090048024a1250908488242121090048424003f091848c242120091048424012009084802401210900488240121090048003e121090048024012109004802421210900484242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a788 : G x788 [x787,x786] := by decide +kernel
def c788 := ticket x788 [c787,c786] a788
def x789 : Box := ⟨(74,⟨[71,73,191,991,6007,6091,8191],[],75562185616360897802237,77,8192⟩), unpack 52 0x910490244121091048c2441210918488244121090048024012109004802401210900480240121090048c242120091048c242120090848c2401210908480240120090848024012209084882401200908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a789 : G x789 [] := by decide +kernel
def c789 := ticket x789 [] a789
def x790 : Box := ⟨(77,⟨[71,73,191,751,991,1523],[],288377381617129603,59,1524⟩), unpack 56 0x920490248122090848024001f090848024012209104842441200900484240120091048424212009084802401230910488242122090848424012209004802421200900488242121090048424012009084882421200908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a790 : G x790 [x789] := by decide +kernel
def c790 := ticket x790 [c789] a790
def x791 : Box := ⟨(78,⟨[71,73,127,191,751,991],[1],72141682466268141,57,992⟩), unpack 42 0x24e01f091848824212209084802401210908480242120090048c2441210900480242120090048c2441210900480242121090048424012209084802401210908480242120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a791 : G x791 [x790] := by decide +kernel
def c791 := ticket x791 [c790] a791
def x792 : Box := ⟨(79,⟨[47,71,73,127,191,743],[],1128335083843607,51,744⟩), unpack 52 0x90848c244122092807c24812109104842401200908488242121090048024412209084802401220908480240120090848424012109004802421200910488242120090048824212009084802421220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a792 : G x792 [x785] := by decide +kernel
def c792 := ticket x792 [c785] a792
def x793 : Box := ⟨(79,⟨[31,71,73,127,191,563],[],563925208852051,50,564⟩), unpack 51 0x48c24612309200fc2461220908484240121090048c246123090848024212009004802401210900480240121090048424001f09004882421220910484242120090048424012009084802421220908480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a793 : G x793 [x784,x782] := by decide +kernel
def c793 := ticket x793 [c784,c782] a793
def x794 : Box := ⟨(79,⟨[31,71,73,127,191,751],[1],2256702478763181,52,752⟩), unpack 40 0x93848c246122091048c24403f09104842401200908484242120090048024212109004842421200900484242120090007c24012109004842401220900484240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a794 : G x794 [x791,x788] := by decide +kernel
def c794 := ticket x794 [c791,c788] a794
def x795 : Box := ⟨(80,⟨[31,47,71,73,127,191],[1],141231713051757,48,192⟩), unpack 44 0x9404980fe123091048424412109184882421200900484240120090848024212009084882401200900484240122090848024012109004800be03f00f84842401220900480240120⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a795 : G x795 [x794,x792,x793,x755] := by decide +kernel
def c795 := ticket x795 [c794,c792,c793,c755] a795
theorem certified : Closed true (80, after ElevenResidual127.start127 191) :=
  c795.property
end OMA.Minimum191

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  refine ⟨0, ?_⟩
  intro p S
  dsimp only
  intro pp large _ pr bal blocked total _ hm least
  exact False.elim (OMA.ElevenResidual127.close_at_minimum (fuel := 80)
    OMA.Minimum191.certified pp large pr bal (fun r hr => (blocked r hr).2.2)
    total hm least (by decide +kernel) (by decide))

#print axioms OMA.solution
