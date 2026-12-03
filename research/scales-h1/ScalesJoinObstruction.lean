import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Tauto

namespace ScalesSearch

abbrev Sec := Fin 72
abbrev Site := Fin 16
abbrev Inside := Sec → Nat

/-- A common point of two secants that share none of the sixty known points.
At that point the secants partition the support into pairs. -/
def CanMeet (m : Inside) (r s : Sec) : Prop :=
  ∃ hit : Sec → Prop, hit r ∧ hit s ∧
    (∀ i : Site, ∃! t, hit t ∧ (m t).testBit i.val = true) ∧
    ∀ t u, hit t → hit u → t ≠ u → m t &&& m u = 0

def candidate (m : Inside) (r s t : Sec) : Bool :=
  (t == r || Nat.beq (m t &&& m r) 0) && (t == s || Nat.beq (m t &&& m s) 0)

def forkCheck (m : Inside) (r s : Sec) (a b c : Site) : Bool :=
  Nat.beq (m r &&& m s) 0 && (List.finRange 72).all fun t =>
    !(candidate m r s t) ||
      ((!((m t).testBit a.val) || (m t).testBit c.val) &&
       (!((m t).testBit b.val) || (m t).testBit c.val) &&
       (!((m t).testBit a.val) || !((m t).testBit b.val)))

theorem fork_excludes (m : Inside) (r s : Sec) (a b c : Site)
    (check : forkCheck m r s a b c = true) :
    m r &&& m s = 0 ∧ ¬ CanMeet m r s := by
  unfold forkCheck at check
  simp only [Bool.and_eq_true] at check
  obtain ⟨dis, rows⟩ := check
  refine ⟨Nat.eq_of_beq_eq_true dis, ?_⟩
  rintro ⟨hit,hr,hs,unique,apart⟩
  have ok (t : Sec) (ht : hit t) : candidate m r s t = true := by
    have first : (t == r || Nat.beq (m t &&& m r) 0) = true := by
      by_cases eq : t = r
      · simp [eq]
      · simp [apart t r ht hr eq]
    have second : (t == s || Nat.beq (m t &&& m s) 0) = true := by
      by_cases eq : t = s
      · simp [eq]
      · simp [apart t s ht hs eq]
    simp [candidate,first,second]
  have force (t : Sec) (ht : hit t) := List.all_eq_true.mp rows t (List.mem_finRange t)
  obtain ⟨u, hu, _⟩ := unique a
  obtain ⟨v, hv, _⟩ := unique b
  have fu := force u hu.1
  have fv := force v hv.1
  simp only [ok u hu.1, Bool.not_true, Bool.false_or, hu.2,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at fu
  simp only [ok v hv.1, Bool.not_true, Bool.false_or, hv.2,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at fv
  have uc : (m u).testBit c.val = true := by tauto
  have vc : (m v).testBit c.val = true := by tauto
  have eq := (unique c).unique ⟨hu.1,uc⟩ ⟨hv.1,vc⟩
  subst v
  simp_all

end ScalesSearch
