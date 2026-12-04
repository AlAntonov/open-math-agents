import CaseFourFormula

namespace CaseFour.CNF

/-- A clause can be cited by its geometric rule or by its position in one
of the fifteen comparisons, independently of the other 193,297 clauses. -/
inductive Source
  | geom (rule : Geom)
  | column (rule : ColRule)
  | comparison (g : Sym) (index : Nat)

def Source.clause : Source → Option Clause
  | .geom z => z.emit
  | .column z => z.emit
  | .comparison g k => (compareRules g 0 none (compared g))[k]?

theorem Source.sound_frame {A} (N : NormalForm A) (H : FrameGeometry A) (s : Source) (c : Clause)
    (h : s.clause = some c) : Holds (valuation N) c := by
  cases s with
  | geom z => exact z.sound_frame N H _ (fun _ _ => rfl) c h
  | column z => exact z.sound_frame N H _ (fun _ _ => rfl) c h
  | comparison g k => exact comparison_sound N g _ (List.mem_of_getElem? h)

theorem Source.sound {A} (N : NormalForm A) (H : Plane A) (s : Source) (c : Clause)
    (h : s.clause = some c) : Holds (valuation N) c :=
  Source.sound_frame N H.frameGeometry s c h

abbrev NumericClause := List (Nat × Bool)
def Deny (a : Nat → Bool) : NumericClause → Prop
  | [] => False
  | (i,b)::xs => a i = !b → Deny a xs

private theorem deny_of_hit {a : Nat → Bool} (xs : NumericClause)
    (h : ∃ l ∈ xs, a l.1 = l.2) : Deny a xs := by
  induction xs with
  | nil => simpa using h
  | cons l xs ih =>
    intro miss
    apply ih
    obtain ⟨w,hw,yes⟩ := h
    rcases List.mem_cons.mp hw with rfl | tail
    · cases w with | mk i b => cases b <;> simp_all
    · exact ⟨w,tail,yes⟩

def covers (s : Source) (c : NumericClause) : Bool :=
  s.clause.any fun d => d.all fun l => c.contains (number l.1,l.2)

def numericVal {A} (N : NormalForm A) (i : Nat) := valuation N (unnumber i)

theorem source_deny_frame {A} (N : NormalForm A) (H : FrameGeometry A) (s : Source) (c : NumericClause)
    (ok : covers s c = true) : Deny (numericVal N) c := by
  cases e : s.clause with
  | none => simp [covers,e] at ok
  | some d =>
    have inc : d.all (fun l => c.contains (number l.1,l.2)) = true := by simpa [covers,e] using ok
    obtain ⟨l,hl,hit⟩ := s.sound_frame N H d e
    apply deny_of_hit
    refine ⟨(number l.1,l.2),?_,?_⟩
    · simpa using List.all_eq_true.mp inc l hl
    · simpa [numericVal,roundtrip] using hit

theorem source_deny {A} (N : NormalForm A) (H : Plane A) (s : Source) (c : NumericClause)
    (ok : covers s c = true) : Deny (numericVal N) c :=
  source_deny_frame N H.frameGeometry s c ok

end CaseFour.CNF
