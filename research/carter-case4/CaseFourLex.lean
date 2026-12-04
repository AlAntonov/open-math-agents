import Std

namespace CaseFour.Lex

/-- Big-endian binary value of a fixed-length vector. -/
def score : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + score bs

theorem score_bound (bs : List Bool) : score bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [score, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      Nat.pow_succ] <;> omega

/-- The three clauses per nonfinal comparator position in the Carter
encoder. The auxiliary bit is true precisely while the prefixes agree. -/
def clauses : Bool → List Bool → List Bool → List Bool
  | active, x :: xs, y :: ys =>
    let next := active && (x == y)
    let test := !active || !x || y
    if xs.isEmpty then [test] else
      test :: (!active || !x || next) :: (!active || y || next) :: clauses next xs ys
  | _, _, _ => []

theorem satisfies (xs ys : List Bool) (hl : xs.length = ys.length) (active : Bool)
    (h : active = true → score xs ≤ score ys) :
    (clauses active xs ys).all id = true := by
  induction xs generalizing ys active with
  | nil => simp [clauses]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have hl' : xs.length = ys.length := by simpa using hl
      have low := score_bound ys
      have localOrder : active = true → x = true → y = true := by
        intro ha hx
        specialize h ha
        cases y <;> simp_all [score] <;> omega
      have tailOrder : (active && (x == y)) = true → score xs ≤ score ys := by
        intro he
        have ⟨ha, heq⟩ := Bool.and_eq_true_iff.mp he
        have eq : x = y := by simpa using heq
        simpa [score, eq, hl'] using h ha
      have tail := ih ys hl' (active && (x == y)) tailOrder
      simp only [clauses]
      split <;> cases active <;> cases x <;> cases y <;> simp_all

/-- A nonempty set of realizations has a least natural-number score. -/
theorem least {α : Type} (f : α → Nat) (x : α) : ∃ y, ∀ z, f y ≤ f z := by
  have go : ∀ n (u : α), f u = n → ∃ y, ∀ z, f y ≤ f z := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hu
      classical
      by_cases lower : ∃ z, f z < n
      · obtain ⟨z, hz⟩ := lower
        exact ih (f z) hz z rfl
      · exact ⟨u, fun z => by have hn : ¬ f z < n := fun h => lower ⟨z, h⟩; omega⟩
  exact go _ x rfl

end CaseFour.Lex
