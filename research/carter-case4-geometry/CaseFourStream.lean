import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace CaseFour.RUP
open Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal

/-- The Carter LRAT consists entirely of RUP additions and deletions. A
verified empty clause ends the derivation. A failed action rejects it. -/
inductive Replay (n : Nat) where
  | active (formula : DefaultFormula n)
  | refuted
  | rejected

def advance (state : Replay n) (action : IntAction) : Replay n :=
  match state with
  | .refuted => .refuted
  | .rejected => .rejected
  | .active f =>
    match intActionToDefaultClauseAction n action with
    | some (.del ids) => .active (Formula.delete f ids)
    | some (.addEmpty _ hs) =>
      if (Formula.performRupAdd f Clause.empty hs).2 then .refuted else .rejected
    | some (.addRup _ c hs) =>
      let (f',ok) := Formula.performRupAdd f c hs
      if ok then .active f' else .rejected
    | _ => .rejected

/-- For any model of the initial formula, a successful replay can only
reach another modeled formula. Rejection never establishes a contradiction. -/
def Compatible (a : PosFin n → Bool) : Replay n → Prop
  | .refuted => False
  | .rejected => True
  | .active f => Formula.ReadyForRupAdd f ∧ Entails.eval a f

theorem advance_sound {a : PosFin n → Bool} {s : Replay n} (h : Compatible a s)
    (action : IntAction) : Compatible a (advance s action) := by
  cases s with
  | rejected => trivial
  | refuted => exact h.elim
  | active f =>
    obtain ⟨ready,model⟩ := h
    cases e : intActionToDefaultClauseAction n action with
    | none => simp [advance,e,Compatible]
    | some step =>
      cases step with
      | del ids =>
        simp only [advance,e,Compatible]
        exact ⟨Formula.readyForRupAdd_delete f ids ready, Formula.limplies_delete a model⟩
      | addRat => simp [advance,e,Compatible]
      | addEmpty id hints =>
        simp only [advance,e]
        split
        next yes => exact addEmptyCaseSound f ready hints yes a model
        next => trivial
      | addRup id c hints =>
        obtain ⟨f',ok,eq⟩ : ∃ f' ok, Formula.performRupAdd f c hints = (f',ok) :=
          ⟨_,_,rfl⟩
        cases ok with
        | false => simp [advance,e,eq,Compatible]
        | true =>
          simp only [advance,e,eq,if_true,Compatible]
          exact ⟨(Formula.rupAdd_result f c hints f' ready eq).symm ▸
            Formula.readyForRupAdd_insert f c ready, (Formula.rupAdd_sound f c hints f' ready eq a).mp model⟩

theorem batch_sound {a : PosFin n → Bool} (xs : List IntAction) (s : Replay n)
    (h : Compatible a s) : Compatible a (xs.foldl advance s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih => exact ih _ (advance_sound h x)

def runChunk (s : Replay n) (actions : Array IntAction) : Replay n :=
  actions.foldl advance s

theorem chunks_sound {a : PosFin n → Bool} (chunks : List (Array IntAction)) (s : Replay n)
    (h : Compatible a s) : Compatible a (chunks.foldl runChunk s) := by
  induction chunks generalizing s with
  | nil => exact h
  | cons actions rest ih =>
    apply ih
    simpa [runChunk] using batch_sound actions.toList s h

theorem unsat_of_chunks (cnf : CNF Nat) (chunks : List (Array IntAction))
    (done : chunks.foldl runChunk (.active (CNF.convertLRAT cnf)) = .refuted) : cnf.Unsat := by
  apply CNF.unsat_of_convertLRAT_unsat
  intro a ha
  have good := chunks_sound chunks (.active (CNF.convertLRAT cnf))
    (a := a) ⟨CNF.convertLRAT_readyForRupAdd cnf,ha⟩
  simpa [done,Compatible] using good

theorem unsat_of_replay (cnf : CNF Nat) (xs : List IntAction)
    (done : xs.foldl advance (.active (CNF.convertLRAT cnf)) = .refuted) : cnf.Unsat := by
  apply CNF.unsat_of_convertLRAT_unsat
  intro a ha
  have good := batch_sound xs (.active (CNF.convertLRAT cnf))
    (a := a) ⟨CNF.convertLRAT_readyForRupAdd cnf,ha⟩
  simpa [done,Compatible] using good

/-- Read one binary action at a time. Fuel is an upper bound on the number of
actions. Neither malformed input nor exhausted input can establish unsat. -/
def scan : Nat → Replay n → ByteArray.Iterator → Bool
  | 0, .refuted, _ => true
  | 0, _, _ => false
  | _+1, .refuted, _ => true
  | _+1, .rejected, _ => false
  | k+1, .active f, it =>
    match Parser.Binary.parseAction it with
    | .error _ _ => false
    | .success it' act => scan k (advance (.active f) act) it'

private theorem scan_sound {a : PosFin n → Bool} (fuel : Nat) (s : Replay n)
    (it : ByteArray.Iterator) (h : Compatible a s) : scan fuel s it = false := by
  induction fuel generalizing s it with
  | zero => cases s <;> first | rfl | exact h.elim
  | succ k ih =>
    cases s with
    | rejected => rfl
    | refuted => exact h.elim
    | active f =>
      simp only [scan]
      split
      · rfl
      · exact ih _ _ (advance_sound h _)

def checkBinary (cnf : CNF Nat) (bytes : ByteArray) : Bool :=
  scan bytes.size (.active (CNF.convertLRAT cnf)) bytes.iter

theorem unsat_of_binary {cnf : CNF Nat} {bytes : ByteArray}
    (checked : checkBinary cnf bytes = true) : cnf.Unsat := by
  apply CNF.unsat_of_convertLRAT_unsat
  intro a ha
  have no := scan_sound (a := a) bytes.size (.active (CNF.convertLRAT cnf)) bytes.iter
    ⟨CNF.convertLRAT_readyForRupAdd cnf,ha⟩
  exact Bool.noConfusion (checked.symm.trans no)

end CaseFour.RUP
