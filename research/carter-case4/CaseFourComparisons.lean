import CaseFourWords

namespace CaseFour.CNF

theorem holds_of_eval {a : Val} {c : Clause} (h : evalClause a c = true) : Holds a c := by
  simpa [Holds,evalClause,List.any_eq_true] using h

private theorem evaluate_rules (a : Val) (g : Sym) (v : Cell → Bool)
    (cell : ∀ p, a (.entry p) = v p) (xs : List Compared) (k : Nat)
    (prev : Option Var) (active : Bool) (prevOk : (prev.map a).getD true = active)
    (aux : ∀ t < xs.length, a (.aux g (k+t)) = (flags v active xs)[t]!) :
    (compareRules g k prev xs).map (evalClause a) =
      Lex.clauses active (xs.map (fun p => v p.1)) (xs.map (fun p => v p.2)) := by
  induction xs generalizing k prev active with
  | nil => rfl
  | cons xy xs ih =>
    obtain ⟨x,y⟩ := xy
    let next := active && (v x == v y)
    have eqnext : a (.aux g k) = next := by
      simpa [flags,next] using aux 0 (by simp)
    have htail : ∀ t < xs.length, a (.aux g (k+1+t)) = (flags v next xs)[t]! := by
      intro t ht
      have e := aux (t+1) (by simpa using ht)
      simpa [flags,next,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e
    have tailEq :=  ih (k+1) (some (.aux g k)) next (by simpa using eqnext) htail
    have pref : evalClause a (prev.toList.map (fun z => (z,false))) = !active := by
      cases prev <;> simp_all [evalClause]
    simp only [compareRules,List.map_cons,Lex.clauses,List.isEmpty_map]
    split <;> simp only [List.map_cons,List.map_nil,tailEq]
    all_goals simp only [evalClause,List.any_append,List.any_cons,List.any_nil,
      Bool.or_false,beq_false,beq_true,cell,eqnext] at pref ⊢
    all_goals rw [pref]
    all_goals cases active <;> cases hx : v x <;> cases hy : v y <;> simp [next,hx,hy]

theorem comparison_sound {A} (N : NormalForm A) (g : Sym) :
    Satisfies (valuation N) (compareRules g 0 none (compared g)) := by
  have e := evaluate_rules (valuation N) g (fun p => N.bit p.1 p.2) (by rintro ⟨_,_⟩; rfl)
    (compared g) 0 none true rfl (fun t _ => by simp [valuation])
  obtain ⟨left,right⟩ := actual_words N g
  rw [left,right] at e
  have good := N.global g
  rw [← e] at good
  intro c hc
  exact holds_of_eval (List.all_eq_true.mp good _ (List.mem_map.mpr ⟨c,hc,rfl⟩))

end CaseFour.CNF
