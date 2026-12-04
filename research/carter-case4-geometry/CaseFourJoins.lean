import CaseFourFrame

namespace CaseFour
open ProfileTransport ProfileTransport.Carter

def inside (c : Col) : Fin 111 := ⟨c.val, by omega⟩
def small (c : Fin 16) : Col := ⟨c.val, by omega⟩
def heavy (h : Fin 8) : Row := ⟨h.val, by omega⟩
def ends (r : Row) : Fin 16 × Fin 16 :=
  (Fin.ofNat 16 (supportPair r).1, Fin.ofNat 16 (supportPair r).2)

def signature (r : Row) := (List.finRange 16).map fun c => known r (small c)

private theorem different : ∀ i j : Row, signature i = signature j → i = j := by
  have check : (List.finRange 80).all (fun i =>
      ((List.finRange 80).map signature).idxOf (signature i) == i.val) = true := by decide
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at check
  intro i j h
  apply Fin.ext
  rw [← check i, ← check j, h]

private def pairOK (r : Row) : Bool :=
  decide (r.val < 8) || (decide ((ends r).1 ≠ (ends r).2) &&
  ((List.finRange 8).all fun h =>
    !(known (heavy h) (small (ends r).1) == some true &&
      known (heavy h) (small (ends r).2) == some true)) &&
  ((List.finRange 60).all fun c => known r c ==
    (if c.val < 16 then some (c.val == (ends r).1.val || c.val == (ends r).2.val) else none)))

private theorem allPairs (r : Row) : pairOK r = true := by
  have check : (List.finRange 80).all pairOK = true := by decide
  exact List.all_eq_true.mp check _ (List.mem_finRange _)

/-- The weight-16 branch has eight four-secants. A different line through
two of the sixteen support points contains exactly those two. -/
def Thin {L P} (inc : L → P → Bool) (h : Fin 8 → L) (s : Fin 16 → P) : Prop :=
  ∀ l, (∀ i, l ≠ h i) → ∀ a b : Fin 16, a ≠ b → inc l (s a) = true →
    inc l (s b) = true → ∀ c, inc l (s c) = true → c = a ∨ c = b

theorem build_frame_on_support {L P} (inc : L → P → Bool) (h : Fin 8 → L) (p : Col → P)
    (pinj : ∀ i j, p i = p j → i = j)
    (ht : ∀ i j, known (heavy i) j = some (inc (h i) (p j)))
    (join : ∀ a b : Fin 16, p (small a) ≠ p (small b) →
      ∃ l, inc l (p (small a)) = true ∧ inc l (p (small b)) = true)
    (thin : Thin inc h (fun c => p (small c))) : Nonempty (Frame inc) := by
  classical
  have pick (r : Row) : ∃ l : L, ∀ c b, known r c = some b → inc l (p c) = b := by
    by_cases hr : r.val < 8
    · let i : Fin 8 := ⟨r.val, hr⟩
      have hi : heavy i = r := rfl
      exact ⟨h i, fun c b hb => Option.some.inj ((ht i c).symm.trans (hi ▸ hb))⟩
    have ok := allPairs r
    simp only [pairOK, decide_eq_false hr, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at ok
    obtain ⟨⟨hd, disjoint⟩, desc⟩ := ok
    let a := (ends r).1
    let b := (ends r).2
    have distinct : p (small a) ≠ p (small b) := fun eq =>
      hd (Fin.ext (congrArg (fun u : Col => u.val) (pinj _ _ eq)))
    obtain ⟨l, ha, hb⟩ := join _ _ distinct
    have light : ∀ i, l ≠ h i := by
      intro i eq
      subst l
      have u := ht i (small a)
      have v := ht i (small b)
      rw [ha] at u
      rw [hb] at v
      have bad := disjoint i
      simp_all [a, b]
    refine ⟨l, ?_⟩
    intro c bit hh
    rw [desc c] at hh
    split at hh
    next hc =>
      let j : Fin 16 := ⟨c.val, hc⟩
      have eqc : small j = c := rfl
      have iff' : inc l (p c) = true ↔ c.val = a.val ∨ c.val = b.val := by
        constructor
        · intro hj
          rcases thin l light a b hd ha hb j hj with e | e
          · exact Or.inl (congrArg Fin.val e)
          · exact Or.inr (congrArg Fin.val e)
        · rintro (e | e)
          · have : c = small a := Fin.ext e
            simpa [this] using ha
          · have : c = small b := Fin.ext e
            simpa [this] using hb
      have e := Option.some.inj hh
      rw [← e]
      apply Bool.eq_iff_iff.mpr
      simpa [a, b] using iff'
    next => contradiction
  let line := fun r => Classical.choose (pick r)
  have fixed := fun r => Classical.choose_spec (pick r)
  refine ⟨⟨line, p, ?_, pinj, fixed⟩⟩
  intro i j eq
  apply different i j
  apply List.map_congr_left
  intro c _
  have present (r : Row) : known r (small c) = some (inc (line r) (p (small c))) := by
    have hn : (known r (small c)).isSome := by simp [known, small, c.isLt]; split <;> simp
    cases e : known r (small c) with
    | none => simp [e] at hn
    | some b => rw [fixed _ _ _ e]
  rw [present i, present j, eq]

theorem build_frame {L P} (inc : L → P → Bool) (h : Fin 8 → L) (p : Col → P)
    (pinj : ∀ i j, p i = p j → i = j)
    (ht : ∀ i j, known (heavy i) j = some (inc (h i) (p j)))
    (join : ∀ x y : P, x ≠ y → ∃ l, inc l x = true ∧ inc l y = true)
    (thin : Thin inc h (fun c => p (small c))) : Nonempty (Frame inc) :=
  build_frame_on_support inc h p pinj ht (fun a b => join (p (small a)) (p (small b))) thin

end CaseFour
