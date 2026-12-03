import Std

namespace ProfileTransport

/-- One eight-bit mask per column. Columns 0 through 15 form the support. -/
abbrev Profile := List Nat

def entry (m : Profile) (r : Fin 8) (p : Fin 111) : Bool := m[p.val]!.testBit r.val

def renumber {n : Nat} (xs : List Nat) (i : Fin n) : Fin n :=
  ⟨xs[i.val]! % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def Fits {L P : Type} (incident : L → P → Prop) (support : P → Prop) (m : Profile) : Prop :=
  ∃ (row : Fin 8 → L) (col : Fin 111 → P),
    (∀ i j, row i = row j → i = j) ∧ (∀ i j, col i = col j → i = j) ∧
    (∀ j, support (col j) ↔ j.val < 16) ∧
    ∀ i j, incident (row i) (col j) ↔ entry m i j = true

structure Match where
  survivor : Profile
  published : Profile
  rows : List Nat
  cols : List Nat

/-- Maps from the published labeling back into the survivor labeling. -/
def Match.Valid (m : Match) : Prop :=
  (∀ i : Fin 8, m.rows.idxOf (renumber m.rows i).val = i.val) ∧
  (∀ j : Fin 111, m.cols.idxOf (renumber m.cols j).val = j.val) ∧
  (∀ j : Fin 111, (renumber m.cols j).val < 16 ↔ j.val < 16) ∧
  ∀ i j, entry m.survivor (renumber m.rows i) (renumber m.cols j) = entry m.published i j

instance (m : Match) : Decidable m.Valid := by unfold Match.Valid; infer_instance

def Match.check (m : Match) : Bool :=
  ((List.finRange 8).all fun i => m.rows.idxOf (renumber m.rows i).val == i.val) &&
  ((List.finRange 111).all fun j => m.cols.idxOf (renumber m.cols j).val == j.val) &&
  ((List.finRange 111).all fun j => decide ((renumber m.cols j).val < 16 ↔ j.val < 16)) &&
  ((List.finRange 8).all fun i => (List.finRange 111).all fun j =>
    entry m.survivor (renumber m.rows i) (renumber m.cols j) == entry m.published i j)

theorem Match.valid_of_check (m : Match) (h : m.check = true) : m.Valid := by
  simpa [Match.check, Match.Valid, List.all_eq_true, and_assoc] using h

theorem Match.transport (m : Match) (h : m.Valid) {L P : Type}
    (incident : L → P → Prop) (support : P → Prop) :
    Fits incident support m.survivor → Fits incident support m.published := by
  rintro ⟨row, col, hr, hc, hs, hi⟩
  obtain ⟨ri, ci, sp, eq⟩ := h
  refine ⟨fun i => row (renumber m.rows i), fun j => col (renumber m.cols j), ?_, ?_, ?_, ?_⟩
  · intro i j same
    apply Fin.ext
    rw [← ri i, ← ri j, hr _ _ same]
  · intro i j same
    apply Fin.ext
    rw [← ci i, ← ci j, hc _ _ same]
  · intro j
    exact (hs _).trans (sp j)
  · intro i j
    simpa only [eq i j] using hi (renumber m.rows i) (renumber m.cols j)

end ProfileTransport
