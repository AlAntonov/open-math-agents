import CaseFourData
import CaseFourLex

namespace CaseFour
open ProfileTransport ProfileTransport.Carter

abbrev Row := Fin 80
abbrev Col := Fin 60
abbrev Sym := Fin 16
def rowMap (g : Sym) (r : Row) : Row := Fin.ofNat 80 rowMaps[g.val]![r.val]!
def colMap (g : Sym) (c : Col) : Col := Fin.ofNat 60 colMaps[g.val]![c.val]!
def supportPair (r : Row) := joinTable[r.val - 8]!

/-- Entries determined by the heavy lines and by the two support points
of each remaining row. Other entries will be filled by the geometric model. -/
def known (r : Row) (c : Col) : Option Bool :=
  if r.val < 8 then some (pattern2_1.published[c.val]!.testBit r.val)
  else if c.val < 16 then some (c.val == (supportPair r).1 || c.val == (supportPair r).2)
  else none

structure Frame {L P : Type} (inc : L → P → Bool) where
  row : Row → L
  col : Col → P
  rowInj : ∀ i j, row i = row j → i = j
  colInj : ∀ i j, col i = col j → i = j
  fixed : ∀ i j b, known i j = some b → inc (row i) (col j) = b

def mapOK (g : Sym) : Bool :=
  ((List.finRange 80).all fun r => rowMaps[g.val]!.toList.idxOf (rowMap g r).val == r.val) &&
  ((List.finRange 60).all fun c => colMaps[g.val]!.toList.idxOf (colMap g c).val == c.val) &&
  ((List.finRange 80).all fun r => (List.finRange 60).all fun c =>
    known (rowMap g r) (colMap g c) == known r c)

structure Preserves (g : Sym) : Prop where
  rowInj : ∀ i j, rowMap g i = rowMap g j → i = j
  colInj : ∀ i j, colMap g i = colMap g j → i = j
  same : ∀ i j, known (rowMap g i) (colMap g j) = known i j

theorem preserves_of_ok {g : Sym} (h : mapOK g = true) : Preserves g := by
  simp only [mapOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  obtain ⟨⟨hr, hc⟩, he⟩ := h
  exact ⟨fun i j hij => Fin.ext ((hr i).symm.trans (hij ▸ hr j)),
    fun i j hij => Fin.ext ((hc i).symm.trans (hij ▸ hc j)), he⟩

def Frame.renamed {L P} {inc : L → P → Bool} (F : Frame inc) (g : Sym)
    (h : Preserves g) : Frame inc where
  row i := F.row (rowMap g i)
  col j := F.col (colMap g j)
  rowInj i j hh := h.rowInj i j (F.rowInj _ _ hh)
  colInj i j hh := h.colInj i j (F.colInj _ _ hh)
  fixed i j b hh := F.fixed _ _ b ((h.same i j).trans hh)

def Frame.word {L P} {inc : L → P → Bool} (F : Frame inc) : List Bool :=
  lexCells.toList.map fun (i,j) => inc (F.row (Fin.ofNat 80 i)) (F.col (Fin.ofNat 60 j))

theorem canonical {L P} {inc : L → P → Bool} (F : Frame inc)
    (h : ∀ g, Preserves g) : ∃ G : Frame inc, ∀ g,
    (Lex.clauses true G.word (G.renamed g (h g)).word).all id = true := by
  obtain ⟨G, hG⟩ := Lex.least (fun (G : Frame inc) => Lex.score G.word) F
  exact ⟨G, fun g => Lex.satisfies _ _ (by simp [Frame.word]) true
    (fun _ => hG (G.renamed g (h g)))⟩

end CaseFour
