import CaseFourNormalForm
import CaseFourFixedData

namespace CaseFour

abbrev Cell := Row × FullCol
def table (zero : Array Nat) (r : Row) (c : FullCol) : Option Bool :=
  if positiveMask[r.val]!.testBit c.val then some true
  else if zero[r.val]!.testBit c.val then some false else none

def witness (r : Row) (c : FullCol) : Cell :=
  let z := rectangleWitness[r.val]![c.val]!
  (Fin.ofNat 80 (z / 65), Fin.ofNat 65 (z % 65))

def supported (r : Row) (c : FullCol) (b : Bool) : Bool :=
  (base r c == some b) || (!b &&
    let (s,d) := witness r c
    (r != s && c != d && base r d == some true &&
      base s d == some true && base s c == some true))

private def validCell (r : Row) (c : FullCol) : Bool :=
  [inputNegative,closedNegative].all fun t =>
    match table t r c with
    | none => true
    | some b => supported r c b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private theorem all_valid : (List.finRange 80).all
    (fun r => (List.finRange 65).all (validCell r)) = true := by decide

theorem NormalForm.rectangle_frame {A} (N : NormalForm A) (H : FrameGeometry A)
    {r s : Row} (rs : r ≠ s) {i j : FullCol} (ij : i ≠ j)
    (ri : N.bit r i = true) (si : N.bit s i = true) (rj : N.bit r j = true) :
    N.bit s j = false := rectangles_frame H N.labels rs ((shuffle N.perm).injective.ne ij) ri si rj

theorem NormalForm.rectangle {A} (N : NormalForm A) (H : Plane A)
    {r s : Row} (rs : r ≠ s) {i j : FullCol} (ij : i ≠ j)
    (ri : N.bit r i = true) (si : N.bit s i = true) (rj : N.bit r j = true) :
    N.bit s j = false :=
  NormalForm.rectangle_frame N H.frameGeometry rs ij ri si rj

theorem NormalForm.table_sound_frame {A} (N : NormalForm A) (H : FrameGeometry A)
    (t) (ht : t ∈ [inputNegative,closedNegative]) (r c b) (h : table t r c = some b) :
    N.bit r c = b := by
  have cell := List.all_eq_true.mp (List.all_eq_true.mp all_valid r (List.mem_finRange _))
    c (List.mem_finRange _)
  have good := List.all_eq_true.mp (show [inputNegative,closedNegative].all _ = true from cell) t ht
  simp only [h] at good
  simp only [supported,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,
    beq_iff_eq] at good
  rcases good with yes | ⟨rfl, ⟨⟨⟨⟨rs,cd⟩,rd⟩,sd⟩,sc⟩⟩
  · exact N.fixed _ _ _ yes
  · exact N.rectangle_frame H rs.symm cd.symm (N.fixed _ _ _ sd) (N.fixed _ _ _ rd) (N.fixed _ _ _ sc)

theorem NormalForm.table_sound {A} (N : NormalForm A) (H : Plane A)
    (t) (ht : t ∈ [inputNegative,closedNegative]) (r c b) (h : table t r c = some b) :
    N.bit r c = b :=
  NormalForm.table_sound_frame N H.frameGeometry t ht r c b h

theorem NormalForm.pointJoin_frame {A} (N : NormalForm A) (H : FrameGeometry A) (a : Fin 16)
    (c : FullCol) (ne : old (small a) ≠ c) :
    ∃ r, known r (small a) = some true ∧ N.bit r c = true := by
  have low := shuffle_low N.perm (old (small a)) (by change a.val < 28; omega)
  apply point_join_frame H N.labels _ _
  intro eq
  exact ne ((shuffle N.perm).injective (low.trans eq))

theorem NormalForm.pointJoin {A} (N : NormalForm A) (H : Plane A) (a : Fin 16)
    (c : FullCol) (ne : old (small a) ≠ c) :
    ∃ r, known r (small a) = some true ∧ N.bit r c = true :=
  NormalForm.pointJoin_frame N H.frameGeometry a c ne

theorem NormalForm.lineMeet_frame {A} (N : NormalForm A) (H : FrameGeometry A) (i : Fin 8)
    (r : Row) (ne : heavy i ≠ r) :
    ∃ c : FullCol, base (heavy i) c = some true ∧ N.bit r c = true := by
  obtain ⟨c,hc,hit⟩ := line_meet_frame H N.labels i r ne
  let j := (shuffle N.perm).symm (old c)
  have ej : shuffle N.perm j = old c := (shuffle N.perm).apply_symm_apply _
  refine ⟨j,?_,by simpa [NormalForm.bit,ej] using hit⟩
  rw [← base_invariant N.perm _ j,ej]
  simpa [base,old,c.isLt] using hc

theorem NormalForm.lineMeet {A} (N : NormalForm A) (H : Plane A) (i : Fin 8)
    (r : Row) (ne : heavy i ≠ r) :
    ∃ c : FullCol, base (heavy i) c = some true ∧ N.bit r c = true :=
  NormalForm.lineMeet_frame N H.frameGeometry i r ne

end CaseFour
