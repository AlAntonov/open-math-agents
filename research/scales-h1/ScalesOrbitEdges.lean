import ScalesGroupAction
import ScalesRowMove

/-! Seven pencil views intersect to give the neighbors of a heavy-line choice. -/
namespace ScalesSearch.Orbit
open Fast Move

def ViewSound (view : Nat → Nat → Nat) := ∀ (r : Fin 2) (p i : Nat), p<2806 → i<count r.val →
  (∀ q ∈ (rep r.val i).ids, MayShare (rowsOf p) (rowsOf q)) → (view r.val p).testBit i = true

theorem mayShare_word (gs : List Generator) {p q : Nat} (bp : p<2806) (bq : q<2806)
    (h : MayShare (rowsOf p) (rowsOf q)) :
    MayShare (rowsOf (actIdx gs p)) (rowsOf (actIdx gs q)) := by
  induction gs generalizing p q with
  | nil => exact h
  | cons g gs ih => exact ih (index_spec g bp).1 (index_spec g bq).1 (rows_compatible g bp bq h)

def neighbors (view : Nat → Nat → Nat) (r : Nat) (gs : List Generator) (ps : List Nat) : Nat :=
  ps.foldr (fun p d => Nat.land (view r (actIdx gs.reverse p)) d) (Nat.sub (Nat.shiftLeft 1 (count r)) 1)

theorem neighbor_read (view : Nat → Nat → Nat) (valid : ViewSound view)
    (r : Fin 2) (gs : List Generator) (ps : List Nat) {i : Nat} (bi : i<count r.val)
    (source : ∀ p ∈ ps, p<2806) (target : ∀ q ∈ (rep r.val i).ids, q<2806)
    (compatible : ∀ p ∈ ps, ∀ q ∈ (rep r.val i).ids, MayShare (rowsOf p) (rowsOf (actIdx gs q))) :
    (neighbors view r.val gs ps).testBit i = true := by
  induction ps with
  | nil => simp [neighbors,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,bi]
  | cons p ps ih =>
    have bp := source p List.mem_cons_self
    have live := valid r (actIdx gs.reverse p) i (index_bounded gs.reverse bp) bi (by
      intro q hq
      have h := mayShare_word gs.reverse bp (index_bounded gs (target q hq)) (compatible p List.mem_cons_self q hq)
      rwa [index_reverse gs (target q hq)] at h)
    have tail := ih (fun j hj => source j (List.mem_cons_of_mem _ hj))
      (fun j hj => compatible j (List.mem_cons_of_mem _ hj))
    change ((view r.val (actIdx gs.reverse p)) &&& neighbors view r.val gs ps).testBit i = true
    simp [Nat.testBit_and,live,tail]

def stateList (v t i : Nat) := (rep (sourceOf v) i).ids.map (actIdx (wordOf (orientation v t)))

def edgeSlice (view : Nat → Nat → Nat) (u tu i v tv : Nat) :=
  neighbors view (sourceOf v) (wordOf (orientation v tv)) (stateList u tu i)

#print axioms neighbor_read
end ScalesSearch.Orbit
