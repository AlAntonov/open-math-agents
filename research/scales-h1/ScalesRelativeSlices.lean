import ScalesCoordinateGraph

namespace ScalesSearch.Orbit
open Move Fast

theorem relative_index (s t : Sym) {p : Nat} (bound : p<2806) :
    actIdx (wordOf (relativeSym s t)) p = actIdx (wordOf t).reverse (actIdx (wordOf s) p) := by
  have check : ∀ (u v : Sym) (k : Fin 80), actRow (wordOf (relativeSym u v)) k.val =
      actRow (wordOf u ++ (wordOf v).reverse) k.val := by
    set_option maxRecDepth 150000 in decide +kernel
  exact (index_eq_of_rows (check s t) bound).trans (by simp only [actIdx,List.foldl_append])

def canonicalSlice (view : Nat → Nat → Nat) (r i d : Nat) (rel : Sym) : Nat :=
  (rep r i).ids.foldr (fun p a => Nat.land (view d (actIdx (wordOf rel) p)) a)
    (Nat.sub (Nat.shiftLeft 1 (count d)) 1)

theorem relative_fold (view : Nat → Nat → Nat) (d : Nat) (s t : Sym) (xs : List Nat)
    (bound : ∀ p ∈ xs, p<2806) :
    neighbors view d (wordOf t) (xs.map (actIdx (wordOf s))) =
    xs.foldr (fun p a => Nat.land (view d (actIdx (wordOf (relativeSym s t)) p)) a)
      (Nat.sub (Nat.shiftLeft 1 (count d)) 1) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change Nat.land (view d (actIdx (wordOf t).reverse (actIdx (wordOf s) p)))
       (neighbors view d (wordOf t) (ps.map (actIdx (wordOf s)))) = Nat.land _ _
    rw [← relative_index s t (bound p List.mem_cons_self),ih (fun q h => bound q (List.mem_cons_of_mem _ h))]

theorem edge_relative (view : Nat → Nat → Nat) (u tu i v tv : Nat)
    (bound : ∀ p ∈ (rep (sourceOf u) i).ids, p<2806) :
    edgeSlice view u tu i v tv =
      canonicalSlice view (sourceOf u) i (sourceOf v) (relativeSym (orientation u tu) (orientation v tv)) :=
  relative_fold view _ _ _ _ bound

#print axioms edge_relative
end ScalesSearch.Orbit
