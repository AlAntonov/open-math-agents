import ScalesTupleMove
import ScalesOrbitCoordinate

/-! A particular oriented choice can be brought to its stored representative in the full tuple. -/
namespace ScalesSearch.Orbit
open Fast Move Finset

def renameTuple (T : FrameTuple) (gs : List Generator) := gs.foldl FrameTuple.move T

theorem rename_tiles (gs : List Generator) (T : FrameTuple) (v : Fin 8) :
    (renameTuple T gs).tiles (vertexImage gs v) = (T.tiles v).image (actIdx gs) := by
  induction gs generalizing T v with
  | nil =>
    change T.tiles v = (T.tiles v).image id
    simp
  | cons g gs ih =>
    change (renameTuple (T.move g) gs).tiles (vertexImage gs (nextVertex g v)) = _
    rw [ih]
    change ((T.tiles (nextVertex g (nextVertex g v))).image (index g.val)).image (actIdx gs) = _
    rw [nextVertex_inv,Finset.image_image]
    rfl

theorem orientation_source (v : Fin 8) (t : Fin 4) :
    actHeavy (wordOf (orientation v.val t.val)) (sourceOf v.val) = v.val :=
  (by decide +kernel : ∀ (u : Fin 8) (k : Fin 4),
    actHeavy (wordOf (orientation u.val k.val)) (sourceOf u.val) = u.val) v t

theorem normalized_choice (T : FrameTuple) (v : Fin 8) (t : Fin 4) (i : Nat)
    (bi : i<count (sourceOf v.val)) (represents : T.tiles v = oriented v.val t.val i) :
    ∃ T' : FrameTuple, T'.tiles (Fin.ofNat 8 (sourceOf v.val)) = (rep (sourceOf v.val) i).ids.toFinset := by
  let gs := wordOf (orientation v.val t.val)
  have br : sourceOf v.val < 2 := (by decide +kernel : ∀ u : Fin 8, sourceOf u.val < 2) v
  have b8 : sourceOf v.val < 8 := by omega
  have sourceImage : actHeavy gs (sourceOf v.val) = v.val := orientation_source v t
  have back : vertexImage gs.reverse v = Fin.ofNat 8 (sourceOf v.val) := by
    apply Fin.ext
    change actHeavy gs.reverse v.val = sourceOf v.val % 8
    exact ((congrArg (actHeavy gs.reverse) sourceImage.symm).trans (heavy_reverse gs b8)).trans (Nat.mod_eq_of_lt b8).symm
  refine ⟨renameTuple T gs.reverse,?_⟩
  rw [← back,rename_tiles,represents]
  ext k
  constructor
  · intro h
    obtain ⟨_,hm,rfl⟩ := mem_image.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have eq := index_reverse gs (rep_bounds ⟨_,br⟩ bi hp)
    change actIdx gs.reverse (actIdx gs p) ∈ _
    rw [eq]
    exact List.mem_toFinset.mpr hp
  · intro h
    have hp := List.mem_toFinset.mp h
    refine mem_image.mpr ⟨actIdx gs k,?_,index_reverse gs (rep_bounds ⟨_,br⟩ bi hp)⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨k,hp,rfl⟩)

def Denied (r i : Nat) : Prop := ∀ T : FrameTuple,
  T.tiles (Fin.ofNat 8 r) ≠ (rep r i).ids.toFinset

theorem forbidden_orientation {T : FrameTuple} {v : Fin 8} {t : Fin 4} {i : Nat}
    (denied : Denied (sourceOf v.val) i) (hi : i<count (sourceOf v.val)) :
    T.tiles v ≠ oriented v.val t.val i := by
  intro eq
  obtain ⟨T',ok⟩ := normalized_choice T v t i hi eq
  exact denied T' ok

#print axioms forbidden_orientation
end ScalesSearch.Orbit
