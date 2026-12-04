import ScalesCoordinateGraph
import ScalesOrbitCoordinate
import ScalesFrameTuple

/-! Quantified choices of eight geometric frames give a clique in the numbered graph. -/
namespace ScalesSearch.Orbit
open Fast Move

structure Coordinates (T : FrameTuple) where
  label : Fin 8 → Fin 4
  rank : Fin 8 → Nat
  bound : ∀ v, rank v < domainSize v.val
  represents : ∀ v, T.tiles v = oriented v.val (label v).val (rank v)

noncomputable def coordinates (T : FrameTuple) : Coordinates T := by
  classical
  choose t i bound listed using (fun v => frame_coord (T.frames v))
  exact ⟨t,i,bound,listed⟩

def Coordinates.tuple {T} (c : Coordinates T) : Domains.Tuple := fun v => number v.val (c.label v).val (c.rank v)

theorem Coordinates.clique {T} (c : Coordinates T) {view} (good : ViewSound view) :
    Domains.Clique (coordGraph view) c.tuple := by
  intro u v _
  apply coordGraph_hit view (c.bound u)
  have br : sourceOf v.val < 2 := (by decide +kernel : ∀ w : Fin 8, sourceOf w.val < 2) v
  let r : Fin 2 := ⟨sourceOf v.val,br⟩
  apply neighbor_read view good r (wordOf (orientation v.val (c.label v).val))
    (stateList u.val (c.label u).val (c.rank u)) (c.bound v)
  · intro p hp
    apply ((T.frames u).typed p _).1
    rw [c.represents]
    exact List.mem_toFinset.mpr hp
  · exact fun _ hq => rep_bounds r (c.bound v) hq
  · intro p hp q hq
    have left : p ∈ T.tiles u := by
      rw [c.represents]
      exact List.mem_toFinset.mpr hp
    apply T.compatible u v p left
    rw [c.represents]
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨q,hq,rfl⟩

#print axioms Coordinates.clique
end ScalesSearch.Orbit
