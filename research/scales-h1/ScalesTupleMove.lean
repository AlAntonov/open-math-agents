import ScalesFrameTuple
import ScalesRowMove

/-! Simultaneous relabeling of the eight heavy lines preserves pencil compatibility. -/
namespace ScalesSearch.Fast
open Finset

theorem nextVertex_inv (g : Move.Generator) (v : Fin 8) : nextVertex g (nextVertex g v) = v :=
  (by decide +kernel : ∀ (t : Move.Generator) (w : Fin 8), nextVertex t (nextVertex t w) = w) g v

def FrameTuple.move (T : FrameTuple) (g : Move.Generator) : FrameTuple where
  tiles v := (T.tiles (nextVertex g v)).image (Move.index g.val)
  frames v := by
    have h := (T.frames (nextVertex g v)).move g
    rw [nextVertex_inv] at h
    exact h
  compatible u v i hi j hj := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    exact Move.rows_compatible g ((T.frames _).typed a ha).1 ((T.frames _).typed b hb).1
      (T.compatible _ _ a ha b hb)

theorem FrameTuple.move_twice (T : FrameTuple) (g : Move.Generator) (v : Fin 8) :
    ((T.move g).move g).tiles v = T.tiles v := by
  change (((T.tiles (nextVertex g (nextVertex g v))).image _).image _) = _
  rw [nextVertex_inv]
  ext k
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    obtain ⟨j,hj,e⟩ := mem_image.mp ha
    have same := ((Move.index_spec g ((T.frames v).typed j hj).1).2.1).symm.trans
      ((congrArg (Move.index g.val) e).trans eq)
    exact same ▸ hj
  · intro h
    have eq := (Move.index_spec g ((T.frames v).typed k h).1).2.1
    exact mem_image.mpr ⟨_,mem_image_of_mem _ h,eq⟩

#print axioms FrameTuple.move
end ScalesSearch.Fast
