import ScalesCanonicalFrame
import ScalesCanonVerified
import ScalesGroupAction

/-! Every actual heavy-line frame has coordinates in the two stored representative domains. -/
namespace ScalesSearch.Orbit
open Fast Move Finset

theorem rep_bounds (r : Fin 2) {i p : Nat} (hi : i<count r.val) (hp : p ∈ (rep r.val i).ids) :
    p < 2806 := by
  have checked : ∀ s : Fin 2, allNat (count s.val) (fun t => (rep s.val t).ids.all
      (fun j => Nat.blt j 2806)) = true := by
    set_option maxRecDepth 150000 in decide +kernel
  exact Nat.blt_eq.mp (List.all_eq_true.mp (allNat_read (checked r) hi) p hp)

def oriented (v t i : Nat) := ((rep (sourceOf v) i).ids.map (actIdx (wordOf (orientation v t)))).toFinset

theorem frame_coord {v : Fin 8} {tiles : Finset Nat} (f : Frame v tiles) :
    ∃ (t : Fin 4) (i : Nat), i < count (sourceOf v.val) ∧ tiles = oriented v.val t.val i := by
  obtain ⟨c,gs,line,sub⟩ := canonical_prefix f
  have lifted := move_along f gs
  have done := canonical_completion lifted c line sub
  rw [line] at done
  obtain ⟨i,bi,hs,stable,e⟩ := state_rep c done
  let r := owner c.val
  have br : r < 2 := (by decide +kernel : ∀ t : Fin 63, owner t.val < 2) c
  let back := hs ++ gs.reverse
  have compose : actHeavy back r = actHeavy gs.reverse (actHeavy hs r) := by
    simp only [back,actHeavy,List.foldl_append]
  have vertex : actHeavy back r = v.val := by
    rw [compose]
    have stable' : actHeavy hs r = r := stable
    have line' : actHeavy gs v.val = r := line
    rw [stable',← line']
    exact heavy_reverse gs v.isLt
  have normalized (k) : k ∈ tiles.image (actIdx gs) ↔ ∃ p ∈ (rep r i).ids, actIdx hs p=k := by
    rw [← code_read,← e]
    exact pushed_read _ _ _
  have tileBack (k) : k ∈ tiles ↔ ∃ p ∈ (rep r i).ids, actIdx back p=k := by
    constructor
    · intro hk
      obtain ⟨p,hp,same⟩ := (normalized _).mp (mem_image_of_mem (actIdx gs) hk)
      refine ⟨p,hp,?_⟩
      simpa only [back,actIdx,List.foldl_append] using
        (congrArg (actIdx gs.reverse) same).trans (index_reverse gs ((f.typed k hk).1))
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨a,ha,same⟩ := mem_image.mp ((normalized _).mpr ⟨p,hp,rfl⟩)
      have eq := (index_reverse gs ((f.typed a ha).1)).symm.trans (congrArg (actIdx gs.reverse) same)
      have ag : a = actIdx back p := by simpa only [back,actIdx,List.foldl_append] using eq
      exact ag ▸ ha
  obtain ⟨s,indices,verts⟩ := compress_word back
  have place := (by decide +kernel : ∀ (u : Fin 8) (r : Fin 2) (s : Sym),
      actHeavy (wordOf s) r.val = u.val → r.val = sourceOf u.val ∧
      ∃ t : Fin 4, orientation u.val t.val = s) v ⟨r,br⟩ s
      ((verts r (by omega)).trans vertex)
  obtain ⟨ownerEq,t,ot⟩ := place
  refine ⟨t,i,ownerEq ▸ bi,?_⟩
  ext k
  rw [tileBack]
  simp only [oriented,List.mem_toFinset,List.mem_map,← ownerEq,ot]
  constructor <;> rintro ⟨p,hp,hk⟩ <;> refine ⟨p,hp,?_⟩
  · exact (indices p (rep_bounds ⟨_,br⟩ bi hp)).trans hk
  · exact (indices p (rep_bounds ⟨_,br⟩ bi hp)).symm.trans hk

#print axioms frame_coord
end ScalesSearch.Orbit
