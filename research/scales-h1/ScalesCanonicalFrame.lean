import ScalesNumericFrame
import ScalesOrbitWords
import ScalesSubcover
import ScalesCoverRemoval
import ScalesReverseBuckets

/-! Every geometric frame can be transported to a frame containing one of the canonical triples. -/
namespace ScalesSearch.Orbit
open Fast Move Finset

def vertexImage (gs : List Generator) (v : Fin 8) : Fin 8 := ⟨actHeavy gs v.val,heavy_bounded gs v.isLt⟩

theorem move_along {v : Fin 8} {tiles : Finset Nat} (f : Frame v tiles) (gs : List Generator) :
    Frame (vertexImage gs v) (tiles.image (actIdx gs)) := by
  induction gs generalizing v tiles with
  | nil =>
    change Frame v (tiles.image id)
    simpa using f
  | cons g gs ih =>
    have moved := ih (f.move g)
    have eq : (tiles.image (index g.val)).image (actIdx gs) = tiles.image (actIdx (g::gs)) := by
      rw [Finset.image_image]
      rfl
    rw [eq] at moved
    exact moved

theorem canonical_prefix {v : Fin 8} {tiles : Finset Nat} (f : Frame v tiles) :
    ∃ (c : Fin 63) (gs : List Generator),
      (vertexImage gs v).val = owner c.val ∧
      (∀ i ∈ triple c.val, i ∈ tiles.image (actIdx gs)) := by
  obtain ⟨picks,sub,rem,mem,_⟩ := f.cover.front_subcover (numericBucket v.val) 3
    (fun _ hi _ bit => f.listed hi bit)
  obtain ⟨c,hc,gs,line,prefixEq⟩ := front_rep v mem
  let t : Fin 63 := ⟨c,hc⟩
  have small := (by decide +kernel : ∀ j : Fin 63, owner j.val < 8) t
  have bs := (by decide +kernel : ∀ j : Fin 63, (triple j.val).all (fun i => Nat.blt i 70) = true) t
  refine ⟨t,gs.reverse,?_,?_⟩
  · change actHeavy gs.reverse v.val = owner c
    rw [line,heavy_reverse gs small]
  · intro i hi
    have b : i < 2806 := by
      have a := Nat.blt_eq.mp (List.all_eq_true.mp bs i hi)
      omega
    have hit := (pushed_read gs (triple c) (actIdx gs i)).mpr ⟨i,hi,rfl⟩
    rw [← prefixEq] at hit
    exact mem_image.mpr ⟨_,sub ((code_read _ _).mp hit),index_reverse gs b⟩

theorem canonical_completion {v : Fin 8} {tiles : Finset Nat} (f : Frame v tiles)
    (c : Fin 63) (same : v.val = owner c.val) (chosen : ∀ i ∈ triple c.val, i ∈ tiles) :
    (v.val,Exact.code tiles) ∈ canonSearch c.val := by
  have facts := (by decide +kernel : ∀ j : Fin 63,
      (triple j.val).Nodup ∧ (triple j.val).length = 3 ∧
      (triple j.val).foldr (fun i n => 2^i+n) 0 = pushedBits [] (triple j.val) ∧
      residual j.val &&& rootMask (owner j.val) = residual j.val) c
  obtain ⟨rest,sub,cover,card,total⟩ := f.cover.removeList (triple c.val) facts.1 chosen
  have fuel : rest.card ≤ 4 := by
    have lim := f.budget
    rw [facts.2.1] at card
    omega
  have target : Exact.afterTiles shapeAt (rootMask v.val) (triple c.val) = residual c.val := by
    rw [same]
    rfl
  rw [target] at cover
  have piv := Exact.pivot_complete (numericBucket v.val) _ 4 _ _ cover fuel
    (fun _ hj _ on => f.listed (sub hj) on)
  have within : residual c.val &&& rootMask v.val = residual c.val := same ▸ facts.2.2.2
  have searched := disjoint_covers v.val (bucket_sound v) 4 _ _ (residual_admits v _ within) piv
  rw [facts.2.2.1] at total
  rw [same] at searched ⊢
  exact List.mem_map.mpr ⟨_,searched,Prod.ext rfl total.symm⟩

#print axioms canonical_completion
end ScalesSearch.Orbit
