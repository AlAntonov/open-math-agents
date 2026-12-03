import ScalesBucketChecks
import ScalesMoveCover
import ScalesHeavyCover

/-! Necessary conditions on the selected pencil indices of an actual heavy line. -/
namespace ScalesSearch.Fast
open Finset

structure Frame (v : Fin 8) (tiles : Finset Nat) : Prop where
  cover : Exact.Covers shapeAt (rootMask v.val) tiles
  typed : ∀ i ∈ tiles, i < 2806 ∧ present v.val i = true
  budget : tiles.card ≤ 7

theorem real_frame (G : ScalesRows) (v : Fin 8) : Frame v ((active v).image (chosenIndex G)) := by
  have bound (z : Label) : chosenIndex G z < 2806 := by
    simpa [stored_table] using (List.getElem?_eq_some_iff.mp (index_read G z)).choose
  have same (z : Label) : atIndex (chosenIndex G z) = assigned G z :=
    Option.some.inj ((table_lookup (bound z)).symm.trans (index_read G z))
  have root : ∀ u : Fin 8, rootMask u.val = lineTarget u := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · have c := G.line_cover v
    have tiles : ∀ i ∈ (active v).image (chosenIndex G), ∀ k,
        (shapeAt (id i)).testBit (id k) = (lineShape i).testBit k := by
      intro i hi k
      obtain ⟨z,_,rfl⟩ := mem_image.mp hi
      simp only [id_eq,shape_spec (bound z),same,read_shape]
    have cert := c.transport id id (fun k => ⟨k,rfl⟩) tiles
      (show ∀ k, (rootMask v.val).testBit (id k) = (lineTarget v).testBit k from fun k =>
        congrArg (fun x : Nat => x.testBit k) (root v))
    simpa using cert
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    refine ⟨bound z,?_⟩
    rw [present_spec v (bound z),same]
    change through v (labelKind z) = true
    simpa only [active,mem_filter,mem_univ,true_and] using hz
  · have seven : ∀ u : Fin 8, (active u).card = 7 := by decide +kernel
    exact card_image_le.trans (seven v).le

theorem Frame.listed {v : Fin 8} {tiles : Finset Nat} (f : Frame v tiles)
    {i : Nat} (hi : i ∈ tiles) {k : Nat} (bit : (shapeAt i).testBit k = true) :
    (i,shapeAt i) ∈ numericBucket v.val k := by
  obtain ⟨b,on⟩ := f.typed i hi
  have ok := all_buckets v ⟨i,b⟩
  change bucketCheck v.val i = true at ok
  simp only [bucketCheck,on,Bool.not_true,Bool.false_or,Bool.and_eq_true] at ok
  apply List.mem_map.mpr
  exact ⟨i,List.mem_map.mpr ⟨localId v.val i,mem_setBits (Domains.allBits_sound ok.2 bit),
      Nat.eq_of_beq_eq_true ok.1⟩,rfl⟩

theorem Frame.options {v : Fin 8} {tiles : Finset Nat} (f : Frame v tiles) :
    Exact.code tiles ∈ Exact.pivotSearch (numericBucket v.val) 7 (rootMask v.val) :=
  Exact.pivot_complete _ _ _ _ _ f.cover f.budget (fun _ hi _ bit => f.listed hi bit)

#print axioms real_frame

def nextVertex (g : Move.Generator) (v : Fin 8) : Fin 8 :=
  ⟨Move.heavy g.val v.val,(by decide +kernel :
    ∀ (t : Move.Generator) (u : Fin 8), Move.heavy t.val u.val < 8) g v⟩

theorem Frame.move {v : Fin 8} {tiles : Finset Nat} (f : Frame v tiles) (g : Move.Generator) :
    Frame (nextVertex g v) (tiles.image (Move.index g.val)) := by
  refine ⟨Move.transport_line g v tiles (fun i hi => (f.typed i hi).1) f.cover,?_,
    card_image_le.trans f.budget⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨bound,on⟩ := f.typed i hi
  have info := Move.index_spec g bound
  have rows : ∀ (t : Move.Generator) (u : Fin 8) (k : Kind),
      (heavies[Move.kind t.val k.val]!).testBit (Move.heavy t.val u.val) =
      (heavies[k.val]!).testBit u.val := by decide +kernel
  let k : Kind := ⟨kindAt i,(tag_bounds ⟨i,bound⟩).1⟩
  refine ⟨info.1,?_⟩
  change (heavies[kindAt (Move.index g.val i)]!).testBit (Move.heavy g.val v.val) = true
  rw [info.2.2.1]
  exact (rows g v k).trans on

#print axioms Frame.move
end ScalesSearch.Fast
