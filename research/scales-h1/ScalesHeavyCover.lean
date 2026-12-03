import ScalesHeavyPoints
import ScalesImageCover

namespace ScalesSearch
open Finset CaseFour.Scales

def active (v : Fin 8) : Finset Label := univ.filter (fun z => through v (labelKind z) = true)

noncomputable def chosenIndex (G : ScalesRows) (z : Label) : Nat :=
  Classical.choose (List.mem_iff_getElem?.mp (G.mem_pencilTable (labelKind z) (copyNumber z)))

theorem index_read (G : ScalesRows) (z : Label) :
    pencilTable[chosenIndex G z]? = some (assigned G z) :=
  Classical.choose_spec (List.mem_iff_getElem?.mp (G.mem_pencilTable (labelKind z) (copyNumber z)))

def lineShape (j : Nat) := marked (pencilTable[j]?.getD default)

theorem read_shape (G : ScalesRows) (z : Label) : lineShape (chosenIndex G z) = marked (assigned G z) := by
  simp [lineShape,index_read]

theorem mark_low (G : ScalesRows) (z : Label) (t : Sec) :
    (marked (assigned G z)).testBit t.val = true ↔ G.B (light t) (extPt z) = true := by
  have off : 72+(labelKind z).val ≠ t.val := by omega
  unfold marked
  rw [Nat.testBit_or]
  change ((_ || (if (labelKind z).val < 12 then 2^(72+(labelKind z).val) else 0).testBit t.val) = true) ↔ _
  split <;> simp [Nat.testBit_two_pow,off,assigned,ScalesRows.pencil,extPt,selected_read]

theorem mark_high (G : ScalesRows) (z : Label) (k : Nat) (hk : 72 ≤ k) :
    (marked (assigned G z)).testBit k = true ↔ (labelKind z).val < 12 ∧ 72+(labelKind z).val = k := by
  have off : (assigned G z).mask.testBit k = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨t,eq,_⟩ := mem_selected.mp ((code_read _ _).mp yes)
    omega
  unfold marked
  rw [Nat.testBit_or,off]
  change ((_ || (if (labelKind z).val < 12 then 2^(72+(labelKind z).val) else 0).testBit k) = true) ↔ _
  split <;> simp_all [Nat.testBit_two_pow]

theorem assigned_nonzero (G : ScalesRows) (z : Label) : marked (assigned G z) ≠ 0 := by
  obtain ⟨outside,same,_⟩ := point_type (labelKind z) (copyNumber z)
  have anySite : ∀ k : Kind, ∃ i : Site, (uncovered (exteriorPoint k 0)).testBit i.val = true := by decide +kernel
  obtain ⟨i,yes⟩ := anySite (labelKind z)
  rw [← same] at yes
  obtain ⟨j,⟨hj,_⟩,_⟩ := (G.pencil_cover _ outside).position i.val yes
  obtain ⟨t,_,ht⟩ := mem_selected.mp hj
  have h := (mark_low G z t).mpr ht
  intro zero
  simp [zero] at h

theorem target_low (v : Fin 8) (t : Sec) : (lineTarget v).testBit t.val = needs v t := by
  have h := t.isLt
  simp [lineTarget,encodeBits_read,needs,h,show t.val < 84 by omega]

theorem target_high (v : Fin 8) (k : Nat) (hk : 72 ≤ k) :
    (lineTarget v).testBit k = true ↔
      ∃ d : Fin 12, k = 72+d.val ∧ through v (labelKind (.inl d)) = true := by
  by_cases h : k < 84
  · have small : k-72 < 20 := by omega
    simp [lineTarget,encodeBits_read,h,Nat.not_lt.mpr hk]
    constructor
    · intro yes
      let d : Fin 12 := ⟨k-72,by omega⟩
      have eq : Fin.ofNat 20 (k-72) = labelKind (.inl d) := Fin.ext (Nat.mod_eq_of_lt small)
      exact ⟨d,by change k = 72 + (k-72); omega,eq ▸ yes⟩
    · rintro ⟨d,rfl,yes⟩
      refine Eq.trans (congrArg (through v) (Fin.ext ?_)) yes
      change (72 + d.val - 72) % 20 = d.val
      omega
  · simp [lineTarget,encodeBits_read,h]
    omega

theorem slot_unique {z : Label} {d : Fin 12} (h : (labelKind z).val = d.val) : z = .inl d := by
  rcases z with b|⟨v,j⟩
  · exact congrArg Sum.inl (Fin.ext h)
  · simp [labelKind] at h
    omega

theorem ScalesRows.line_cover (G : ScalesRows) (v : Fin 8) :
    Exact.Covers lineShape (lineTarget v) ((active v).image (chosenIndex G)) := by
  have live (z : Label) : z ∈ active v ↔ through v (labelKind z) = true := by simp [active]
  apply Exact.image_cover
  · intro z _
    rw [read_shape]
    exact assigned_nonzero G z
  · intro k
    simp only [read_shape,live]
    by_cases h : k < 72
    · let t : Sec := ⟨k,h⟩
      change (∃ z, through v (labelKind z) = true ∧ (marked (assigned G z)).testBit t.val = true) ↔
        (lineTarget v).testBit t.val = true
      simp only [mark_low,target_low]
      exact G.meets_at_exterior v t
    · simp only [mark_high G _ k (by omega),target_high v k (by omega)]
      constructor
      · rintro ⟨z,vz,small,eq⟩
        let d : Fin 12 := ⟨(labelKind z).val,small⟩
        have same := slot_unique (z:=z) (d:=d) rfl
        exact ⟨d,eq.symm,by rwa [← same]⟩
      · rintro ⟨d,rfl,yes⟩
        exact ⟨.inl d,yes,d.isLt,rfl⟩
  · intro k z hz w hw
    rw [read_shape,read_shape]
    by_cases h : k < 72
    · exact fun a b => G.one_exterior v ⟨k,h⟩ z w ((live _).mp hz) ((live _).mp hw)
        ((mark_low G z ⟨k,h⟩).mp a) ((mark_low G w ⟨k,h⟩).mp b)
    · rw [mark_high G z k (by omega),mark_high G w k (by omega)]
      rintro ⟨sz,eq⟩ ⟨_,eq'⟩
      let d : Fin 12 := ⟨(labelKind z).val,sz⟩
      exact (slot_unique (z:=z) (d:=d) rfl).trans ((slot_unique (z:=w) (d:=d) (by dsimp [d]; omega)).symm)

theorem ScalesRows.line_option (G : ScalesRows) (v : Fin 8) :
    Exact.code ((active v).image (chosenIndex G)) ∈ lineOptions v := by
  have live (z : Label) : z ∈ active v ↔ through v (labelKind z) = true := by simp [active]
  apply Exact.complete (lineTable v) lineShape 84 (lineTarget v)
  · exact G.line_cover v
  · intro k high
    simp [lineTarget,encodeBits_read,Nat.not_lt.mpr high]
  · intro j hj k yes
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    rw [read_shape] at yes ⊢
    apply List.mem_filter.mpr
    refine ⟨List.mem_filterMap.mpr ⟨(assigned G z,chosenIndex G z),
      List.mk_mem_zipIdx_iff_getElem?.mpr (index_read G z),?_⟩,yes⟩
    simp [assigned,ScalesRows.pencil,(live z).mp hz]

#print axioms ScalesRows.line_option
end ScalesSearch
