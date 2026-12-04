import CaseFourNormalForm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CaseFour
open Finset

def LiveRow (A : Matrix) (l : PlaneIndex) := ∃ p, A l p = true

structure PartialRows (A : Matrix) : Prop where
  size : ∀ l, LiveRow A l → (onLine A l).card = 11
  intersection : ∀ l m, LiveRow A l → LiveRow A m → l ≠ m →
    ∃! p, A l p = true ∧ A m p = true

set_option maxRecDepth 10000 in
theorem Frame.live {A : Matrix} (F : Frame A) (r : Row) : LiveRow A (F.row r) := by
  have check : ∀ i : Row, ∃ j : Fin 16, known i (small j) = some true := by decide
  obtain ⟨j,h⟩ := check r
  exact ⟨_,F.fixed _ _ _ h⟩

private theorem fullPencil {A : Matrix} (H : PartialRows A) (F : Frame A) (a : Fin 16) :
    let p := F.col (small a)
    let D := univ.filter fun l => A l p = true
    D.card = 11 ∧ ∀ q, p ≠ q → ∃ l, A l p = true ∧ A l q = true := by
  classical
  let p := F.col (small a)
  let D := univ.filter fun l => A l p = true
  let rest := fun l => (onLine A l).erase p
  change D.card = 11 ∧ _
  have hit (l) (hl : l ∈ D) : A l p = true := (mem_filter.mp hl).2
  have ten (l) (hl : l ∈ D) : (rest l).card = 10 := by
    have mem : p ∈ onLine A l := mem_filter.mpr ⟨mem_univ _,hit l hl⟩
    have count := card_erase_add_one mem
    rw [H.size l ⟨p,hit l hl⟩] at count
    dsimp [rest]; omega
  have separate : (D : Set PlaneIndex).PairwiseDisjoint rest := by
    intro l hl m hm ne
    apply disjoint_left.mpr
    intro q h₁ h₂
    obtain ⟨_,_,uniq⟩ := H.intersection l m ⟨p,hit l hl⟩ ⟨p,hit m hm⟩ ne
    have eq := (uniq q ⟨(mem_filter.mp (mem_erase.mp h₁).2).2,
      (mem_filter.mp (mem_erase.mp h₂).2).2⟩).trans (uniq p ⟨hit l hl, hit m hm⟩).symm
    exact (mem_erase.mp h₁).1 eq
  have sum : (D.biUnion rest).card = D.card*10 := by
    rw [card_biUnion separate, sum_congr rfl ten]
    simp
  have sub : D.biUnion rest ⊆ univ.erase p := by
    intro q h
    obtain ⟨l,_,hq⟩ := mem_biUnion.mp h
    exact mem_erase.mpr ⟨(mem_erase.mp hq).1,mem_univ _⟩
  have restCount : (univ.erase p).card = 110 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have upper := card_le_card sub
  rw [sum,restCount] at upper
  let selected := (univ : Finset Row).filter fun r => known r (small a) = some true
  have eleven : ∀ b : Fin 16, ((univ : Finset Row).filter fun r =>
      known r (small b) = some true).card = 11 := by decide
  have inc : selected.image F.row ⊆ D := by
    intro l hl
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hl
    exact mem_filter.mpr ⟨mem_univ _,F.fixed _ _ _ (mem_filter.mp hr).2⟩
  have lower := card_le_card inc
  rw [card_image_of_injective _ (fun _ _ => F.rowInj _ _), show selected.card = 11 from eleven a] at lower
  have size : D.card = 11 := by omega
  refine ⟨size,?_⟩
  intro q ne
  have eq := eq_of_subset_of_card_le sub (by rw [sum,size,restCount])
  have member : q ∈ D.biUnion rest := eq ▸ mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩
  obtain ⟨l,hl,hq⟩ := mem_biUnion.mp member
  exact ⟨l,hit _ hl,(mem_filter.mp (mem_erase.mp hq).2).2⟩

theorem PartialRows.frameGeometry {A} (H : PartialRows A) : FrameGeometry A where
  lines F r := H.size _ (F.live r)
  points F a := (fullPencil H F a).1
  meet F l m ne := H.intersection _ _ (F.live l) (F.live m) (fun h => ne (F.rowInj _ _ h))
  join F a := (fullPencil H F a).2

theorem normalForm_of_frame {A : Matrix} (H : FrameGeometry A) (F : Frame A) :
    Nonempty (NormalForm A) := by
  classical
  obtain ⟨F',global⟩ := global_lex F
  obtain ⟨G,hG⟩ := extend_frame A H F'
  choose row rank perm marked inc using block_sortable_frame H G
  exact ⟨⟨G,by simpa [hG] using global,perm,fun g i => row g (perm g i),
    fun g i => rank g (perm g i),fun g i => marked g (perm g i),inc⟩⟩

#print axioms PartialRows.frameGeometry
end CaseFour
