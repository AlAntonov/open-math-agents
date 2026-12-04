import CaseFourActions
import CaseFourEven
import CaseFourLabeling

namespace CaseFour
open Finset ProfileTransport ProfileTransport.Carter

noncomputable def physicalSupport (A : Matrix) (S : PlaneIndex → Prop) (l : PlaneIndex) :
    Finset PlaneIndex := by
  classical
  exact univ.filter (fun p => S p ∧ A l p = true)

/-- Entry from the original, locally numbered weight-16 pattern. The parity
assumption is on the physical points, independent of all choices of labels. -/
theorem frame_of_pattern {A : Matrix} (H : Plane A) (S : PlaneIndex → Prop)
    (even : ∀ l, Even (physicalSupport A S l).card)
    (fits : Fits (fun l p => A l p = true) S pattern2_1.survivor) :
    Nonempty (Frame A) := by
  classical
  obtain ⟨r,c,hr,hc,hs,he⟩ := pattern2_1.transport pattern2_1_valid _ _ fits
  let p := fun j : Col => c (inside j)
  let s := fun j : Fin 16 => p (small j)
  have ci : Function.Injective c := fun _ _ => hc _ _
  have cp : Function.Injective p := fun i j e =>
    Fin.ext (congrArg (fun k : PlaneIndex => k.val) (ci e))
  have cs : Function.Injective s := fun i j e =>
    Fin.ext (congrArg (fun k : Col => k.val) (cp e))
  have top (i : Fin 8) (j : Col) :
      known (heavy i) j = some (A (r i) (p j)) := by
    have hb := Bool.eq_iff_iff.mpr (he i (inside j))
    simp [known,heavy,i.isLt,p,inside,entry] at hb ⊢
    exact hb.symm
  have onS (i : Fin 8) (j : Fin 16) : A (r i) (s j) = heavyBit i j := by
    exact Bool.eq_iff_iff.mpr (he i (inside (small j)))
  have covered : Function.Surjective c := (Finite.injective_iff_surjective).mp ci
  have even' (l) : Even (supportOn A s l).card := by
    have eq : (supportOn A s l).image s = physicalSupport A S l := by
      ext q
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_univ _, (hs _).mpr j.isLt, (mem_filter.mp hj).2⟩
      · intro h
        obtain ⟨_,hS,on⟩ := mem_filter.mp h
        obtain ⟨i,rfl⟩ := covered q
        let j : Fin 16 := ⟨i.val,(hs i).mp hS⟩
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,on⟩,rfl⟩
    have e := even l
    rwa [← eq, card_image_of_injective _ cs] at e
  apply build_frame A r p (fun _ _ eq => cp eq) top
  · intro x y ne
    exact (H.join x y ne).exists
  · exact thin_of_even H r s (fun _ _ => hr _ _) cs onS even'

theorem canonical_labeling_of_pattern {A : Matrix} (H : Plane A) (S : PlaneIndex → Prop)
    (even : ∀ l, Even (physicalSupport A S l).card)
    (fits : Fits (fun l p => A l p = true) S pattern2_1.survivor) :
    ∃ G : Labeling A, ∀ g, (Lex.clauses true G.frame.word
      (G.frame.renamed g (all_preserve g)).word).all id = true := by
  obtain ⟨F⟩ := frame_of_pattern H S even fits
  obtain ⟨F',hh⟩ := global_lex F
  obtain ⟨G,hG⟩ := extend A H F'
  exact ⟨G, by simpa [hG] using hh⟩

end CaseFour
