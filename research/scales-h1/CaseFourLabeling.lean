import CaseFourOutside

namespace CaseFour
open Finset

abbrev FullCol := Fin 65
def old (c : Col) : FullCol := ⟨c.val, by omega⟩
def extra (j : Fin 5) : FullCol := ⟨60+j.val, by omega⟩

structure Labeling (A : Matrix) where
  frame : Frame A
  col : FullCol → PlaneIndex
  colInj : Function.Injective col
  inside : ∀ c, col (old c) = frame.col c
  outside : ∀ j, A (frame.row 17) (col (extra j)) = true ∧
    ∀ i : Fin 8, A (frame.row (heavy i)) (col (extra j)) = false

private theorem hasHeavy (c : Col) : ∃ i : Fin 8, known (heavy i) c = some true := by
  have chk : ∀ j : Col, ∃ i : Fin 8, known (heavy i) j = some true := by decide
  exact chk c

theorem extend_frame (A : Matrix) (H : FrameGeometry A) (F : Frame A) :
    ∃ G : Labeling A, G.frame = F := by
  obtain ⟨f,hf⟩ := five_outside_frame H F
  let col := fun (c : FullCol) => if hc : c.val < 60 then F.col ⟨c.val,hc⟩
    else f ⟨c.val-60,by omega⟩
  have diff (c : Col) (j : Fin 5) : F.col c ≠ f j := by
    obtain ⟨i,hi⟩ := hasHeavy c
    have on := F.fixed _ _ _ hi
    intro eq
    rw [eq, (hf j).2 i] at on
    contradiction
  have inj : Function.Injective col := by
    intro i j eq
    unfold col at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun c : Col => c.val) (F.colInj _ _ eq))
    · exact (diff _ _ eq).elim
    · exact (diff _ _ eq.symm).elim
    · have ee := congrArg (fun x : Fin 5 => x.val) (f.injective eq)
      dsimp at ee
      apply Fin.ext
      omega
  refine ⟨⟨F,col,inj,?_,?_⟩,rfl⟩
  · intro c
    simp [col, old, c.isLt]
  · intro j
    simpa [col, extra, show ¬ 60 + j.val < 60 by omega] using hf j

theorem extend (A : Matrix) (H : Plane A) (F : Frame A) :
    ∃ G : Labeling A, G.frame = F :=
  extend_frame A H.frameGeometry F

theorem saturated_points_frame {A : Matrix} (H : FrameGeometry A) (F : Frame A) (a : Fin 16) :
    ∀ l, A l (F.col (small a)) = true → ∃ r, F.row r = l ∧ known r (small a) = some true := by
  classical
  let labels := (univ : Finset Row).filter (fun r => known r (small a) = some true)
  have counts : ∀ j : Fin 16, ((univ : Finset Row).filter
      (fun r => known r (small j) = some true)).card = 11 := by decide
  let physical := (univ : Finset PlaneIndex).filter (fun l => A l (F.col (small a)))
  have eq : labels.image F.row = physical := by
    apply eq_of_subset_of_card_le
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hl
      exact mem_filter.mpr ⟨mem_univ _, F.fixed _ _ _ (mem_filter.mp hr).2⟩
    · rw [show physical.card = 11 from H.points F a, card_image_of_injective _ (fun _ _ => F.rowInj _ _),
          show labels.card = 11 from counts a]
  intro l hl
  have e : l ∈ labels.image F.row := eq ▸ mem_filter.mpr ⟨mem_univ _,hl⟩
  obtain ⟨r, hr, er⟩ := mem_image.mp e
  exact ⟨r,er,(mem_filter.mp hr).2⟩

theorem saturated_points {A : Matrix} (H : Plane A) (F : Frame A) (a : Fin 16) :
    ∀ l, A l (F.col (small a)) = true → ∃ r, F.row r = l ∧ known r (small a) = some true :=
  saturated_points_frame H.frameGeometry F a

theorem saturated_lines_frame {A : Matrix} (H : FrameGeometry A) (F : Frame A) (i : Fin 8) :
    ∀ p, A (F.row (heavy i)) p = true → ∃ c, F.col c = p ∧ known (heavy i) c = some true := by
  classical
  let labels := (univ : Finset Col).filter (fun c => known (heavy i) c = some true)
  have counts : ∀ j : Fin 8, ((univ : Finset Col).filter
      (fun c => known (heavy j) c = some true)).card = 11 := by decide
  have eq : labels.image F.col = onLine A (F.row (heavy i)) := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, F.fixed _ _ _ (mem_filter.mp hc).2⟩
    · rw [H.lines F (heavy i), card_image_of_injective _ (fun _ _ => F.colInj _ _),
          show labels.card = 11 from counts i]
  intro p hp
  have e : p ∈ labels.image F.col := eq ▸ mem_filter.mpr ⟨mem_univ _,hp⟩
  obtain ⟨c, hc, e⟩ := mem_image.mp e
  exact ⟨c,e,(mem_filter.mp hc).2⟩

theorem saturated_lines {A : Matrix} (H : Plane A) (F : Frame A) (i : Fin 8) :
    ∀ p, A (F.row (heavy i)) p = true → ∃ c, F.col c = p ∧ known (heavy i) c = some true :=
  saturated_lines_frame H.frameGeometry F i

end CaseFour
