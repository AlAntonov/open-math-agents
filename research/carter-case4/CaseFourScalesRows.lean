import CaseFourScalesFrame

namespace CaseFour.Scales
open Finset

def pad {L : Type} (M : L → P → Bool) (F : Frame M) : Matrix := fun l p =>
  if hl : l.val < 80 then M (F.row ⟨l.val,hl⟩) (pointEquiv p) else false

def paddedFrame {L : Type} (M : L → P → Bool) (F : Frame M) : Frame (pad M F) where
  row r := ⟨r.val,by have := r.isLt; omega⟩
  col c := pointEquiv.symm (F.col c)
  rowInj i j h := Fin.ext (congrArg (fun r : PlaneIndex => r.val) h)
  colInj i j h := F.colInj i j (pointEquiv.symm.injective h)
  fixed r c b h := by simpa [pad,r.isLt] using F.fixed r c b h

theorem partial_of_selected {L : Type} (M : L → P → Bool) (F : Frame M) [Fintype P]
    (sizes : ∀ l, (univ.filter (fun p => M l p = true)).card = 11)
    (meet : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) : PartialRows (pad M F) := by
  classical
  have rowBound {l} (h : LiveRow (pad M F) l) : l.val < 80 := by
    obtain ⟨p,hp⟩ := h
    by_contra bad
    simp [pad,bad] at hp
  constructor
  · intro l live
    let r : Row := ⟨l.val,rowBound live⟩
    have eq : onLine (pad M F) l =
        (univ.filter (fun p => M (F.row r) p = true)).map pointEquiv.symm.toEmbedding := by
      ext p
      simp [onLine,pad,rowBound live,r]
    rw [eq,card_map,sizes]
  · intro l m hl hm ne
    let r : Row := ⟨l.val,rowBound hl⟩
    let s : Row := ⟨m.val,rowBound hm⟩
    have distinct : F.row r ≠ F.row s := fun h =>
      ne (Fin.ext (congrArg (fun x : Row => x.val) (F.rowInj r s h)))
    obtain ⟨p,hit,uniq⟩ := meet _ _ distinct
    refine ⟨pointEquiv.symm p,by simpa [pad,rowBound hl,rowBound hm,r,s] using hit,?_⟩
    intro q hq
    apply pointEquiv.injective
    rw [pointEquiv.apply_symm_apply]
    apply uniq
    simpa [pad,rowBound hl,rowBound hm,r,s] using hq

theorem normalized_of_secants {s : Finset P} {A : Fin 8 → P → Bool} (B : ↥(secants s A) → P → Bool)
    [Fintype P] (entryB : ∀ b p, p ∈ s → (B b p = true ↔ p ∈ b.val))
    (fits : ProfileTransport.Fits (fun a p => A a p = true) (fun p => p ∈ s)
      ProfileTransport.Carter.pattern2_1.survivor)
    (sizes : ∀ l, (univ.filter (fun p => Sum.elim A B l p = true)).card = 11)
    (meet : ∀ l m, l ≠ m → ∃! p, Sum.elim A B l p = true ∧ Sum.elim A B m p = true) :
    ∃ X : Matrix, FrameGeometry X ∧ Nonempty (NormalForm X) := by
  obtain ⟨F⟩ := frame_of_secants B entryB fits
  have H := (partial_of_selected _ F sizes meet).frameGeometry
  exact ⟨_,H,normalForm_of_frame H (paddedFrame _ F)⟩

#print axioms normalized_of_secants
end CaseFour.Scales
