import CaseFourJoins
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

namespace CaseFour

abbrev PlaneIndex := Fin 111
abbrev Matrix := PlaneIndex → PlaneIndex → Bool
def onLine (A : Matrix) (l : PlaneIndex) := Finset.univ.filter (fun p => A l p)

structure Plane (A : Matrix) : Prop where
  lines : ∀ l, (onLine A l).card = 11
  points : ∀ p, (Finset.univ.filter (fun l => A l p)).card = 11
  meet : ∀ l m, l ≠ m → ∃! p, A l p = true ∧ A m p = true
  join : ∀ p q, p ≠ q → ∃! l, A l p = true ∧ A l q = true

/-- Incidence facts needed by the Carter encoding after selecting the 80 rows.
They also apply to partial matrices whose unused ambient rows are empty. -/
structure FrameGeometry (A : Matrix) : Prop where
  lines : ∀ (F : Frame A) r, (onLine A (F.row r)).card = 11
  points : ∀ (F : Frame A) a, (Finset.univ.filter (fun l => A l (F.col (small a)))).card = 11
  meet : ∀ (F : Frame A) l m, l ≠ m → ∃! p, A (F.row l) p = true ∧ A (F.row m) p = true
  join : ∀ (F : Frame A) a q, F.col (small a) ≠ q →
    ∃ l, A l (F.col (small a)) = true ∧ A l q = true

theorem Plane.frameGeometry {A} (H : Plane A) : FrameGeometry A :=
  ⟨fun F r => H.lines (F.row r),fun F a => H.points (F.col (small a)),
   fun F _ _ h => H.meet _ _ (fun e => h (F.rowInj _ _ e)),
   fun _ _ _ h => (H.join _ _ h).exists⟩

def sharedPoint (i : Fin 8) : Col := if i.val % 2 = 0 then 1 else 4

private theorem shared (i : Fin 8) (hi : i.val < 4) :
    known 17 (sharedPoint i) = some true ∧ known (heavy i) (sharedPoint i) = some true := by
  have check : ∀ j : Fin 8, j.val < 4 →
      known 17 (sharedPoint j) = some true ∧ known (heavy j) (sharedPoint j) = some true := by decide
  exact check i hi

theorem five_outside_frame {A : Matrix} (H : FrameGeometry A) (F : Frame A) :
    ∃ f : Fin 5 ↪ PlaneIndex, ∀ j,
      A (F.row 17) (f j) = true ∧ ∀ i : Fin 8, A (F.row (heavy i)) (f j) = false := by
  classical
  have distinct (i : Fin 8) : F.row 17 ≠ F.row (heavy i) := by
    intro eq
    have hi := congrArg Fin.val (F.rowInj _ _ eq)
    change 17 = i.val at hi
    omega
  have ne (i : Fin 8) : (17 : Row) ≠ heavy i := fun h => distinct i (congrArg F.row h)
  let meet (i : Fin 8) := (H.meet F _ _ (ne i)).choose
  have unique (i : Fin 8) (p) (hp : A (F.row 17) p = true ∧ A (F.row (heavy i)) p = true) :
      p = meet i := (H.meet F _ _ (ne i)).choose_spec.2 p hp
  let late (j : Fin 4) : Fin 8 := ⟨j.val+4, by omega⟩
  let forbidden := ({F.col 1, F.col 4} : Finset _) ∪ Finset.univ.image (fun j => meet (late j))
  have bound : forbidden.card ≤ 6 := by
    have h1 := Finset.card_union_le ({F.col 1, F.col 4} : Finset _)
      (Finset.univ.image (fun j => meet (late j)))
    have h2 := Finset.card_image_le (s := Finset.univ) (f := fun j => meet (late j))
    have h3 := Finset.card_insert_le (F.col 1) ({F.col 4} : Finset _)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h2 h3
    change (({F.col 1, F.col 4} : Finset _) ∪ _).card ≤ _
    omega
  let free := onLine A (F.row 17) \ forbidden
  have enough : 5 ≤ free.card := by
    have h := Finset.card_le_card (show onLine A (F.row 17) ⊆ free ∪ forbidden from by
      intro p hp
      by_cases e : p ∈ forbidden
      · exact Finset.mem_union_right _ e
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,e⟩))
    have hu := Finset.card_union_le free forbidden
    rw [H.lines F 17] at h
    omega
  let f := Finset.orderEmbOfCardLe (s := free) enough
  refine ⟨f.toEmbedding, ?_⟩
  intro j
  have hj : f j ∈ free := Finset.orderEmbOfCardLe_mem ..
  obtain ⟨on, outside⟩ := Finset.mem_sdiff.mp hj
  have on' : A (F.row 17) (f j) = true := (Finset.mem_filter.mp on).2
  refine ⟨on', ?_⟩
  intro i
  apply Bool.eq_false_iff.mpr
  intro hit
  apply outside
  have eq := unique i (f j) ⟨on', hit⟩
  by_cases hi : i.val < 4
  · obtain ⟨a,b⟩ := shared i hi
    have atSupport := unique i (F.col (sharedPoint i)) ⟨F.fixed _ _ _ a, F.fixed _ _ _ b⟩
    rw [eq.trans atSupport.symm]
    apply Finset.mem_union_left
    unfold sharedPoint
    split <;> simp
  · apply Finset.mem_union_right
    let k : Fin 4 := ⟨i.val-4, by omega⟩
    have ek : late k = i := Fin.ext (by dsimp [k,late]; omega)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by rw [ek,eq]⟩

theorem five_outside {A : Matrix} (H : Plane A) (F : Frame A) :
    ∃ f : Fin 5 ↪ PlaneIndex, ∀ j,
      A (F.row 17) (f j) = true ∧ ∀ i : Fin 8, A (F.row (heavy i)) (f j) = false :=
  five_outside_frame H.frameGeometry F

end CaseFour
