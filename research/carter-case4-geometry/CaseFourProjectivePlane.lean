import CaseFourRefutation
import CaseFourStream
import Mathlib.Combinatorics.Configuration

namespace CaseFour
open Configuration

private theorem count_preimage {α β : Type} [Fintype α] (e : α ≃ β) (s : β → Prop)
    [DecidablePred (fun x => s (e x))] :
    (Finset.univ.filter (fun x => s (e x))).card = Nat.card {y // s y} := by
  classical
  let eqv : {x // x ∈ Finset.univ.filter (fun x => s (e x))} ≃ {y // s y} :=
    { toFun := fun x => ⟨e x.1,(Finset.mem_filter.mp x.2).2⟩
      invFun := fun y => ⟨e.symm y.1,by simp [y.2]⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  exact ((Nat.card_eq_fintype_card.trans (Fintype.card_coe _)).symm).trans (Nat.card_congr eqv)

/-- The case-4 reduction for the projective-plane type used in Erdős 723,
with the weight-16 support expressed on the original point type. -/
private theorem projectivePlane_matrix {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10) (S : P → Prop)
    (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l}))
    (fits : ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor) :
    ∃ (A : Matrix) (T : PlaneIndex → Prop), Plane A ∧
      (∀ l, Even (physicalSupport A T l).card) ∧
      ProfileTransport.Fits (fun l p => A l p = true) T ProfileTransport.Carter.pattern2_1.survivor := by
  classical
  let points := (Fintype.equivFinOfCardEq (show Fintype.card P = 111 by
    rw [ProjectivePlane.card_points P L,order10]; decide)).symm
  let lines := (Fintype.equivFinOfCardEq (show Fintype.card L = 111 by
    rw [ProjectivePlane.card_lines P L,order10]; decide)).symm
  let A : Matrix := fun l p => decide (points p ∈ lines l)
  have plane : Plane A := by
    constructor
    · intro l
      change (Finset.univ.filter (fun p => decide (points p ∈ lines l) = true)).card = 11
      simp only [decide_eq_true_eq]
      rw [count_preimage points (fun p => p ∈ lines l)]
      exact (ProjectivePlane.pointCount_eq P (lines l)).trans (by rw [order10])
    · intro p
      change (Finset.univ.filter (fun l => decide (points p ∈ lines l) = true)).card = 11
      simp only [decide_eq_true_eq]
      rw [count_preimage lines (fun l => points p ∈ l)]
      exact (ProjectivePlane.lineCount_eq L (points p)).trans (by rw [order10])
    · intro l m ne
      obtain ⟨p,h,u⟩ := HasPoints.existsUnique_point P L _ _ (lines.injective.ne ne)
      refine ⟨points.symm p,by simpa [A] using h,?_⟩
      intro q hq
      apply points.injective
      simpa using u (points q) (by simpa [A] using hq)
    · intro p q ne
      obtain ⟨l,h,u⟩ := HasLines.existsUnique_line P L _ _ (points.injective.ne ne)
      refine ⟨lines.symm l,by simpa [A] using h,?_⟩
      intro m hm
      apply lines.injective
      simpa using u (lines m) (by simpa [A] using hm)
  refine ⟨A, fun p => S (points p), plane, ?_, ?_⟩
  · intro l
    simpa only [physicalSupport,A,decide_eq_true_eq,
      count_preimage points (fun p => S p ∧ p ∈ lines l)] using even (lines l)
  · obtain ⟨r,c,ir,ic,hs,he⟩ := fits
    refine ⟨fun i => lines.symm (r i),fun j => points.symm (c j),
      fun i j h => ir _ _ (lines.symm.injective h),
      fun i j h => ic _ _ (points.symm.injective h),?_,?_⟩
    · simpa using hs
    · simpa [A] using he

theorem projectivePlane_normalForm {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10) (S : P → Prop)
    (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l}))
    (fits : ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor) :
    ∃ A : Matrix, Plane A ∧ Nonempty (NormalForm A) := by
  obtain ⟨A,T,H,parity,pattern⟩ := projectivePlane_matrix order10 S even fits
  exact ⟨A,H,normal_form H T parity pattern⟩

theorem projectivePlane_model {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10) (S : P → Prop)
    (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l}))
    (fits : ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor) :
    ∃ a, CNF.NumericModel a := by
  obtain ⟨A,T,H,parity,pattern⟩ := projectivePlane_matrix order10 S even fits
  exact CNF.dimacs_model_of_plane H T parity pattern

theorem projectivePlane_excluded_of_unsat {P L : Type} [Membership P L] [Fintype P]
    [Fintype L] [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10)
    (S : P → Prop) (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l}))
    (unsat : CNF.checkerInput.Unsat) :
    ¬ ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor := by
  intro fits
  obtain ⟨a,ha⟩ := projectivePlane_model order10 S even fits
  have no := unsat (fun n => a (n+1))
  rw [CNF.checker_model ha] at no
  contradiction

theorem projectivePlane_excluded_of_binary {P L : Type} [Membership P L] [Fintype P]
    [Fintype L] [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10)
    (S : P → Prop) (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l}))
    {certificate : ByteArray} (checked : RUP.checkBinary CNF.checkerInput certificate = true) :
    ¬ ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor :=
  projectivePlane_excluded_of_unsat order10 S even (RUP.unsat_of_binary checked)

open Std.Tactic.BVDecide.LRAT in
theorem projectivePlane_excluded_of_chunks {P L : Type} [Membership P L] [Fintype P]
    [Fintype L] [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10)
    (S : P → Prop) (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l}))
    (chunks : List (Array IntAction))
    (done : chunks.foldl RUP.runChunk (.active (Internal.CNF.convertLRAT CNF.checkerInput)) =
      .refuted) :
    ¬ ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor :=
  projectivePlane_excluded_of_unsat order10 S even (RUP.unsat_of_chunks _ _ done)

end CaseFour
