import CaseFourFormula
import Std.Tactic.BVDecide.LRAT.Checker

namespace CaseFour.CNF

/-- The standard-library checker adds one to every variable when converting
its input to LRAT numbering. DIMACS variables already start at one. -/
def checkerInput : Std.Sat.CNF Nat :=
  ⟨(dimacs.map (fun c => c.map fun l => (l.1 - 1,l.2))).toArray⟩

private theorem positive_number (v : Var) : 0 < number v := by
  cases v with
  | entry p => cases p; simp [number]
  | aux g k => simp only [number]; split <;> omega

private theorem positive_dimacs {c} (hc : c ∈ dimacs) {l} (hl : l ∈ c) : 0 < l.1 := by
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
  exact positive_number v.1

theorem checker_model {a} (model : NumericModel a) :
    checkerInput.eval (fun n => a (n+1)) = true := by
  unfold checkerInput Std.Sat.CNF.eval
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hc)
  obtain ⟨l,hl,hit⟩ := model d hd
  apply List.any_eq_true.mpr
  refine ⟨(l.1-1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
  have pos := positive_dimacs hd hl
  change (a (l.1-1+1) == l.2) = true
  rwa [show l.1-1+1 = l.1 by omega,beq_iff_eq]

theorem excluded_of_checked_lrat {A : Matrix} (H : Plane A) (S : PlaneIndex → Prop)
    (even : ∀ l, Even (physicalSupport A S l).card)
    (proof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (checked : Std.Tactic.BVDecide.LRAT.check proof checkerInput = true) :
    ¬ ProfileTransport.Fits (fun l p => A l p = true) S
      ProfileTransport.Carter.pattern2_1.survivor := by
  intro fits
  obtain ⟨a,ha⟩ := dimacs_model_of_plane H S even fits
  have no := Std.Tactic.BVDecide.LRAT.check_sound proof checkerInput checked (fun n => a (n+1))
  rw [checker_model ha] at no
  contradiction

end CaseFour.CNF
