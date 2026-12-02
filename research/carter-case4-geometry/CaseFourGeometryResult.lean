import CaseFourProjectivePlane
import CaseFourScalesFormula

/-! Geometric consequences of unsatisfiability of the exported case-4
CNF. This module can be checked before running the LRAT replay. -/

namespace CaseFour
open Configuration

theorem pattern21_of_case4_refutation
    (conflict : ∀ a, ¬ CNF.NumericModel a)
    {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10) (S : P → Prop)
    (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l})) :
    ¬ ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor := by
  intro fits
  obtain ⟨a, ha⟩ := projectivePlane_model order10 S even fits
  exact conflict a ha

theorem Scales.h1_of_case4_refutation
    (conflict : ∀ a, ¬ CNF.NumericModel a) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Scales.catalog_of_dimacs conflict

#print axioms pattern21_of_case4_refutation
#print axioms Scales.h1_of_case4_refutation
end CaseFour
