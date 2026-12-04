import CaseFourChainLift
import CaseFourRootRanges
import CaseFourProjectivePlane

namespace CaseFour
open Configuration Packed

theorem pattern21_of_table
    (roots : ∀ {A : Matrix} (N : NormalForm A), Plane A →
      RootRange (CNF.numericVal N) 1 193299)
    (conflict : ∀ a, BVS.SatBelowL a look 193299 → False)
    {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10) (S : P → Prop)
    (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l})) :
    ¬ ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor := by
  intro fits
  obtain ⟨A,H,⟨N⟩⟩ := projectivePlane_normalForm order10 S even fits
  apply conflict (CNF.numericVal N)
  intro i c hi bound hit
  exact roots N H i hi bound c ((look_early (by omega)).symm.trans hit)

#print axioms pattern21_of_table
end CaseFour
