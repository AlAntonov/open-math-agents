import CaseFourFullChain
import CaseFourInitialRange
import CaseFourPatternBridge

namespace CaseFour
open Configuration Packed

/-- Carter pattern 2.1 with even support cannot occur in a plane of order ten. -/
theorem pattern21_excluded {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (order10 : ProjectivePlane.order P L = 10) (S : P → Prop)
    (even : ∀ l : L, Even (Nat.card {p : P // S p ∧ p ∈ l})) :
    ¬ ProfileTransport.Fits (fun (l : L) (p : P) => p ∈ l) S
      ProfileTransport.Carter.pattern2_1.survivor :=
  pattern21_of_table initialRange refuted order10 S even

#print axioms pattern21_excluded
end CaseFour
