import CarterMatches

namespace ProfileTransport.Carter

/-- From the local four-secant labels to the labels of the Scales graph. -/
def scalesRows : List Nat := [1,2,0,7,3,4,5,6]

theorem scalesRows_injective :
    ∀ (i j : Fin 8), renumber scalesRows i = renumber scalesRows j → i = j := by decide

def scalesIndex (a b : Fin 8) : Nat :=
  let i := min a.val b.val
  let j := max a.val b.val
  i*(15-i)/2+j-i-1

/-- The twelve intersections outside the support give exactly the twelve
set bits in the upstream Scales word, in the upstream pair order. -/
theorem pattern21_scales :
    ∀ (i j : Fin 8), i < j →
      ((List.finRange 111).any fun c => decide (16 ≤ c.val) &&
        entry pattern2_1.survivor i c && entry pattern2_1.survivor j c) =
      (0x3da1087 : Nat).testBit (scalesIndex (renumber scalesRows i) (renumber scalesRows j)) := by
  decide +kernel

#print axioms pattern21_scales
end ProfileTransport.Carter
