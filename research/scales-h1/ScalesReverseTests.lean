import ScalesDisjointSearch
import ScalesCliqueSearch

/-! Verify the set bits in the tables of all eight heavy lines. -/

namespace ScalesSearch.Fast

def verifyReverse (v k : Nat) : Bool :=
  Nat.blt (rawBucket v k) (Nat.shiftLeft 1 422) &&
  Domains.allBits (fun j => (shapeAt (expandId v j)).testBit k) 422 (rawBucket v k)

set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem reverse0 : ∀ k : Fin 84, verifyReverse 0 k.val = true := by decide +kernel
theorem reverse1 : ∀ k : Fin 84, verifyReverse 1 k.val = true := by decide +kernel
theorem reverse2 : ∀ k : Fin 84, verifyReverse 2 k.val = true := by decide +kernel
theorem reverse3 : ∀ k : Fin 84, verifyReverse 3 k.val = true := by decide +kernel
theorem reverse4 : ∀ k : Fin 84, verifyReverse 4 k.val = true := by decide +kernel
theorem reverse5 : ∀ k : Fin 84, verifyReverse 5 k.val = true := by decide +kernel
theorem reverse6 : ∀ k : Fin 84, verifyReverse 6 k.val = true := by decide +kernel
theorem reverse7 : ∀ k : Fin 84, verifyReverse 7 k.val = true := by decide +kernel

#print axioms reverse7
end ScalesSearch.Fast
