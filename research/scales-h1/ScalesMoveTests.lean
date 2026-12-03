import ScalesMoveRead

/-! Kernel checks for the three involutions on indexed pencils. -/
namespace ScalesSearch.Move
set_option maxHeartbeats 0
set_option maxRecDepth 150000

theorem checked0 : allNat 2806 (pencilCheck 0) = true := by decide +kernel
theorem checked1 : allNat 2806 (pencilCheck 1) = true := by decide +kernel
theorem checked2 : allNat 2806 (pencilCheck 2) = true := by decide +kernel

#print axioms checked2
end ScalesSearch.Move
