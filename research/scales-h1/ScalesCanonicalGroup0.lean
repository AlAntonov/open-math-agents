import ScalesCanonicalData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem canon0 : canonCheck 0 = true := by decide +kernel
theorem canon1 : canonCheck 1 = true := by decide +kernel
theorem canon2 : canonCheck 2 = true := by decide +kernel
theorem canon3 : canonCheck 3 = true := by decide +kernel
theorem canon4 : canonCheck 4 = true := by decide +kernel
theorem canon5 : canonCheck 5 = true := by decide +kernel
end ScalesSearch.Orbit
