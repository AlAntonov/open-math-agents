import ScalesCanonicalData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem canon6 : canonCheck 6 = true := by decide +kernel
theorem canon7 : canonCheck 7 = true := by decide +kernel
theorem canon8 : canonCheck 8 = true := by decide +kernel
theorem canon9 : canonCheck 9 = true := by decide +kernel
theorem canon10 : canonCheck 10 = true := by decide +kernel
theorem canon11 : canonCheck 11 = true := by decide +kernel
end ScalesSearch.Orbit
