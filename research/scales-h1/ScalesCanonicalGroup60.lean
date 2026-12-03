import ScalesCanonicalData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem canon60 : canonCheck 60 = true := by decide +kernel
theorem canon61 : canonCheck 61 = true := by decide +kernel
theorem canon62 : canonCheck 62 = true := by decide +kernel
end ScalesSearch.Orbit
