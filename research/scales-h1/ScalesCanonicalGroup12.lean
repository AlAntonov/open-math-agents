import ScalesCanonicalData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem canon12 : canonCheck 12 = true := by decide +kernel
theorem canon13 : canonCheck 13 = true := by decide +kernel
theorem canon14 : canonCheck 14 = true := by decide +kernel
theorem canon15 : canonCheck 15 = true := by decide +kernel
theorem canon16 : canonCheck 16 = true := by decide +kernel
theorem canon17 : canonCheck 17 = true := by decide +kernel
end ScalesSearch.Orbit
