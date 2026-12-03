import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x18fc7037135b4a
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x1002201101000000000000000000000000004000000800000000000000000000000000000000100000000000000000000) 1 356) tape = some 0 := by decide +kernel
theorem rankStep465 (prior : RanksSound 0x1002201101000000000000000000000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x1002201001000000000000000000000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 356) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
