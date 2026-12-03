import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xd9b3d0ad9eca
private theorem checked : readTree rankGraph 2 (restrict rankGraph (domainOf 0x100220114100a016000000000000000000004000000800000000000000000000000000000000100000000000000000000) 1 325) tape = some 0 := by decide +kernel
theorem rankStep459 (prior : RanksSound 0x100220114100a016000000000000000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a014000000000000000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 325) prior (deny_rank prior (by decide +kernel) rankGraph_valid 2 tape 0 checked)
end ScalesSearch.Orbit
