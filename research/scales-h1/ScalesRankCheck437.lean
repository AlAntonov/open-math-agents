import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1d867728502000814e7632724193a51e74783870729d1e8139d4d
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220c000000800000000000000000000000000000000100000000000000000000) 1 243) tape = some 0 := by decide +kernel
theorem rankStep437 (prior : RanksSound 0x100220114100a0178310c005488150838220c000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c0054881508382204000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 243) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
