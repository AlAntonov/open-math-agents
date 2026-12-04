import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x367ad9b366c1800000e26864c9934d68f5b360011a049cfc34048fe684408024e0cf1020093a6b60ad9eca
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff0000000000000000000100000000000000000000) 1 160) tape = some 0 := by decide +kernel
theorem rankStep410 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff0000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7fe0000000000000000000100000000000000000000 :=
  remove_sound (i := 160) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
