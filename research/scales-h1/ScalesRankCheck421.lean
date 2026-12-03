import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1e8d0b382858739ebd493a04d1b39daf1f3824d6cdc2c59c01a4e0acc2ce661674a
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b0000000000000000000000100000000000000000000) 1 172) tape = some 0 := by decide +kernel
theorem rankStep421 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b0000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400a0000000000000000000000100000000000000000000 :=
  remove_sound (i := 172) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
