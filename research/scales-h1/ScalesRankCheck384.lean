import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x50ac8e9d0e146041b2800000006ca3a74ea2047269d0a0028d0b28e9d4408e4d8000dcd0acce850a0d8050b282b30a0d8050a1650560a19b0947428508ac2ca046e6ce
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0000000100000000000000000000) 1 113) tape = some 0 := by decide +kernel
theorem rankStep384 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19dc0000000100000000000000000000 :=
  remove_sound (i := 113) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
