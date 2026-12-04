import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x739ebc0d341867efe6b74a142839cf5e864c183069ad9e867a1400701301ce7699e070f35b850b3833849192049a192005d017009ae26850a027241c2c5cd0aa01809c11c4d60141850939eca
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998b000000000000100000000000000000000) 1 132) tape = some 0 := by decide +kernel
theorem rankStep397 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998b000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998a000000000000100000000000000000000 :=
  remove_sound (i := 132) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
