import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xc991804081189a0811c0534c03360e68d4a1db8094c8f849ac8d820408dcd68b65325b281009a081cd64c991c9ac8100040a6b46f281324000230009c5809892532647c102047e69804081189a742856e1650508165021534c03360e6ce
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fefffef50000000000000000000) 1 76) tape = some 0 := by decide +kernel
theorem rankStep357 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fefffef50000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fefffef40000000000000000000 :=
  remove_sound (i := 76) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
