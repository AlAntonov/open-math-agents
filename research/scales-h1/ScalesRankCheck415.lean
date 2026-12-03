import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x6c19ebd0c147ce6c1184e7a15ebd0a142b0083028568c02849cf42ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7e00000000000000000000100000000000000000000) 1 165) tape = some 0 := by decide +kernel
theorem rankStep415 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7e00000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7c00000000000000000000100000000000000000000 :=
  remove_sound (i := 165) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
