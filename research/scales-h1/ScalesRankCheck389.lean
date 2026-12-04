import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x2e505047428507281309475bca6409b8d60125250b29b8d60125053a142b30ac8eb21472683061654e
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19800000000100000000000000000000) 1 119) tape = some 0 := by decide +kernel
theorem rankStep389 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19800000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19000000000100000000000000000000 :=
  remove_sound (i := 119) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
