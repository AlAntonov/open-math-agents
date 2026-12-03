import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xd98335b38338701c3384f353ae9a0d3069a383009a39f869a1473c9afd3ae9a1034d6cd9c07701834d70183469a1d7381e026860c19dc49af5eb66c142b79c01d8e7efde0c9ad904e0a197cd7aee6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998be00000000000100000000000000000000) 1 129) tape = some 0 := by decide +kernel
theorem rankStep394 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998be00000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bc00000000000100000000000000000000 :=
  remove_sound (i := 129) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
