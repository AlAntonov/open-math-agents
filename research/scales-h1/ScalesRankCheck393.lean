import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1b0348926b6681174d0a11da69a9124d4c1934d089d3849ad9f860d35e4d6c19dcd0cfc04d1738306061a6b84c1834d6cd9b360cad33f9a1460c6f39306769900e493433c78f26ca
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf00000000000100000000000000000000) 1 128) tape = some 0 := by decide +kernel
theorem rankStep393 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf00000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998be00000000000100000000000000000000 :=
  remove_sound (i := 128) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
