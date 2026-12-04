import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xa142b60a161ce6e1c3060c1e6b67a181cd6ecdb854addbb79c15b36703834d0ace73608326801f3430b9a19e4d6099c4d70f26a40a1674a
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859988000000000000100000000000000000000) 1 135) tape = some 0 := by decide +kernel
theorem rankStep399 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859988000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859980000000000000100000000000000000000 :=
  remove_sound (i := 135) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
