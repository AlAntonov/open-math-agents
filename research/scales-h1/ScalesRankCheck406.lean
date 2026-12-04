import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1524e0cfe685760c2ce560e6ae0c19e4d0a018459c181ad573833c0d3433f9ad9f869ab830c9a183269ad97069a927070b39b247735b4a
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9840000000000000000100000000000000000000) 1 150) tape = some 0 := by decide +kernel
theorem rankStep406 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9840000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9800000000000000000100000000000000000000 :=
  remove_sound (i := 150) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
