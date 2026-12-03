import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x2bd7ad9b345c1a6860c026bd16027069af5b056e167054a0e7389aee6b6060d3039ad9b4a
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7fc0000000000000000000100000000000000000000) 1 162) tape = some 0 := by decide +kernel
theorem rankStep412 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7fc0000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7f80000000000000000000100000000000000000000 :=
  remove_sound (i := 162) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
