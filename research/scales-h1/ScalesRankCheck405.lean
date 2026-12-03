import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x3368dc2ca6e142ca3a0c205940c2850a1651d6474d9b046cdcd641584a67280050729b850b282836e1654e
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9850000000000000000100000000000000000000) 1 148) tape = some 0 := by decide +kernel
theorem rankStep405 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9850000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9840000000000000000100000000000000000000 :=
  remove_sound (i := 148) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
