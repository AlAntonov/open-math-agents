import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xe82069408e4e1408e079ce8f1e761a5061ce253a0ce9d3a0e183869479d3a0c3c7867f28f4d
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000e0000000000000000000000000000100000000000000000000) 1 197) tape = some 0 := by decide +kernel
theorem rankStep430 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000e0000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000c0000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 197) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
