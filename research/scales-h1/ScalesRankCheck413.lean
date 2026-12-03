import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1d1c380a73c7479fca38e97ca0e70f829c78e1e0c0814d
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7f80000000000000000000100000000000000000000) 1 163) tape = some 0 := by decide +kernel
theorem rankStep413 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7f80000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7f00000000000000000000100000000000000000000 :=
  remove_sound (i := 163) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
