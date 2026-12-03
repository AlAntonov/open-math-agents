import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x2850aae2ce7ad9b061e19dcd7091c060d35e850edd3ce7811dbc9aed74d0a19e4d0a15eca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b4000000000000000000000100000000000000000000) 1 170) tape = some 0 := by decide +kernel
theorem rankStep420 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b4000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b0000000000000000000000100000000000000000000 :=
  remove_sound (i := 170) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
