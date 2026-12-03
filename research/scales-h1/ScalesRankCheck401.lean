import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1d864c1a6a606983064cec3069a9804d7a15a345a367360ad1a039cf42b366167366cf42b7660d2ce7a19dcd6cf5eb66c9934d1c1833b9afdd830cba6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859900000000000000100000000000000000000) 1 140) tape = some 0 := by decide +kernel
theorem rankStep401 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859900000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859800000000000000100000000000000000000 :=
  remove_sound (i := 140) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
