import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xf181869af53a64eee6855b3833c0d357064d357809af1b050a15b3d0cfe6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7800000000000000000000100000000000000000000) 1 167) tape = some 0 := by decide +kernel
theorem rankStep417 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7800000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7000000000000000000000100000000000000000000 :=
  remove_sound (i := 167) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
