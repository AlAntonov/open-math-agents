import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xc183060d081409c2a73a153834d
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f0000000000000000000000000000100000000000000000000) 1 196) tape = some 0 := by decide +kernel
theorem rankStep429 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f0000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000e0000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 196) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
