import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x15b056cd833c060e6bc9af1fcd6c195865735b068735e867619dbb9a9a6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7c00000000000000000000100000000000000000000) 1 166) tape = some 0 := by decide +kernel
theorem rankStep416 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7c00000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7800000000000000000000100000000000000000000 :=
  remove_sound (i := 166) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
