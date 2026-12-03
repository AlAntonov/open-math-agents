import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x102040a73a0660dce0408c1f9ce8f1e76ee506761a53a8538f1c040a73a74785029c1014e54001000138f4d
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f7000000000000000000000000000100000000000000000000) 1 192) tape = some 0 := by decide +kernel
theorem rankStep426 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f7000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f6000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 192) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
