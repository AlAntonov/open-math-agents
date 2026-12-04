import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x40c925260d29d3a3c78f02040c58b9539c3c9419d8694e8f1e181064a9c1970694e9d1e380814e74e8f4d
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f7400000000000000000000000000100000000000000000000) 1 190) tape = some 0 := by decide +kernel
theorem rankStep425 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f7400000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f7000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 190) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
