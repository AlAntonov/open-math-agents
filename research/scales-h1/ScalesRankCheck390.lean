import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x3071c1e52b0d29d3a74081030008100013272694e8338701824808fdfbf941943b5f29fba0618706940204e0c1134a4c9a51e74e9d060c1253a002a74d
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19000000000100000000000000000000) 1 120) tape = some 0 := by decide +kernel
theorem rankStep390 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf18000000000100000000000000000000 :=
  remove_sound (i := 120) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
