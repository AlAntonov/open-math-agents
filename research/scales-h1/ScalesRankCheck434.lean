import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x81824a5c1824a56ae50a9ce9d1e31381ae061a54d
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d010800800000000000000000000000000000000100000000000000000000) 1 227) tape = some 0 := by decide +kernel
theorem rankStep434 (prior : RanksSound 0x100220114100a0178310c005488150838220d010800800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d010000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 227) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
