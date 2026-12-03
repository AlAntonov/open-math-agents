import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x2b79414102046e6c3366cfcd002a6b06e142b094c994e
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d010880800080000000000000000000000000000100000000000000000000) 1 199) tape = some 0 := by decide +kernel
theorem rankStep432 (prior : RanksSound 0x100220114100a0178310c005488150838220d010880800080000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d010880800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 199) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
