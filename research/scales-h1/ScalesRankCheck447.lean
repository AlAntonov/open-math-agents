import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1433d6d001c09cd83254b39b4a
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c0054880000000004000000800000000000000000000000000000000100000000000000000000) 1 283) tape = some 0 := by decide +kernel
theorem rankStep447 (prior : RanksSound 0x100220114100a0178310c0054880000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c0054800000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 283) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
