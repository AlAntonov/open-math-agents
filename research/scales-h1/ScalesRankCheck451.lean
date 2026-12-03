import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x3c9a183067af5b055b382ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c0040000000000004000000800000000000000000000000000000000100000000000000000000) 1 294) tape = some 0 := by decide +kernel
theorem rankStep451 (prior : RanksSound 0x100220114100a0178310c0040000000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c0000000000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 294) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
