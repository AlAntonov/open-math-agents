import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x142856f3904e7a1c2ce6139ea476ee6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c0000000000000004000000800000000000000000000000000000000100000000000000000000) 1 306) tape = some 0 := by decide +kernel
theorem rankStep452 (prior : RanksSound 0x100220114100a0178310c0000000000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a017831080000000000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 306) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
