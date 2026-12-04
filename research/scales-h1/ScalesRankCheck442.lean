import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x3389ab9f869a183cd0ad82b79cd82b65cfc34d0c1e6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c0054881508200004000000800000000000000000000000000000000100000000000000000000) 1 261) tape = some 0 := by decide +kernel
theorem rankStep442 (prior : RanksSound 0x100220114100a0178310c0054881508200004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c0054881508000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 261) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
