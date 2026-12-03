import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x182857a15b3b781a6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a017831000000000000000004000000800000000000000000000000000000000100000000000000000000) 1 312) tape = some 0 := by decide +kernel
theorem rankStep454 (prior : RanksSound 0x100220114100a017831000000000000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a017830000000000000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 312) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
