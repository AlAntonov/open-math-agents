import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xc185ce0c1a68679342ca
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x1002201141000000000000000000000000004000000800000000000000000000000000000000100000000000000000000) 1 354) tape = some 0 := by decide +kernel
theorem rankStep464 (prior : RanksSound 0x1002201141000000000000000000000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x1002201101000000000000000000000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 354) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
