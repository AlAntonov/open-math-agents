import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x6
private theorem checked : readTree rankGraph 1 (restrict rankGraph (domainOf 0x1002200001000000000000000000000000004000000800000000000000000000000000000000100000000000000000000) 1 369) tape = some 0 := by decide +kernel
theorem rankStep467 (prior : RanksSound 0x1002200001000000000000000000000000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x1002000001000000000000000000000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 369) prior (deny_rank prior (by decide +kernel) rankGraph_valid 1 tape 0 checked)
end ScalesSearch.Orbit
