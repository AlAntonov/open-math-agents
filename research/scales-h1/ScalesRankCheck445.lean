import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x2601428204742ce
private theorem checked : readTree rankGraph 2 (restrict rankGraph (domainOf 0x100220114100a0178310c0054881400000004000000800000000000000000000000000000000100000000000000000000) 1 274) tape = some 0 := by decide +kernel
theorem rankStep445 (prior : RanksSound 0x100220114100a0178310c0054881400000004000000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c0054881000000004000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 274) prior (deny_rank prior (by decide +kernel) rankGraph_valid 2 tape 0 checked)
end ScalesSearch.Orbit
