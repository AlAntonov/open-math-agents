import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x5641410564742b20ade50264bc183001004b947011d3608dcd64742ce
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859980000000000000100000000000000000000) 1 139) tape = some 0 := by decide +kernel
theorem rankStep400 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859980000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9859900000000000000100000000000000000000 :=
  remove_sound (i := 139) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
