import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x3065ce25000e19704941878408181ca7418300001e73b56125400c1834a0c3c3ca04e8f000e19704947cf380cee54d
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff8000000000000000000100000000000000000000) 1 159) tape = some 0 := by decide +kernel
theorem rankStep409 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff8000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff0000000000000000000100000000000000000000 :=
  remove_sound (i := 159) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
