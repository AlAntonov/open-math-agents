import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x2b60c383060c1834d6ef5b245c1e6867001c4d0cb83060ce1c00701a6b656142850a1670506183065d3432b0c1a6850a15b36763a6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7fe0000000000000000000100000000000000000000) 1 161) tape = some 0 := by decide +kernel
theorem rankStep411 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7fe0000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7fc0000000000000000000100000000000000000000 :=
  remove_sound (i := 161) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
