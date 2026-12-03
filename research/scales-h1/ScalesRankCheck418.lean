import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x14005000c1a4489c1cd9cd9b050a158046139e3f7e0e6850a140030a0e6040a15bce0af52434ef26bd7a1833f9a15b3d06fe6ca
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7000000000000000000000100000000000000000000) 1 168) tape = some 0 := by decide +kernel
theorem rankStep418 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b6000000000000000000000100000000000000000000 :=
  remove_sound (i := 168) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
