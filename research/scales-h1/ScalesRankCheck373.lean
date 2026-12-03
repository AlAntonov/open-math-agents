import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x78f873938306701a50a0408e420539f8686027061eba506702c3069419e0694fcf064d28f1e8c19c3b77283389400f829c1cf820e1c14e4e19fbb07280061928f020c19e06940033894082409c701029c79fbf79281a70d28f060cee54d
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fef000100000000000000000000) 1 96) tape = some 0 := by decide +kernel
theorem rankStep373 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fef000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fee000100000000000000000000 :=
  remove_sound (i := 96) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
