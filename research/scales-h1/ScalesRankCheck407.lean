import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x78306481a5060e1a53a70ec303943834a74e9d02313831c3e1822694fdd1c39381260c3a52a9cfe54d
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9800000000000000000100000000000000000000) 1 155) tape = some 0 := by decide +kernel
theorem rankStep407 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9800000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9000000000000000000100000000000000000000 :=
  remove_sound (i := 155) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
