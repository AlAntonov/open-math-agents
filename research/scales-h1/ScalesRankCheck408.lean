import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x2b3160e683080e686089c24d0c19fc6080e6b04a1d84e6cd9a3c7e1834d0ad93060c181cd0c183039a983039aeddbf9a993060c39e4d0c19e3c0935706761a6ca
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9000000000000000000100000000000000000000) 1 156) tape = some 0 := by decide +kernel
theorem rankStep408 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff8000000000000000000100000000000000000000 :=
  remove_sound (i := 156) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
