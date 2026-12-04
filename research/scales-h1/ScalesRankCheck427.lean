import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x193944e3c79d060c1a1a49ce8e029ce9d02360a74d
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f6000000000000000000000000000100000000000000000000) 1 193) tape = some 0 := by decide +kernel
theorem rankStep427 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f6000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f4000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 193) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
