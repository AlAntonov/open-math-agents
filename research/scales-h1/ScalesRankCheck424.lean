import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xb00e4d64ad5cd0808c4d0a1594e
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f7440000000000000000000000000100000000000000000000) 1 186) tape = some 0 := by decide +kernel
theorem rankStep424 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f7440000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f7400000000000000000000000000100000000000000000000 :=
  remove_sound (i := 186) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
