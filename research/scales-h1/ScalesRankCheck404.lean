import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x3b74a142ce4e1834d7a19dbc9b003060d35f80073428c9c1c2ce6cf5b360addbce68d02ce66ce70668f5ebd6cd9b4a
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9858000000000000000100000000000000000000) 1 147) tape = some 0 := by decide +kernel
theorem rankStep404 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9858000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff9850000000000000000100000000000000000000 :=
  remove_sound (i := 147) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
