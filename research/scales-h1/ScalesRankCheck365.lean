import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x1b30a365301928d820428c4d4a91b8d812a00d1ab6225081d3b394142850ace5030a142c0940859b0534283661424a08912a4060e51f366e6800b299030b28183172811f440814d06b5a0506dc1ca3e0814d5e2a680041078f9a142850ace54e
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fefff0100000000000000000000) 1 88) tape = some 0 := by decide +kernel
theorem rankStep365 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0fefff0100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7ff985998bf19de0feffe0100000000000000000000 :=
  remove_sound (i := 88) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
