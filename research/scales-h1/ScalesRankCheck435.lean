import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0xb28c183e0814d6414685941003394c810b9ac8ece
private theorem checked : readTree rankGraph 3 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d010000800000000000000000000000000000000100000000000000000000) 1 232) tape = some 0 := by decide +kernel
theorem rankStep435 (prior : RanksSound 0x100220114100a0178310c005488150838220d010000800000000000000000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d000000800000000000000000000000000000000100000000000000000000 :=
  remove_sound (i := 232) prior (deny_rank prior (by decide +kernel) rankGraph_valid 3 tape 0 checked)
end ScalesSearch.Orbit
