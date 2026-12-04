import ScalesRankGraph
namespace ScalesSearch.Orbit
open Domains
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private def tape := 0x6cd183707382060c1c34d0c1832f0939e3c9af5e8078e26bb080dc3c0c0c1cd6c967056f39f80081a6861c183069a9120708fe6b608f00030735eca
private theorem checked : readTree rankGraph 4 (restrict rankGraph (domainOf 0x100220114100a0178310c005488150838220d0108808000f74400b7f00000000000000000000100000000000000000000) 1 164) tape = some 0 := by decide +kernel
theorem rankStep414 (prior : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7f00000000000000000000100000000000000000000) : RanksSound 0x100220114100a0178310c005488150838220d0108808000f74400b7e00000000000000000000100000000000000000000 :=
  remove_sound (i := 164) prior (deny_rank prior (by decide +kernel) rankGraph_valid 4 tape 0 checked)
end ScalesSearch.Orbit
