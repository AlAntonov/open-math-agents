import ScalesEndpointExcluded
import ScalesEndgameCheck
import ScalesSliceClique
import ScalesRankReduction

namespace ScalesSearch.Orbit
open Fast Domains CaseFour.Scales

theorem catalog_of_final_ranks (remaining : RanksSound finalRanks) : Goal := by
  apply catalog_of_no_rows
  intro G
  let c := coordinates (toFrameTuple G)
  have cl := c.sliceClique (read:=sparseRead endLookup)
    (fun _ _ _ _ _ hj hit => sparse_hit endLookup hj hit)
  have agree (v : Vertex) : domainOf finalRanks v = finalDomain v := by
    fin_cases v <;> rfl
  have alive : Live finalDomain c.tuple := fun v => agree v ▸ (domain_live remaining c v)
  obtain ⟨s,h⟩ := endTree_covers cl 9 alive checkedEndgame
  exact endpoint_impossible G c s h

#print axioms catalog_of_final_ranks
end ScalesSearch.Orbit
