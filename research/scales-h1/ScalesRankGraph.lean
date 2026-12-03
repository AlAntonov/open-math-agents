import ScalesRegions470
import ScalesSliceClique
import ScalesRankInduction
namespace ScalesSearch.Orbit
open Domains Fast
def rankGraph := graphOfSlices (regionRead regionLookup470)
theorem rankGraph_valid {T : FrameTuple} (c : Coordinates T) : Clique rankGraph c.tuple :=
  c.sliceClique (region_sound regionLookup470)
end ScalesSearch.Orbit
