import ScalesEndpointTree
import ScalesEndRows

namespace ScalesSearch.Orbit
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem checkedEndgame : endTree (graphOfSlices (sparseRead endLookup)) 9 finalDomain finalTrace = some 0 := by
  decide +kernel
#print axioms checkedEndgame
end ScalesSearch.Orbit
