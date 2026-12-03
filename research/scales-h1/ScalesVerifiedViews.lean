import ScalesFastPoints
import ScalesWitnessMembers
import ScalesWitnessRows
import ScalesRowIdentity
import ScalesOrbitEdges

namespace ScalesSearch.Orbit

theorem fast_views : ViewSound fastPoint := by
  intro r p i bp bi h
  exact fastPoint_sound bp bi rows_injective (member_correct r) (row_correct r) h

#print axioms fast_views
end ScalesSearch.Orbit
