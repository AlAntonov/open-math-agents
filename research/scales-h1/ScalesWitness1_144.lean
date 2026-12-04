import ScalesMemberData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem witnesses1_144 : Move.allNat 16 (fun j => slotAgreement 1 (144+j)) = true := by decide +kernel
#print axioms witnesses1_144
end ScalesSearch.Orbit
