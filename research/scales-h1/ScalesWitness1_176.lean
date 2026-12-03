import ScalesMemberData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem witnesses1_176 : Move.allNat 16 (fun j => slotAgreement 1 (176+j)) = true := by decide +kernel
#print axioms witnesses1_176
end ScalesSearch.Orbit
