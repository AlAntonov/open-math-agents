import ScalesMemberData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem witnesses0_160 : Move.allNat 16 (fun j => slotAgreement 0 (160+j)) = true := by decide +kernel
#print axioms witnesses0_160
end ScalesSearch.Orbit
