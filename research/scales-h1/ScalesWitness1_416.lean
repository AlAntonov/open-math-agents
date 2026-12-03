import ScalesMemberData
namespace ScalesSearch.Orbit
set_option maxHeartbeats 0
set_option maxRecDepth 150000
theorem witnesses1_416 : Move.allNat 6 (fun j => slotAgreement 1 (416+j)) = true := by decide +kernel
#print axioms witnesses1_416
end ScalesSearch.Orbit
