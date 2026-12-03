import ScalesOrbitMembers
import ScalesCliqueSearch
import ScalesMoveRead

/-! Bounded checks on the vertical index of the representative choices. -/
namespace ScalesSearch.Orbit
open Fast Move

def checkMember (r j : Nat) := Domains.allBits
  (fun i => (rep r i).ids.contains (expandId r j)) (count r) (members r j)

def checkRow (r k : Nat) := Domains.allBits
  (fun j => (rowsOf (expandId r j)).testBit k) 422 (lineRow r k)

theorem of_span {p : Nat → Bool} {start len i : Nat}
    (checks : allNat len (fun t => p (start+t)) = true)
    (lo : start ≤ i) (hi : i < start+len) : p i = true := by
  have h := allNat_read checks (show i-start < len by omega)
  rwa [show start + (i-start) = i by omega] at h
end ScalesSearch.Orbit
