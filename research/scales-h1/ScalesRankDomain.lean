import ScalesCoordinateGraph

namespace ScalesSearch.Orbit
open Domains
def domainOf (ranks : Nat) (v : Vertex) :=
  bif Nat.beq (sourceOf v.val) 1 then glue (domainSize v.val) (fun _ => ranks)
  else Nat.sub (Nat.shiftLeft 1 (4*domainSize v.val)) 1
end ScalesSearch.Orbit
