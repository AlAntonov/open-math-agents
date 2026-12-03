import ScalesEndpointTree
import ScalesSixteen

namespace ScalesSearch.Orbit
open Fast Move Finset

def board (s : Fin 16) : Fin 16 := Fin.ofNat 16 (field 4 boardIds s.val)
def columnId (b : Fin 16) (c : Fin 44) := field 12 columns[b.val]! c.val
def endpointLine (s : Fin 16) (v : Fin 8) :=
  let i := endpoint s.val v.val
  stateList v.val (numberT v.val i) (numberI v.val i)

def endpointPencils (s : Fin 16) :=
  ((List.finRange 8).flatMap (endpointLine s)).toFinset
def boardPencils (b : Fin 16) := ((List.finRange 44).map (columnId b)).toFinset

theorem endpoint_sets : ∀ s : Fin 16, endpointPencils s = boardPencils (board s) := by
  set_option maxRecDepth 150000 in decide +kernel

theorem endpoint_roster (s : Fin 16) (j : Nat) :
    (∃ v, j ∈ endpointLine s v) ↔ ∃ c, columnId (board s) c = j := by
  have eq := congrArg (fun a : Finset Nat => j ∈ a) (endpoint_sets s)
  simpa [endpointPencils,boardPencils,List.mem_flatMap,List.mem_map] using Iff.of_eq eq

def columnKind (c : Fin 44) := if c.val<12 then c.val else 12+(c.val-12)/4
def columnBits (b : Fin 16) (c : Fin 44) (n : Nat) : Nat :=
  Nat.rec 0 (fun t prev => prev ||| (if (insideMatrix b (Fin.ofNat 72 t)).testBit (16+c.val) then 2^t else 0)) n

theorem column_data : ∀ (b : Fin 16) (c : Fin 44), kindAt (columnId b c) = columnKind c ∧
    maskAt (columnId b c) = columnBits b c 72 := by
  set_option maxRecDepth 150000 in decide +kernel

#print axioms endpoint_roster
#print axioms column_data
end ScalesSearch.Orbit
