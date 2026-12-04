import ScalesEndpointIds
import ScalesClassify
import ScalesStoredPencils

namespace ScalesSearch.Orbit
open Fast

theorem board_columns (b : Fin 16) (c : Fin 44) : atIndex (columnId b c) = listedRoster b c := by
  have raw := column_data b c
  have eq (n : Nat) : columnBits b c n =
      encodeBits n (fun t => (insideMatrix b (Fin.ofNat 72 t)).testBit (16+c.val)) := by
    induction n with
    | zero => rfl
    | succ n ih => change (columnBits b c n ||| _) = (encodeBits n _ ||| _); rw [ih]
  unfold atIndex listedRoster
  rw [raw.1,raw.2,eq]
  congr 1
  apply Fin.ext
  split <;> simp_all [columnKind,Fin.ofNat] <;> omega

#print axioms board_columns
end ScalesSearch.Orbit
