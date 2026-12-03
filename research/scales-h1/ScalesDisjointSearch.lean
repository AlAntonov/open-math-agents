import ScalesBucketData

/-! Enumerate disjoint pencil sets by intersecting their available-index masks. -/

namespace ScalesSearch.Fast

def touching (v shape : Nat) : Nat :=
  (setBits shape).foldr (fun k acc => Nat.lor (rawBucket v k) acc) 0

def removeTouching (v available shape : Nat) :=
  Nat.xor available (Nat.land available (touching v shape))

def disjointSearch (v fuel : Nat) : Nat → Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat)
    (fun left _ => bif Nat.beq left 0 then [0] else [])
    (fun _ next left available => bif Nat.beq left 0 then [0] else
      (setBits (Nat.land available (rawBucket v left.log2))).flatMap fun slot =>
        let j := expandId v slot
        let shape := shapeAt j
        bif Nat.beq (Nat.land shape left) shape then
          (next (Nat.xor left shape) (removeTouching v available shape)).map
            (fun tail => Nat.add (Nat.shiftLeft 1 j) tail)
        else []) fuel

def initialAvailable (v left : Nat) :=
  removeTouching v (Nat.sub (Nat.shiftLeft 1 422) 1) (Nat.xor (rootMask v) left)

end ScalesSearch.Fast
