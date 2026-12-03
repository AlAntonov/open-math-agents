import ScalesPairArray

namespace ScalesSearch.Orbit
def fastPoint (r p : Nat) := pairAllowed (cell storedPair r) r p
def pointFields (r first : Nat) := maskFields (fastPoint r) (count r) 16 first

structure PointWindow where
  owner : Nat
  start : Nat
  bits : Nat
  valid : bits = pointFields owner start

theorem fastPoint_sound {r : Fin 2} {p i : Nat} (bp : p<2806) (bi : i<count r.val)
    (rowInj : ∀ a b, a<2806 → b<2806 → rowsOf a=rowsOf b → a=b)
    (member : ValidMembers r.val) (row : ValidRows r.val)
    (compatible : ∀ q ∈ (rep r.val i).ids, MayShare (rowsOf p) (rowsOf q)) :
    (fastPoint r.val p).testBit i = true := by
  have addresses : ∀ (s : Fin 2) (u : Fin 80), (storedPair s.val u.val).owner = s.val ∧
      (storedPair s.val u.val).source = u.val := by decide +kernel
  exact pairAllowed_sound bp bi _ (fun _ _ => cell_hit storedPair (addresses r) bi) rowInj member row compatible
end ScalesSearch.Orbit
