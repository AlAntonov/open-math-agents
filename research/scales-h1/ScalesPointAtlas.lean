import ScalesPointArray
import ScalesVerifiedViews

namespace ScalesSearch.Orbit
open Fast

def pointAtlas (r p : Nat) := field (count r) (storedPoint r (p/16)).bits (p%16)

theorem atlas_views : ViewSound pointAtlas := by
  intro r p i bp bi h
  have chk : ∀ (s : Fin 2) (j : Fin 176),
      (storedPoint s.val j.val).owner = s.val ∧ (storedPoint s.val j.val).start = 16*j.val := by decide +kernel
  have address := chk r ⟨p/16,by omega⟩
  have data := (storedPoint r.val (p/16)).valid
  rw [address.1,address.2] at data
  simp only [pointAtlas,data,pointFields,field_bit (show p%16<16 by omega) bi,
    show 16*(p/16)+p%16=p by omega]
  exact fast_views r p i bp bi h

#print axioms atlas_views
end ScalesSearch.Orbit
