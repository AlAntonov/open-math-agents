import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair0_32 : PairRow := by
  have h := Eq.refl (pairFields 0 32)
  conv at h => lhs; whnf
  exact ⟨0,32,_,h⟩
def pair0_33 : PairRow := by
  have h := Eq.refl (pairFields 0 33)
  conv at h => lhs; whnf
  exact ⟨0,33,_,h⟩
def pair0_34 : PairRow := by
  have h := Eq.refl (pairFields 0 34)
  conv at h => lhs; whnf
  exact ⟨0,34,_,h⟩
def pair0_35 : PairRow := by
  have h := Eq.refl (pairFields 0 35)
  conv at h => lhs; whnf
  exact ⟨0,35,_,h⟩
def pair0_36 : PairRow := by
  have h := Eq.refl (pairFields 0 36)
  conv at h => lhs; whnf
  exact ⟨0,36,_,h⟩
def pair0_37 : PairRow := by
  have h := Eq.refl (pairFields 0 37)
  conv at h => lhs; whnf
  exact ⟨0,37,_,h⟩
def pair0_38 : PairRow := by
  have h := Eq.refl (pairFields 0 38)
  conv at h => lhs; whnf
  exact ⟨0,38,_,h⟩
def pair0_39 : PairRow := by
  have h := Eq.refl (pairFields 0 39)
  conv at h => lhs; whnf
  exact ⟨0,39,_,h⟩
end ScalesSearch.Orbit
