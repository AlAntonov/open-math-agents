import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair1_32 : PairRow := by
  have h := Eq.refl (pairFields 1 32)
  conv at h => lhs; whnf
  exact ⟨1,32,_,h⟩
def pair1_33 : PairRow := by
  have h := Eq.refl (pairFields 1 33)
  conv at h => lhs; whnf
  exact ⟨1,33,_,h⟩
def pair1_34 : PairRow := by
  have h := Eq.refl (pairFields 1 34)
  conv at h => lhs; whnf
  exact ⟨1,34,_,h⟩
def pair1_35 : PairRow := by
  have h := Eq.refl (pairFields 1 35)
  conv at h => lhs; whnf
  exact ⟨1,35,_,h⟩
def pair1_36 : PairRow := by
  have h := Eq.refl (pairFields 1 36)
  conv at h => lhs; whnf
  exact ⟨1,36,_,h⟩
def pair1_37 : PairRow := by
  have h := Eq.refl (pairFields 1 37)
  conv at h => lhs; whnf
  exact ⟨1,37,_,h⟩
def pair1_38 : PairRow := by
  have h := Eq.refl (pairFields 1 38)
  conv at h => lhs; whnf
  exact ⟨1,38,_,h⟩
def pair1_39 : PairRow := by
  have h := Eq.refl (pairFields 1 39)
  conv at h => lhs; whnf
  exact ⟨1,39,_,h⟩
end ScalesSearch.Orbit
