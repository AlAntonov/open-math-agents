import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair1_0 : PairRow := by
  have h := Eq.refl (pairFields 1 0)
  conv at h => lhs; whnf
  exact ⟨1,0,_,h⟩
def pair1_1 : PairRow := by
  have h := Eq.refl (pairFields 1 1)
  conv at h => lhs; whnf
  exact ⟨1,1,_,h⟩
def pair1_2 : PairRow := by
  have h := Eq.refl (pairFields 1 2)
  conv at h => lhs; whnf
  exact ⟨1,2,_,h⟩
def pair1_3 : PairRow := by
  have h := Eq.refl (pairFields 1 3)
  conv at h => lhs; whnf
  exact ⟨1,3,_,h⟩
def pair1_4 : PairRow := by
  have h := Eq.refl (pairFields 1 4)
  conv at h => lhs; whnf
  exact ⟨1,4,_,h⟩
def pair1_5 : PairRow := by
  have h := Eq.refl (pairFields 1 5)
  conv at h => lhs; whnf
  exact ⟨1,5,_,h⟩
def pair1_6 : PairRow := by
  have h := Eq.refl (pairFields 1 6)
  conv at h => lhs; whnf
  exact ⟨1,6,_,h⟩
def pair1_7 : PairRow := by
  have h := Eq.refl (pairFields 1 7)
  conv at h => lhs; whnf
  exact ⟨1,7,_,h⟩
end ScalesSearch.Orbit
