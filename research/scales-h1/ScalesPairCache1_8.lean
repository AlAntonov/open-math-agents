import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair1_8 : PairRow := by
  have h := Eq.refl (pairFields 1 8)
  conv at h => lhs; whnf
  exact ⟨1,8,_,h⟩
def pair1_9 : PairRow := by
  have h := Eq.refl (pairFields 1 9)
  conv at h => lhs; whnf
  exact ⟨1,9,_,h⟩
def pair1_10 : PairRow := by
  have h := Eq.refl (pairFields 1 10)
  conv at h => lhs; whnf
  exact ⟨1,10,_,h⟩
def pair1_11 : PairRow := by
  have h := Eq.refl (pairFields 1 11)
  conv at h => lhs; whnf
  exact ⟨1,11,_,h⟩
def pair1_12 : PairRow := by
  have h := Eq.refl (pairFields 1 12)
  conv at h => lhs; whnf
  exact ⟨1,12,_,h⟩
def pair1_13 : PairRow := by
  have h := Eq.refl (pairFields 1 13)
  conv at h => lhs; whnf
  exact ⟨1,13,_,h⟩
def pair1_14 : PairRow := by
  have h := Eq.refl (pairFields 1 14)
  conv at h => lhs; whnf
  exact ⟨1,14,_,h⟩
def pair1_15 : PairRow := by
  have h := Eq.refl (pairFields 1 15)
  conv at h => lhs; whnf
  exact ⟨1,15,_,h⟩
end ScalesSearch.Orbit
