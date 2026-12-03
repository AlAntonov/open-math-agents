import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair1_16 : PairRow := by
  have h := Eq.refl (pairFields 1 16)
  conv at h => lhs; whnf
  exact ⟨1,16,_,h⟩
def pair1_17 : PairRow := by
  have h := Eq.refl (pairFields 1 17)
  conv at h => lhs; whnf
  exact ⟨1,17,_,h⟩
def pair1_18 : PairRow := by
  have h := Eq.refl (pairFields 1 18)
  conv at h => lhs; whnf
  exact ⟨1,18,_,h⟩
def pair1_19 : PairRow := by
  have h := Eq.refl (pairFields 1 19)
  conv at h => lhs; whnf
  exact ⟨1,19,_,h⟩
def pair1_20 : PairRow := by
  have h := Eq.refl (pairFields 1 20)
  conv at h => lhs; whnf
  exact ⟨1,20,_,h⟩
def pair1_21 : PairRow := by
  have h := Eq.refl (pairFields 1 21)
  conv at h => lhs; whnf
  exact ⟨1,21,_,h⟩
def pair1_22 : PairRow := by
  have h := Eq.refl (pairFields 1 22)
  conv at h => lhs; whnf
  exact ⟨1,22,_,h⟩
def pair1_23 : PairRow := by
  have h := Eq.refl (pairFields 1 23)
  conv at h => lhs; whnf
  exact ⟨1,23,_,h⟩
end ScalesSearch.Orbit
