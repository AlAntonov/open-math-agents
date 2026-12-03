import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair1_24 : PairRow := by
  have h := Eq.refl (pairFields 1 24)
  conv at h => lhs; whnf
  exact ⟨1,24,_,h⟩
def pair1_25 : PairRow := by
  have h := Eq.refl (pairFields 1 25)
  conv at h => lhs; whnf
  exact ⟨1,25,_,h⟩
def pair1_26 : PairRow := by
  have h := Eq.refl (pairFields 1 26)
  conv at h => lhs; whnf
  exact ⟨1,26,_,h⟩
def pair1_27 : PairRow := by
  have h := Eq.refl (pairFields 1 27)
  conv at h => lhs; whnf
  exact ⟨1,27,_,h⟩
def pair1_28 : PairRow := by
  have h := Eq.refl (pairFields 1 28)
  conv at h => lhs; whnf
  exact ⟨1,28,_,h⟩
def pair1_29 : PairRow := by
  have h := Eq.refl (pairFields 1 29)
  conv at h => lhs; whnf
  exact ⟨1,29,_,h⟩
def pair1_30 : PairRow := by
  have h := Eq.refl (pairFields 1 30)
  conv at h => lhs; whnf
  exact ⟨1,30,_,h⟩
def pair1_31 : PairRow := by
  have h := Eq.refl (pairFields 1 31)
  conv at h => lhs; whnf
  exact ⟨1,31,_,h⟩
end ScalesSearch.Orbit
