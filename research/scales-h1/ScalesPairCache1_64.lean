import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair1_64 : PairRow := by
  have h := Eq.refl (pairFields 1 64)
  conv at h => lhs; whnf
  exact ⟨1,64,_,h⟩
def pair1_65 : PairRow := by
  have h := Eq.refl (pairFields 1 65)
  conv at h => lhs; whnf
  exact ⟨1,65,_,h⟩
def pair1_66 : PairRow := by
  have h := Eq.refl (pairFields 1 66)
  conv at h => lhs; whnf
  exact ⟨1,66,_,h⟩
def pair1_67 : PairRow := by
  have h := Eq.refl (pairFields 1 67)
  conv at h => lhs; whnf
  exact ⟨1,67,_,h⟩
def pair1_68 : PairRow := by
  have h := Eq.refl (pairFields 1 68)
  conv at h => lhs; whnf
  exact ⟨1,68,_,h⟩
def pair1_69 : PairRow := by
  have h := Eq.refl (pairFields 1 69)
  conv at h => lhs; whnf
  exact ⟨1,69,_,h⟩
def pair1_70 : PairRow := by
  have h := Eq.refl (pairFields 1 70)
  conv at h => lhs; whnf
  exact ⟨1,70,_,h⟩
def pair1_71 : PairRow := by
  have h := Eq.refl (pairFields 1 71)
  conv at h => lhs; whnf
  exact ⟨1,71,_,h⟩
end ScalesSearch.Orbit
