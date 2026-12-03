import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair0_64 : PairRow := by
  have h := Eq.refl (pairFields 0 64)
  conv at h => lhs; whnf
  exact ⟨0,64,_,h⟩
def pair0_65 : PairRow := by
  have h := Eq.refl (pairFields 0 65)
  conv at h => lhs; whnf
  exact ⟨0,65,_,h⟩
def pair0_66 : PairRow := by
  have h := Eq.refl (pairFields 0 66)
  conv at h => lhs; whnf
  exact ⟨0,66,_,h⟩
def pair0_67 : PairRow := by
  have h := Eq.refl (pairFields 0 67)
  conv at h => lhs; whnf
  exact ⟨0,67,_,h⟩
def pair0_68 : PairRow := by
  have h := Eq.refl (pairFields 0 68)
  conv at h => lhs; whnf
  exact ⟨0,68,_,h⟩
def pair0_69 : PairRow := by
  have h := Eq.refl (pairFields 0 69)
  conv at h => lhs; whnf
  exact ⟨0,69,_,h⟩
def pair0_70 : PairRow := by
  have h := Eq.refl (pairFields 0 70)
  conv at h => lhs; whnf
  exact ⟨0,70,_,h⟩
def pair0_71 : PairRow := by
  have h := Eq.refl (pairFields 0 71)
  conv at h => lhs; whnf
  exact ⟨0,71,_,h⟩
end ScalesSearch.Orbit
