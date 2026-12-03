import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair0_0 : PairRow := by
  have h := Eq.refl (pairFields 0 0)
  conv at h => lhs; whnf
  exact ⟨0,0,_,h⟩
def pair0_1 : PairRow := by
  have h := Eq.refl (pairFields 0 1)
  conv at h => lhs; whnf
  exact ⟨0,1,_,h⟩
def pair0_2 : PairRow := by
  have h := Eq.refl (pairFields 0 2)
  conv at h => lhs; whnf
  exact ⟨0,2,_,h⟩
def pair0_3 : PairRow := by
  have h := Eq.refl (pairFields 0 3)
  conv at h => lhs; whnf
  exact ⟨0,3,_,h⟩
def pair0_4 : PairRow := by
  have h := Eq.refl (pairFields 0 4)
  conv at h => lhs; whnf
  exact ⟨0,4,_,h⟩
def pair0_5 : PairRow := by
  have h := Eq.refl (pairFields 0 5)
  conv at h => lhs; whnf
  exact ⟨0,5,_,h⟩
def pair0_6 : PairRow := by
  have h := Eq.refl (pairFields 0 6)
  conv at h => lhs; whnf
  exact ⟨0,6,_,h⟩
def pair0_7 : PairRow := by
  have h := Eq.refl (pairFields 0 7)
  conv at h => lhs; whnf
  exact ⟨0,7,_,h⟩
end ScalesSearch.Orbit
