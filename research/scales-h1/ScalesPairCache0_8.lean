import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair0_8 : PairRow := by
  have h := Eq.refl (pairFields 0 8)
  conv at h => lhs; whnf
  exact ⟨0,8,_,h⟩
def pair0_9 : PairRow := by
  have h := Eq.refl (pairFields 0 9)
  conv at h => lhs; whnf
  exact ⟨0,9,_,h⟩
def pair0_10 : PairRow := by
  have h := Eq.refl (pairFields 0 10)
  conv at h => lhs; whnf
  exact ⟨0,10,_,h⟩
def pair0_11 : PairRow := by
  have h := Eq.refl (pairFields 0 11)
  conv at h => lhs; whnf
  exact ⟨0,11,_,h⟩
def pair0_12 : PairRow := by
  have h := Eq.refl (pairFields 0 12)
  conv at h => lhs; whnf
  exact ⟨0,12,_,h⟩
def pair0_13 : PairRow := by
  have h := Eq.refl (pairFields 0 13)
  conv at h => lhs; whnf
  exact ⟨0,13,_,h⟩
def pair0_14 : PairRow := by
  have h := Eq.refl (pairFields 0 14)
  conv at h => lhs; whnf
  exact ⟨0,14,_,h⟩
def pair0_15 : PairRow := by
  have h := Eq.refl (pairFields 0 15)
  conv at h => lhs; whnf
  exact ⟨0,15,_,h⟩
end ScalesSearch.Orbit
