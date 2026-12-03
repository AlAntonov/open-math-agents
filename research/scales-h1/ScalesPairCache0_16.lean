import ScalesPairFields
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def pair0_16 : PairRow := by
  have h := Eq.refl (pairFields 0 16)
  conv at h => lhs; whnf
  exact ⟨0,16,_,h⟩
def pair0_17 : PairRow := by
  have h := Eq.refl (pairFields 0 17)
  conv at h => lhs; whnf
  exact ⟨0,17,_,h⟩
def pair0_18 : PairRow := by
  have h := Eq.refl (pairFields 0 18)
  conv at h => lhs; whnf
  exact ⟨0,18,_,h⟩
def pair0_19 : PairRow := by
  have h := Eq.refl (pairFields 0 19)
  conv at h => lhs; whnf
  exact ⟨0,19,_,h⟩
def pair0_20 : PairRow := by
  have h := Eq.refl (pairFields 0 20)
  conv at h => lhs; whnf
  exact ⟨0,20,_,h⟩
def pair0_21 : PairRow := by
  have h := Eq.refl (pairFields 0 21)
  conv at h => lhs; whnf
  exact ⟨0,21,_,h⟩
def pair0_22 : PairRow := by
  have h := Eq.refl (pairFields 0 22)
  conv at h => lhs; whnf
  exact ⟨0,22,_,h⟩
def pair0_23 : PairRow := by
  have h := Eq.refl (pairFields 0 23)
  conv at h => lhs; whnf
  exact ⟨0,23,_,h⟩
end ScalesSearch.Orbit
