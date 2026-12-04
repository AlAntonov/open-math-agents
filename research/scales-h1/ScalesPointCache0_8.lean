import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_8 : PointWindow := by
  have h := Eq.refl (pointFields 0 128)
  conv at h => lhs; whnf
  exact ⟨0,128,_,h⟩
def point0_9 : PointWindow := by
  have h := Eq.refl (pointFields 0 144)
  conv at h => lhs; whnf
  exact ⟨0,144,_,h⟩
def point0_10 : PointWindow := by
  have h := Eq.refl (pointFields 0 160)
  conv at h => lhs; whnf
  exact ⟨0,160,_,h⟩
def point0_11 : PointWindow := by
  have h := Eq.refl (pointFields 0 176)
  conv at h => lhs; whnf
  exact ⟨0,176,_,h⟩
def point0_12 : PointWindow := by
  have h := Eq.refl (pointFields 0 192)
  conv at h => lhs; whnf
  exact ⟨0,192,_,h⟩
def point0_13 : PointWindow := by
  have h := Eq.refl (pointFields 0 208)
  conv at h => lhs; whnf
  exact ⟨0,208,_,h⟩
def point0_14 : PointWindow := by
  have h := Eq.refl (pointFields 0 224)
  conv at h => lhs; whnf
  exact ⟨0,224,_,h⟩
def point0_15 : PointWindow := by
  have h := Eq.refl (pointFields 0 240)
  conv at h => lhs; whnf
  exact ⟨0,240,_,h⟩
end ScalesSearch.Orbit
