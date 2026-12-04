import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_8 : PointWindow := by
  have h := Eq.refl (pointFields 1 128)
  conv at h => lhs; whnf
  exact ⟨1,128,_,h⟩
def point1_9 : PointWindow := by
  have h := Eq.refl (pointFields 1 144)
  conv at h => lhs; whnf
  exact ⟨1,144,_,h⟩
def point1_10 : PointWindow := by
  have h := Eq.refl (pointFields 1 160)
  conv at h => lhs; whnf
  exact ⟨1,160,_,h⟩
def point1_11 : PointWindow := by
  have h := Eq.refl (pointFields 1 176)
  conv at h => lhs; whnf
  exact ⟨1,176,_,h⟩
def point1_12 : PointWindow := by
  have h := Eq.refl (pointFields 1 192)
  conv at h => lhs; whnf
  exact ⟨1,192,_,h⟩
def point1_13 : PointWindow := by
  have h := Eq.refl (pointFields 1 208)
  conv at h => lhs; whnf
  exact ⟨1,208,_,h⟩
def point1_14 : PointWindow := by
  have h := Eq.refl (pointFields 1 224)
  conv at h => lhs; whnf
  exact ⟨1,224,_,h⟩
def point1_15 : PointWindow := by
  have h := Eq.refl (pointFields 1 240)
  conv at h => lhs; whnf
  exact ⟨1,240,_,h⟩
end ScalesSearch.Orbit
