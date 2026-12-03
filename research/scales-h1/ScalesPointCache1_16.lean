import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_16 : PointWindow := by
  have h := Eq.refl (pointFields 1 256)
  conv at h => lhs; whnf
  exact ⟨1,256,_,h⟩
def point1_17 : PointWindow := by
  have h := Eq.refl (pointFields 1 272)
  conv at h => lhs; whnf
  exact ⟨1,272,_,h⟩
def point1_18 : PointWindow := by
  have h := Eq.refl (pointFields 1 288)
  conv at h => lhs; whnf
  exact ⟨1,288,_,h⟩
def point1_19 : PointWindow := by
  have h := Eq.refl (pointFields 1 304)
  conv at h => lhs; whnf
  exact ⟨1,304,_,h⟩
def point1_20 : PointWindow := by
  have h := Eq.refl (pointFields 1 320)
  conv at h => lhs; whnf
  exact ⟨1,320,_,h⟩
def point1_21 : PointWindow := by
  have h := Eq.refl (pointFields 1 336)
  conv at h => lhs; whnf
  exact ⟨1,336,_,h⟩
def point1_22 : PointWindow := by
  have h := Eq.refl (pointFields 1 352)
  conv at h => lhs; whnf
  exact ⟨1,352,_,h⟩
def point1_23 : PointWindow := by
  have h := Eq.refl (pointFields 1 368)
  conv at h => lhs; whnf
  exact ⟨1,368,_,h⟩
end ScalesSearch.Orbit
