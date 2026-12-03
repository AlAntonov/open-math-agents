import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_24 : PointWindow := by
  have h := Eq.refl (pointFields 1 384)
  conv at h => lhs; whnf
  exact ⟨1,384,_,h⟩
def point1_25 : PointWindow := by
  have h := Eq.refl (pointFields 1 400)
  conv at h => lhs; whnf
  exact ⟨1,400,_,h⟩
def point1_26 : PointWindow := by
  have h := Eq.refl (pointFields 1 416)
  conv at h => lhs; whnf
  exact ⟨1,416,_,h⟩
def point1_27 : PointWindow := by
  have h := Eq.refl (pointFields 1 432)
  conv at h => lhs; whnf
  exact ⟨1,432,_,h⟩
def point1_28 : PointWindow := by
  have h := Eq.refl (pointFields 1 448)
  conv at h => lhs; whnf
  exact ⟨1,448,_,h⟩
def point1_29 : PointWindow := by
  have h := Eq.refl (pointFields 1 464)
  conv at h => lhs; whnf
  exact ⟨1,464,_,h⟩
def point1_30 : PointWindow := by
  have h := Eq.refl (pointFields 1 480)
  conv at h => lhs; whnf
  exact ⟨1,480,_,h⟩
def point1_31 : PointWindow := by
  have h := Eq.refl (pointFields 1 496)
  conv at h => lhs; whnf
  exact ⟨1,496,_,h⟩
end ScalesSearch.Orbit
