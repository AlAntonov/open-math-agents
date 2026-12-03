import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_24 : PointWindow := by
  have h := Eq.refl (pointFields 0 384)
  conv at h => lhs; whnf
  exact ⟨0,384,_,h⟩
def point0_25 : PointWindow := by
  have h := Eq.refl (pointFields 0 400)
  conv at h => lhs; whnf
  exact ⟨0,400,_,h⟩
def point0_26 : PointWindow := by
  have h := Eq.refl (pointFields 0 416)
  conv at h => lhs; whnf
  exact ⟨0,416,_,h⟩
def point0_27 : PointWindow := by
  have h := Eq.refl (pointFields 0 432)
  conv at h => lhs; whnf
  exact ⟨0,432,_,h⟩
def point0_28 : PointWindow := by
  have h := Eq.refl (pointFields 0 448)
  conv at h => lhs; whnf
  exact ⟨0,448,_,h⟩
def point0_29 : PointWindow := by
  have h := Eq.refl (pointFields 0 464)
  conv at h => lhs; whnf
  exact ⟨0,464,_,h⟩
def point0_30 : PointWindow := by
  have h := Eq.refl (pointFields 0 480)
  conv at h => lhs; whnf
  exact ⟨0,480,_,h⟩
def point0_31 : PointWindow := by
  have h := Eq.refl (pointFields 0 496)
  conv at h => lhs; whnf
  exact ⟨0,496,_,h⟩
end ScalesSearch.Orbit
