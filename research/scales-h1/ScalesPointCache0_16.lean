import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_16 : PointWindow := by
  have h := Eq.refl (pointFields 0 256)
  conv at h => lhs; whnf
  exact ⟨0,256,_,h⟩
def point0_17 : PointWindow := by
  have h := Eq.refl (pointFields 0 272)
  conv at h => lhs; whnf
  exact ⟨0,272,_,h⟩
def point0_18 : PointWindow := by
  have h := Eq.refl (pointFields 0 288)
  conv at h => lhs; whnf
  exact ⟨0,288,_,h⟩
def point0_19 : PointWindow := by
  have h := Eq.refl (pointFields 0 304)
  conv at h => lhs; whnf
  exact ⟨0,304,_,h⟩
def point0_20 : PointWindow := by
  have h := Eq.refl (pointFields 0 320)
  conv at h => lhs; whnf
  exact ⟨0,320,_,h⟩
def point0_21 : PointWindow := by
  have h := Eq.refl (pointFields 0 336)
  conv at h => lhs; whnf
  exact ⟨0,336,_,h⟩
def point0_22 : PointWindow := by
  have h := Eq.refl (pointFields 0 352)
  conv at h => lhs; whnf
  exact ⟨0,352,_,h⟩
def point0_23 : PointWindow := by
  have h := Eq.refl (pointFields 0 368)
  conv at h => lhs; whnf
  exact ⟨0,368,_,h⟩
end ScalesSearch.Orbit
