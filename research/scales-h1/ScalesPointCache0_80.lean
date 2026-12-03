import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_80 : PointWindow := by
  have h := Eq.refl (pointFields 0 1280)
  conv at h => lhs; whnf
  exact ⟨0,1280,_,h⟩
def point0_81 : PointWindow := by
  have h := Eq.refl (pointFields 0 1296)
  conv at h => lhs; whnf
  exact ⟨0,1296,_,h⟩
def point0_82 : PointWindow := by
  have h := Eq.refl (pointFields 0 1312)
  conv at h => lhs; whnf
  exact ⟨0,1312,_,h⟩
def point0_83 : PointWindow := by
  have h := Eq.refl (pointFields 0 1328)
  conv at h => lhs; whnf
  exact ⟨0,1328,_,h⟩
def point0_84 : PointWindow := by
  have h := Eq.refl (pointFields 0 1344)
  conv at h => lhs; whnf
  exact ⟨0,1344,_,h⟩
def point0_85 : PointWindow := by
  have h := Eq.refl (pointFields 0 1360)
  conv at h => lhs; whnf
  exact ⟨0,1360,_,h⟩
def point0_86 : PointWindow := by
  have h := Eq.refl (pointFields 0 1376)
  conv at h => lhs; whnf
  exact ⟨0,1376,_,h⟩
def point0_87 : PointWindow := by
  have h := Eq.refl (pointFields 0 1392)
  conv at h => lhs; whnf
  exact ⟨0,1392,_,h⟩
end ScalesSearch.Orbit
