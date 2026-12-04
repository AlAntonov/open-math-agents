import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_80 : PointWindow := by
  have h := Eq.refl (pointFields 1 1280)
  conv at h => lhs; whnf
  exact ⟨1,1280,_,h⟩
def point1_81 : PointWindow := by
  have h := Eq.refl (pointFields 1 1296)
  conv at h => lhs; whnf
  exact ⟨1,1296,_,h⟩
def point1_82 : PointWindow := by
  have h := Eq.refl (pointFields 1 1312)
  conv at h => lhs; whnf
  exact ⟨1,1312,_,h⟩
def point1_83 : PointWindow := by
  have h := Eq.refl (pointFields 1 1328)
  conv at h => lhs; whnf
  exact ⟨1,1328,_,h⟩
def point1_84 : PointWindow := by
  have h := Eq.refl (pointFields 1 1344)
  conv at h => lhs; whnf
  exact ⟨1,1344,_,h⟩
def point1_85 : PointWindow := by
  have h := Eq.refl (pointFields 1 1360)
  conv at h => lhs; whnf
  exact ⟨1,1360,_,h⟩
def point1_86 : PointWindow := by
  have h := Eq.refl (pointFields 1 1376)
  conv at h => lhs; whnf
  exact ⟨1,1376,_,h⟩
def point1_87 : PointWindow := by
  have h := Eq.refl (pointFields 1 1392)
  conv at h => lhs; whnf
  exact ⟨1,1392,_,h⟩
end ScalesSearch.Orbit
