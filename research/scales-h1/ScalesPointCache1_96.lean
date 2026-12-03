import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_96 : PointWindow := by
  have h := Eq.refl (pointFields 1 1536)
  conv at h => lhs; whnf
  exact ⟨1,1536,_,h⟩
def point1_97 : PointWindow := by
  have h := Eq.refl (pointFields 1 1552)
  conv at h => lhs; whnf
  exact ⟨1,1552,_,h⟩
def point1_98 : PointWindow := by
  have h := Eq.refl (pointFields 1 1568)
  conv at h => lhs; whnf
  exact ⟨1,1568,_,h⟩
def point1_99 : PointWindow := by
  have h := Eq.refl (pointFields 1 1584)
  conv at h => lhs; whnf
  exact ⟨1,1584,_,h⟩
def point1_100 : PointWindow := by
  have h := Eq.refl (pointFields 1 1600)
  conv at h => lhs; whnf
  exact ⟨1,1600,_,h⟩
def point1_101 : PointWindow := by
  have h := Eq.refl (pointFields 1 1616)
  conv at h => lhs; whnf
  exact ⟨1,1616,_,h⟩
def point1_102 : PointWindow := by
  have h := Eq.refl (pointFields 1 1632)
  conv at h => lhs; whnf
  exact ⟨1,1632,_,h⟩
def point1_103 : PointWindow := by
  have h := Eq.refl (pointFields 1 1648)
  conv at h => lhs; whnf
  exact ⟨1,1648,_,h⟩
end ScalesSearch.Orbit
