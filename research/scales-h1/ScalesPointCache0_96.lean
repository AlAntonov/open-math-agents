import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_96 : PointWindow := by
  have h := Eq.refl (pointFields 0 1536)
  conv at h => lhs; whnf
  exact ⟨0,1536,_,h⟩
def point0_97 : PointWindow := by
  have h := Eq.refl (pointFields 0 1552)
  conv at h => lhs; whnf
  exact ⟨0,1552,_,h⟩
def point0_98 : PointWindow := by
  have h := Eq.refl (pointFields 0 1568)
  conv at h => lhs; whnf
  exact ⟨0,1568,_,h⟩
def point0_99 : PointWindow := by
  have h := Eq.refl (pointFields 0 1584)
  conv at h => lhs; whnf
  exact ⟨0,1584,_,h⟩
def point0_100 : PointWindow := by
  have h := Eq.refl (pointFields 0 1600)
  conv at h => lhs; whnf
  exact ⟨0,1600,_,h⟩
def point0_101 : PointWindow := by
  have h := Eq.refl (pointFields 0 1616)
  conv at h => lhs; whnf
  exact ⟨0,1616,_,h⟩
def point0_102 : PointWindow := by
  have h := Eq.refl (pointFields 0 1632)
  conv at h => lhs; whnf
  exact ⟨0,1632,_,h⟩
def point0_103 : PointWindow := by
  have h := Eq.refl (pointFields 0 1648)
  conv at h => lhs; whnf
  exact ⟨0,1648,_,h⟩
end ScalesSearch.Orbit
