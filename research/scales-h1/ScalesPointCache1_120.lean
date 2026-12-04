import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_120 : PointWindow := by
  have h := Eq.refl (pointFields 1 1920)
  conv at h => lhs; whnf
  exact ⟨1,1920,_,h⟩
def point1_121 : PointWindow := by
  have h := Eq.refl (pointFields 1 1936)
  conv at h => lhs; whnf
  exact ⟨1,1936,_,h⟩
def point1_122 : PointWindow := by
  have h := Eq.refl (pointFields 1 1952)
  conv at h => lhs; whnf
  exact ⟨1,1952,_,h⟩
def point1_123 : PointWindow := by
  have h := Eq.refl (pointFields 1 1968)
  conv at h => lhs; whnf
  exact ⟨1,1968,_,h⟩
def point1_124 : PointWindow := by
  have h := Eq.refl (pointFields 1 1984)
  conv at h => lhs; whnf
  exact ⟨1,1984,_,h⟩
def point1_125 : PointWindow := by
  have h := Eq.refl (pointFields 1 2000)
  conv at h => lhs; whnf
  exact ⟨1,2000,_,h⟩
def point1_126 : PointWindow := by
  have h := Eq.refl (pointFields 1 2016)
  conv at h => lhs; whnf
  exact ⟨1,2016,_,h⟩
def point1_127 : PointWindow := by
  have h := Eq.refl (pointFields 1 2032)
  conv at h => lhs; whnf
  exact ⟨1,2032,_,h⟩
end ScalesSearch.Orbit
