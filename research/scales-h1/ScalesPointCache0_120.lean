import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_120 : PointWindow := by
  have h := Eq.refl (pointFields 0 1920)
  conv at h => lhs; whnf
  exact ⟨0,1920,_,h⟩
def point0_121 : PointWindow := by
  have h := Eq.refl (pointFields 0 1936)
  conv at h => lhs; whnf
  exact ⟨0,1936,_,h⟩
def point0_122 : PointWindow := by
  have h := Eq.refl (pointFields 0 1952)
  conv at h => lhs; whnf
  exact ⟨0,1952,_,h⟩
def point0_123 : PointWindow := by
  have h := Eq.refl (pointFields 0 1968)
  conv at h => lhs; whnf
  exact ⟨0,1968,_,h⟩
def point0_124 : PointWindow := by
  have h := Eq.refl (pointFields 0 1984)
  conv at h => lhs; whnf
  exact ⟨0,1984,_,h⟩
def point0_125 : PointWindow := by
  have h := Eq.refl (pointFields 0 2000)
  conv at h => lhs; whnf
  exact ⟨0,2000,_,h⟩
def point0_126 : PointWindow := by
  have h := Eq.refl (pointFields 0 2016)
  conv at h => lhs; whnf
  exact ⟨0,2016,_,h⟩
def point0_127 : PointWindow := by
  have h := Eq.refl (pointFields 0 2032)
  conv at h => lhs; whnf
  exact ⟨0,2032,_,h⟩
end ScalesSearch.Orbit
