import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_128 : PointWindow := by
  have h := Eq.refl (pointFields 1 2048)
  conv at h => lhs; whnf
  exact ⟨1,2048,_,h⟩
def point1_129 : PointWindow := by
  have h := Eq.refl (pointFields 1 2064)
  conv at h => lhs; whnf
  exact ⟨1,2064,_,h⟩
def point1_130 : PointWindow := by
  have h := Eq.refl (pointFields 1 2080)
  conv at h => lhs; whnf
  exact ⟨1,2080,_,h⟩
def point1_131 : PointWindow := by
  have h := Eq.refl (pointFields 1 2096)
  conv at h => lhs; whnf
  exact ⟨1,2096,_,h⟩
def point1_132 : PointWindow := by
  have h := Eq.refl (pointFields 1 2112)
  conv at h => lhs; whnf
  exact ⟨1,2112,_,h⟩
def point1_133 : PointWindow := by
  have h := Eq.refl (pointFields 1 2128)
  conv at h => lhs; whnf
  exact ⟨1,2128,_,h⟩
def point1_134 : PointWindow := by
  have h := Eq.refl (pointFields 1 2144)
  conv at h => lhs; whnf
  exact ⟨1,2144,_,h⟩
def point1_135 : PointWindow := by
  have h := Eq.refl (pointFields 1 2160)
  conv at h => lhs; whnf
  exact ⟨1,2160,_,h⟩
end ScalesSearch.Orbit
