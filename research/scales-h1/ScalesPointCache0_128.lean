import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_128 : PointWindow := by
  have h := Eq.refl (pointFields 0 2048)
  conv at h => lhs; whnf
  exact ⟨0,2048,_,h⟩
def point0_129 : PointWindow := by
  have h := Eq.refl (pointFields 0 2064)
  conv at h => lhs; whnf
  exact ⟨0,2064,_,h⟩
def point0_130 : PointWindow := by
  have h := Eq.refl (pointFields 0 2080)
  conv at h => lhs; whnf
  exact ⟨0,2080,_,h⟩
def point0_131 : PointWindow := by
  have h := Eq.refl (pointFields 0 2096)
  conv at h => lhs; whnf
  exact ⟨0,2096,_,h⟩
def point0_132 : PointWindow := by
  have h := Eq.refl (pointFields 0 2112)
  conv at h => lhs; whnf
  exact ⟨0,2112,_,h⟩
def point0_133 : PointWindow := by
  have h := Eq.refl (pointFields 0 2128)
  conv at h => lhs; whnf
  exact ⟨0,2128,_,h⟩
def point0_134 : PointWindow := by
  have h := Eq.refl (pointFields 0 2144)
  conv at h => lhs; whnf
  exact ⟨0,2144,_,h⟩
def point0_135 : PointWindow := by
  have h := Eq.refl (pointFields 0 2160)
  conv at h => lhs; whnf
  exact ⟨0,2160,_,h⟩
end ScalesSearch.Orbit
