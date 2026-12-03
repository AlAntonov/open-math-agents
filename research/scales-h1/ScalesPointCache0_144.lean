import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_144 : PointWindow := by
  have h := Eq.refl (pointFields 0 2304)
  conv at h => lhs; whnf
  exact ⟨0,2304,_,h⟩
def point0_145 : PointWindow := by
  have h := Eq.refl (pointFields 0 2320)
  conv at h => lhs; whnf
  exact ⟨0,2320,_,h⟩
def point0_146 : PointWindow := by
  have h := Eq.refl (pointFields 0 2336)
  conv at h => lhs; whnf
  exact ⟨0,2336,_,h⟩
def point0_147 : PointWindow := by
  have h := Eq.refl (pointFields 0 2352)
  conv at h => lhs; whnf
  exact ⟨0,2352,_,h⟩
def point0_148 : PointWindow := by
  have h := Eq.refl (pointFields 0 2368)
  conv at h => lhs; whnf
  exact ⟨0,2368,_,h⟩
def point0_149 : PointWindow := by
  have h := Eq.refl (pointFields 0 2384)
  conv at h => lhs; whnf
  exact ⟨0,2384,_,h⟩
def point0_150 : PointWindow := by
  have h := Eq.refl (pointFields 0 2400)
  conv at h => lhs; whnf
  exact ⟨0,2400,_,h⟩
def point0_151 : PointWindow := by
  have h := Eq.refl (pointFields 0 2416)
  conv at h => lhs; whnf
  exact ⟨0,2416,_,h⟩
end ScalesSearch.Orbit
