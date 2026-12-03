import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_144 : PointWindow := by
  have h := Eq.refl (pointFields 1 2304)
  conv at h => lhs; whnf
  exact ⟨1,2304,_,h⟩
def point1_145 : PointWindow := by
  have h := Eq.refl (pointFields 1 2320)
  conv at h => lhs; whnf
  exact ⟨1,2320,_,h⟩
def point1_146 : PointWindow := by
  have h := Eq.refl (pointFields 1 2336)
  conv at h => lhs; whnf
  exact ⟨1,2336,_,h⟩
def point1_147 : PointWindow := by
  have h := Eq.refl (pointFields 1 2352)
  conv at h => lhs; whnf
  exact ⟨1,2352,_,h⟩
def point1_148 : PointWindow := by
  have h := Eq.refl (pointFields 1 2368)
  conv at h => lhs; whnf
  exact ⟨1,2368,_,h⟩
def point1_149 : PointWindow := by
  have h := Eq.refl (pointFields 1 2384)
  conv at h => lhs; whnf
  exact ⟨1,2384,_,h⟩
def point1_150 : PointWindow := by
  have h := Eq.refl (pointFields 1 2400)
  conv at h => lhs; whnf
  exact ⟨1,2400,_,h⟩
def point1_151 : PointWindow := by
  have h := Eq.refl (pointFields 1 2416)
  conv at h => lhs; whnf
  exact ⟨1,2416,_,h⟩
end ScalesSearch.Orbit
