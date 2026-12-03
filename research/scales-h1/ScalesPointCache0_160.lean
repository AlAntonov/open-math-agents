import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_160 : PointWindow := by
  have h := Eq.refl (pointFields 0 2560)
  conv at h => lhs; whnf
  exact ⟨0,2560,_,h⟩
def point0_161 : PointWindow := by
  have h := Eq.refl (pointFields 0 2576)
  conv at h => lhs; whnf
  exact ⟨0,2576,_,h⟩
def point0_162 : PointWindow := by
  have h := Eq.refl (pointFields 0 2592)
  conv at h => lhs; whnf
  exact ⟨0,2592,_,h⟩
def point0_163 : PointWindow := by
  have h := Eq.refl (pointFields 0 2608)
  conv at h => lhs; whnf
  exact ⟨0,2608,_,h⟩
def point0_164 : PointWindow := by
  have h := Eq.refl (pointFields 0 2624)
  conv at h => lhs; whnf
  exact ⟨0,2624,_,h⟩
def point0_165 : PointWindow := by
  have h := Eq.refl (pointFields 0 2640)
  conv at h => lhs; whnf
  exact ⟨0,2640,_,h⟩
def point0_166 : PointWindow := by
  have h := Eq.refl (pointFields 0 2656)
  conv at h => lhs; whnf
  exact ⟨0,2656,_,h⟩
def point0_167 : PointWindow := by
  have h := Eq.refl (pointFields 0 2672)
  conv at h => lhs; whnf
  exact ⟨0,2672,_,h⟩
end ScalesSearch.Orbit
