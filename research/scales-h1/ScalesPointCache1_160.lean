import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_160 : PointWindow := by
  have h := Eq.refl (pointFields 1 2560)
  conv at h => lhs; whnf
  exact ⟨1,2560,_,h⟩
def point1_161 : PointWindow := by
  have h := Eq.refl (pointFields 1 2576)
  conv at h => lhs; whnf
  exact ⟨1,2576,_,h⟩
def point1_162 : PointWindow := by
  have h := Eq.refl (pointFields 1 2592)
  conv at h => lhs; whnf
  exact ⟨1,2592,_,h⟩
def point1_163 : PointWindow := by
  have h := Eq.refl (pointFields 1 2608)
  conv at h => lhs; whnf
  exact ⟨1,2608,_,h⟩
def point1_164 : PointWindow := by
  have h := Eq.refl (pointFields 1 2624)
  conv at h => lhs; whnf
  exact ⟨1,2624,_,h⟩
def point1_165 : PointWindow := by
  have h := Eq.refl (pointFields 1 2640)
  conv at h => lhs; whnf
  exact ⟨1,2640,_,h⟩
def point1_166 : PointWindow := by
  have h := Eq.refl (pointFields 1 2656)
  conv at h => lhs; whnf
  exact ⟨1,2656,_,h⟩
def point1_167 : PointWindow := by
  have h := Eq.refl (pointFields 1 2672)
  conv at h => lhs; whnf
  exact ⟨1,2672,_,h⟩
end ScalesSearch.Orbit
