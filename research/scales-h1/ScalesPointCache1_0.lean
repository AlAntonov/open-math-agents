import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_0 : PointWindow := by
  have h := Eq.refl (pointFields 1 0)
  conv at h => lhs; whnf
  exact ⟨1,0,_,h⟩
def point1_1 : PointWindow := by
  have h := Eq.refl (pointFields 1 16)
  conv at h => lhs; whnf
  exact ⟨1,16,_,h⟩
def point1_2 : PointWindow := by
  have h := Eq.refl (pointFields 1 32)
  conv at h => lhs; whnf
  exact ⟨1,32,_,h⟩
def point1_3 : PointWindow := by
  have h := Eq.refl (pointFields 1 48)
  conv at h => lhs; whnf
  exact ⟨1,48,_,h⟩
def point1_4 : PointWindow := by
  have h := Eq.refl (pointFields 1 64)
  conv at h => lhs; whnf
  exact ⟨1,64,_,h⟩
def point1_5 : PointWindow := by
  have h := Eq.refl (pointFields 1 80)
  conv at h => lhs; whnf
  exact ⟨1,80,_,h⟩
def point1_6 : PointWindow := by
  have h := Eq.refl (pointFields 1 96)
  conv at h => lhs; whnf
  exact ⟨1,96,_,h⟩
def point1_7 : PointWindow := by
  have h := Eq.refl (pointFields 1 112)
  conv at h => lhs; whnf
  exact ⟨1,112,_,h⟩
end ScalesSearch.Orbit
