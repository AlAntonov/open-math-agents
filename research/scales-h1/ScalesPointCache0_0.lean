import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_0 : PointWindow := by
  have h := Eq.refl (pointFields 0 0)
  conv at h => lhs; whnf
  exact ⟨0,0,_,h⟩
def point0_1 : PointWindow := by
  have h := Eq.refl (pointFields 0 16)
  conv at h => lhs; whnf
  exact ⟨0,16,_,h⟩
def point0_2 : PointWindow := by
  have h := Eq.refl (pointFields 0 32)
  conv at h => lhs; whnf
  exact ⟨0,32,_,h⟩
def point0_3 : PointWindow := by
  have h := Eq.refl (pointFields 0 48)
  conv at h => lhs; whnf
  exact ⟨0,48,_,h⟩
def point0_4 : PointWindow := by
  have h := Eq.refl (pointFields 0 64)
  conv at h => lhs; whnf
  exact ⟨0,64,_,h⟩
def point0_5 : PointWindow := by
  have h := Eq.refl (pointFields 0 80)
  conv at h => lhs; whnf
  exact ⟨0,80,_,h⟩
def point0_6 : PointWindow := by
  have h := Eq.refl (pointFields 0 96)
  conv at h => lhs; whnf
  exact ⟨0,96,_,h⟩
def point0_7 : PointWindow := by
  have h := Eq.refl (pointFields 0 112)
  conv at h => lhs; whnf
  exact ⟨0,112,_,h⟩
end ScalesSearch.Orbit
