import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_32 : PointWindow := by
  have h := Eq.refl (pointFields 0 512)
  conv at h => lhs; whnf
  exact ⟨0,512,_,h⟩
def point0_33 : PointWindow := by
  have h := Eq.refl (pointFields 0 528)
  conv at h => lhs; whnf
  exact ⟨0,528,_,h⟩
def point0_34 : PointWindow := by
  have h := Eq.refl (pointFields 0 544)
  conv at h => lhs; whnf
  exact ⟨0,544,_,h⟩
def point0_35 : PointWindow := by
  have h := Eq.refl (pointFields 0 560)
  conv at h => lhs; whnf
  exact ⟨0,560,_,h⟩
def point0_36 : PointWindow := by
  have h := Eq.refl (pointFields 0 576)
  conv at h => lhs; whnf
  exact ⟨0,576,_,h⟩
def point0_37 : PointWindow := by
  have h := Eq.refl (pointFields 0 592)
  conv at h => lhs; whnf
  exact ⟨0,592,_,h⟩
def point0_38 : PointWindow := by
  have h := Eq.refl (pointFields 0 608)
  conv at h => lhs; whnf
  exact ⟨0,608,_,h⟩
def point0_39 : PointWindow := by
  have h := Eq.refl (pointFields 0 624)
  conv at h => lhs; whnf
  exact ⟨0,624,_,h⟩
end ScalesSearch.Orbit
