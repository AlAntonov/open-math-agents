import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_40 : PointWindow := by
  have h := Eq.refl (pointFields 0 640)
  conv at h => lhs; whnf
  exact ⟨0,640,_,h⟩
def point0_41 : PointWindow := by
  have h := Eq.refl (pointFields 0 656)
  conv at h => lhs; whnf
  exact ⟨0,656,_,h⟩
def point0_42 : PointWindow := by
  have h := Eq.refl (pointFields 0 672)
  conv at h => lhs; whnf
  exact ⟨0,672,_,h⟩
def point0_43 : PointWindow := by
  have h := Eq.refl (pointFields 0 688)
  conv at h => lhs; whnf
  exact ⟨0,688,_,h⟩
def point0_44 : PointWindow := by
  have h := Eq.refl (pointFields 0 704)
  conv at h => lhs; whnf
  exact ⟨0,704,_,h⟩
def point0_45 : PointWindow := by
  have h := Eq.refl (pointFields 0 720)
  conv at h => lhs; whnf
  exact ⟨0,720,_,h⟩
def point0_46 : PointWindow := by
  have h := Eq.refl (pointFields 0 736)
  conv at h => lhs; whnf
  exact ⟨0,736,_,h⟩
def point0_47 : PointWindow := by
  have h := Eq.refl (pointFields 0 752)
  conv at h => lhs; whnf
  exact ⟨0,752,_,h⟩
end ScalesSearch.Orbit
