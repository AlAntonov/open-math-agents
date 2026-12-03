import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_40 : PointWindow := by
  have h := Eq.refl (pointFields 1 640)
  conv at h => lhs; whnf
  exact ⟨1,640,_,h⟩
def point1_41 : PointWindow := by
  have h := Eq.refl (pointFields 1 656)
  conv at h => lhs; whnf
  exact ⟨1,656,_,h⟩
def point1_42 : PointWindow := by
  have h := Eq.refl (pointFields 1 672)
  conv at h => lhs; whnf
  exact ⟨1,672,_,h⟩
def point1_43 : PointWindow := by
  have h := Eq.refl (pointFields 1 688)
  conv at h => lhs; whnf
  exact ⟨1,688,_,h⟩
def point1_44 : PointWindow := by
  have h := Eq.refl (pointFields 1 704)
  conv at h => lhs; whnf
  exact ⟨1,704,_,h⟩
def point1_45 : PointWindow := by
  have h := Eq.refl (pointFields 1 720)
  conv at h => lhs; whnf
  exact ⟨1,720,_,h⟩
def point1_46 : PointWindow := by
  have h := Eq.refl (pointFields 1 736)
  conv at h => lhs; whnf
  exact ⟨1,736,_,h⟩
def point1_47 : PointWindow := by
  have h := Eq.refl (pointFields 1 752)
  conv at h => lhs; whnf
  exact ⟨1,752,_,h⟩
end ScalesSearch.Orbit
