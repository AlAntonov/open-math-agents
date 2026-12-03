import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_64 : PointWindow := by
  have h := Eq.refl (pointFields 1 1024)
  conv at h => lhs; whnf
  exact ⟨1,1024,_,h⟩
def point1_65 : PointWindow := by
  have h := Eq.refl (pointFields 1 1040)
  conv at h => lhs; whnf
  exact ⟨1,1040,_,h⟩
def point1_66 : PointWindow := by
  have h := Eq.refl (pointFields 1 1056)
  conv at h => lhs; whnf
  exact ⟨1,1056,_,h⟩
def point1_67 : PointWindow := by
  have h := Eq.refl (pointFields 1 1072)
  conv at h => lhs; whnf
  exact ⟨1,1072,_,h⟩
def point1_68 : PointWindow := by
  have h := Eq.refl (pointFields 1 1088)
  conv at h => lhs; whnf
  exact ⟨1,1088,_,h⟩
def point1_69 : PointWindow := by
  have h := Eq.refl (pointFields 1 1104)
  conv at h => lhs; whnf
  exact ⟨1,1104,_,h⟩
def point1_70 : PointWindow := by
  have h := Eq.refl (pointFields 1 1120)
  conv at h => lhs; whnf
  exact ⟨1,1120,_,h⟩
def point1_71 : PointWindow := by
  have h := Eq.refl (pointFields 1 1136)
  conv at h => lhs; whnf
  exact ⟨1,1136,_,h⟩
end ScalesSearch.Orbit
