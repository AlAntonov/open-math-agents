import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_64 : PointWindow := by
  have h := Eq.refl (pointFields 0 1024)
  conv at h => lhs; whnf
  exact ⟨0,1024,_,h⟩
def point0_65 : PointWindow := by
  have h := Eq.refl (pointFields 0 1040)
  conv at h => lhs; whnf
  exact ⟨0,1040,_,h⟩
def point0_66 : PointWindow := by
  have h := Eq.refl (pointFields 0 1056)
  conv at h => lhs; whnf
  exact ⟨0,1056,_,h⟩
def point0_67 : PointWindow := by
  have h := Eq.refl (pointFields 0 1072)
  conv at h => lhs; whnf
  exact ⟨0,1072,_,h⟩
def point0_68 : PointWindow := by
  have h := Eq.refl (pointFields 0 1088)
  conv at h => lhs; whnf
  exact ⟨0,1088,_,h⟩
def point0_69 : PointWindow := by
  have h := Eq.refl (pointFields 0 1104)
  conv at h => lhs; whnf
  exact ⟨0,1104,_,h⟩
def point0_70 : PointWindow := by
  have h := Eq.refl (pointFields 0 1120)
  conv at h => lhs; whnf
  exact ⟨0,1120,_,h⟩
def point0_71 : PointWindow := by
  have h := Eq.refl (pointFields 0 1136)
  conv at h => lhs; whnf
  exact ⟨0,1136,_,h⟩
end ScalesSearch.Orbit
