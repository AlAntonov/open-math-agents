import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point1_48 : PointWindow := by
  have h := Eq.refl (pointFields 1 768)
  conv at h => lhs; whnf
  exact ⟨1,768,_,h⟩
def point1_49 : PointWindow := by
  have h := Eq.refl (pointFields 1 784)
  conv at h => lhs; whnf
  exact ⟨1,784,_,h⟩
def point1_50 : PointWindow := by
  have h := Eq.refl (pointFields 1 800)
  conv at h => lhs; whnf
  exact ⟨1,800,_,h⟩
def point1_51 : PointWindow := by
  have h := Eq.refl (pointFields 1 816)
  conv at h => lhs; whnf
  exact ⟨1,816,_,h⟩
def point1_52 : PointWindow := by
  have h := Eq.refl (pointFields 1 832)
  conv at h => lhs; whnf
  exact ⟨1,832,_,h⟩
def point1_53 : PointWindow := by
  have h := Eq.refl (pointFields 1 848)
  conv at h => lhs; whnf
  exact ⟨1,848,_,h⟩
def point1_54 : PointWindow := by
  have h := Eq.refl (pointFields 1 864)
  conv at h => lhs; whnf
  exact ⟨1,864,_,h⟩
def point1_55 : PointWindow := by
  have h := Eq.refl (pointFields 1 880)
  conv at h => lhs; whnf
  exact ⟨1,880,_,h⟩
end ScalesSearch.Orbit
