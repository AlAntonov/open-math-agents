import ScalesFastPoints
namespace ScalesSearch.Orbit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def point0_48 : PointWindow := by
  have h := Eq.refl (pointFields 0 768)
  conv at h => lhs; whnf
  exact ⟨0,768,_,h⟩
def point0_49 : PointWindow := by
  have h := Eq.refl (pointFields 0 784)
  conv at h => lhs; whnf
  exact ⟨0,784,_,h⟩
def point0_50 : PointWindow := by
  have h := Eq.refl (pointFields 0 800)
  conv at h => lhs; whnf
  exact ⟨0,800,_,h⟩
def point0_51 : PointWindow := by
  have h := Eq.refl (pointFields 0 816)
  conv at h => lhs; whnf
  exact ⟨0,816,_,h⟩
def point0_52 : PointWindow := by
  have h := Eq.refl (pointFields 0 832)
  conv at h => lhs; whnf
  exact ⟨0,832,_,h⟩
def point0_53 : PointWindow := by
  have h := Eq.refl (pointFields 0 848)
  conv at h => lhs; whnf
  exact ⟨0,848,_,h⟩
def point0_54 : PointWindow := by
  have h := Eq.refl (pointFields 0 864)
  conv at h => lhs; whnf
  exact ⟨0,864,_,h⟩
def point0_55 : PointWindow := by
  have h := Eq.refl (pointFields 0 880)
  conv at h => lhs; whnf
  exact ⟨0,880,_,h⟩
end ScalesSearch.Orbit
