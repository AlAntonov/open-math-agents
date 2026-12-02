import CaseFourSyntax

namespace CaseFour.CNF

theorem reduce_sound_frame {A} (N : NormalForm A) (H : FrameGeometry A) (a : Val)
    (read : ∀ r c, a (.entry (r,c)) = N.bit r c) (b : Bool) (xs : List Cell)
    (w : ∃ p ∈ xs, N.bit p.1 p.2 = b) :
    ∀ c, reduce b xs = some c → Holds a c := by
  obtain ⟨p,hp,yes⟩ := w
  intro c hh
  unfold reduce at hh
  split at hh
  · contradiction
  next no =>
    injection hh with eq
    subst c
    have unfixed : closed p = none := by
      cases e : closed p with
      | none => rfl
      | some v =>
        have vv : v = b := (N.table_sound_frame H _ (by simp) _ _ _ e).symm.trans yes
        exact (no (List.any_eq_true.mpr ⟨p,hp,by simp [e,vv]⟩)).elim
    exact ⟨(_,b),List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp [unfixed]⟩,rfl⟩,
      (read p.1 p.2).trans yes⟩

theorem reduce_sound {A} (N : NormalForm A) (H : Plane A) (a : Val)
    (read : ∀ r c, a (.entry (r,c)) = N.bit r c) (b : Bool) (xs : List Cell)
    (w : ∃ p ∈ xs, N.bit p.1 p.2 = b) :
    ∀ c, reduce b xs = some c → Holds a c :=
  reduce_sound_frame N H.frameGeometry a read b xs w

theorem Geom.sound_frame {A} (N : NormalForm A) (H : FrameGeometry A) (a : Val)
    (read : ∀ r c, a (.entry (r,c)) = N.bit r c) (z : Geom) :
    ∀ c, z.emit = some c → Holds a c := by
  cases z with
  | unit r c =>
    intro d eq
    cases v : table inputNegative r c with
    | none => simp [Geom.emit,v] at eq
    | some b =>
      simp [Geom.emit,v] at eq
      subst d
      exact ⟨atom r c b,by simp,(read r c).trans (N.table_sound_frame H _ (by simp) _ _ _ v)⟩
  | rect r s c d =>
    simp only [Geom.emit]
    split
    next ord =>
      have ⟨hrs,hcd⟩ : r < s ∧ c < d := by simpa using ord
      apply reduce_sound_frame N H a read
      by_contra! bad
      have ri : N.bit r c = true := by simpa using (bad (r,c) (by simp))
      have si : N.bit s c = true := by simpa using (bad (s,c) (by simp))
      have rj : N.bit r d = true := by simpa using (bad (r,d) (by simp))
      exact bad (s,d) (by simp) (N.rectangle_frame H (ne_of_lt hrs) (ne_of_lt hcd) ri si rj)
    next => simp
  | join j c =>
    simp only [Geom.emit]
    split
    next => simp
    next hc =>
      apply reduce_sound_frame N H a read
      have ne : old (small j) ≠ c := by
        intro e; have v := congrArg Fin.val e; dsimp [old,small] at v; omega
      obtain ⟨r,hh,v⟩ := N.pointJoin_frame H j c ne
      exact ⟨_,List.mem_map.mpr ⟨r,by simp [hh],rfl⟩,v⟩
  | meet i r =>
    simp only [Geom.emit]
    split
    next => simp
    next hr =>
      apply reduce_sound_frame N H a read
      have ne : heavy i ≠ r := by
        intro e; have v := congrArg Fin.val e; dsimp [heavy] at v; omega
      obtain ⟨c,hh,v⟩ := N.lineMeet_frame H i r ne
      exact ⟨_,List.mem_map.mpr ⟨c,by simp [hh],rfl⟩,v⟩

theorem Geom.sound {A} (N : NormalForm A) (H : Plane A) (a : Val)
    (read : ∀ r c, a (.entry (r,c)) = N.bit r c) (z : Geom) :
    ∀ c, z.emit = some c → Holds a c :=
  Geom.sound_frame N H.frameGeometry a read z

theorem geometric_sound {A} (N : NormalForm A) (H : Plane A) (a : Val)
    (read : ∀ r c, a (.entry (r,c)) = N.bit r c) : Satisfies a geometric := by
  intro c hc
  obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp hc
  exact z.sound N H a read c hz

end CaseFour.CNF
