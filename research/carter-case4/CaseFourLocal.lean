import CaseFourSyntax

namespace CaseFour.CNF

private theorem mark_data : ∀ (g : Block) (k : Rank g),
    known (markedRow g k) (small (pivot g)) = some true ∧
    (marks g).idxOf (markedRow g k).val = k.val := by decide

theorem rank_of_hit_frame {A} (N : NormalForm A) (H : FrameGeometry A) (g : Block)
    (j : Fin (width g)) (k : Rank g) (hit : N.bit (markedRow g k) (blockCol g j) = true) :
    k = N.rank g j := by
  have ⟨hp,own,e⟩ := N.chosen g j
  have own' : N.bit (N.row g j) (blockCol g j) = true := by
    simpa [NormalForm.bit,shuffle_block] using own
  have hp' (r : Row) (yes : known r (small (pivot g)) = some true) :
      N.bit r (old (small (pivot g))) = true := by
    apply N.fixed
    have bound : (pivot g).val < 60 := by have := (pivot g).isLt; omega
    simpa [base,old,small,bound] using yes
  have dc : old (small (pivot g)) ≠ blockCol g j := by
    intro eq; have v := congrArg Fin.val eq; dsimp [old,small,blockCol] at v
    have := (pivot g).isLt
    omega
  have eq : markedRow g k = N.row g j := by
    by_contra ne
    have no := N.rectangle_frame H ne dc (hp' _ (mark_data g k).1) (hp' _ hp) hit
    rw [own'] at no; contradiction
  have self : markedRow g (N.rank g j) = N.row g j := by
    apply Fin.ext
    change (marks g)[(N.rank g j).val]! % 80 = _
    rw [e, Nat.mod_eq_of_lt (N.row g j).isLt]
  apply Fin.ext
  rw [← (mark_data g k).2, ← (mark_data g (N.rank g j)).2, eq,self]

theorem rank_of_hit {A} (N : NormalForm A) (H : Plane A) (g : Block)
    (j : Fin (width g)) (k : Rank g) (hit : N.bit (markedRow g k) (blockCol g j) = true) :
    k = N.rank g j :=
  rank_of_hit_frame N H.frameGeometry g j k hit

theorem ColRule.sound_frame {A} (N : NormalForm A) (H : FrameGeometry A) (a : Val)
    (read : ∀ r c, a (.entry (r,c)) = N.bit r c) (z : ColRule) :
    ∀ c, z.emit = some c → Holds a c := by
  intro c eq
  cases z with
  | corner g j k =>
    simp only [ColRule.emit] at eq
    split at eq
    next condition =>
      injection eq with ec
      subst c
      refine ⟨atom (markedRow g k) (blockCol g j) false,by simp, (read _ _).trans (Bool.eq_false_iff.mpr ?_)⟩
      intro hit
      have ee := rank_of_hit_frame N H g j k hit
      have bounds := (Columns.sorted_constraints _ (N.increasing g)).1 j
      rw [ee] at condition
      omega
    next => contradiction
  | inversion g i j big little =>
    simp only [ColRule.emit] at eq
    split at eq
    next condition =>
      injection eq with ec
      subst c
      by_cases hj : N.bit (markedRow g little) (blockCol g j) = true
      · refine ⟨atom (markedRow g big) (blockCol g i) false,by simp,
          (read _ _).trans (Bool.eq_false_iff.mpr ?_)⟩
        intro hi
        have ei := rank_of_hit_frame N H g i big hi
        have ej := rank_of_hit_frame N H g j little hj
        exact (not_lt_of_gt (N.increasing g condition.1)) (ej ▸ ei ▸ condition.2)
      · exact ⟨atom (markedRow g little) (blockCol g j) false,by simp,
          (read _ _).trans (Bool.eq_false_iff.mpr hj)⟩
    next => contradiction

theorem ColRule.sound {A} (N : NormalForm A) (H : Plane A) (a : Val)
    (read : ∀ r c, a (.entry (r,c)) = N.bit r c) (z : ColRule) :
    ∀ c, z.emit = some c → Holds a c :=
  ColRule.sound_frame N H.frameGeometry a read z

end CaseFour.CNF
