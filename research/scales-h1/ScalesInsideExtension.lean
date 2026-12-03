import ScalesSixteen

namespace ScalesSearch

/-- A realization of the sixty stored columns, including their sixteen support
points, by secants whose intersections and support joins exist in the plane. -/
structure Extension (m : Inside) (X : Type) where
  point : Fin 60 → X
  secant : Sec → X → Prop
  entry : ∀ t j, secant t (point j) ↔ (m t).testBit j.val = true
  high : ∀ t k, 60 ≤ k → (m t).testBit k = false
  meet : ∀ r s, ∃ x, secant r x ∧ secant s x
  uniqueMeet : ∀ r s, r ≠ s → ∀ x y,
    secant r x → secant s x → secant r y → secant s y → x = y
  join : ∀ x, (∀ j, point j ≠ x) → ∀ i : Site,
    ∃! t, secant t x ∧ secant t (point ⟨i.val, by omega⟩)

theorem Extension.canMeet {m X} (E : Extension m X) {r s}
    (disjoint : m r &&& m s = 0) : CanMeet m r s := by
  obtain ⟨x,hr,hs⟩ := E.meet r s
  have outside (j) : E.point j ≠ x := by
    rintro rfl
    have eq := congrArg (fun n : Nat => n.testBit j.val) disjoint
    simp only [Nat.testBit_and, (E.entry r j).mp hr, (E.entry s j).mp hs] at eq
    simpa using eq
  refine ⟨fun t => E.secant t x, hr, hs, ?_, ?_⟩
  · intro i
    obtain ⟨t,⟨ht,hp⟩,unique⟩ := E.join x outside i
    exact ⟨t,⟨ht,(E.entry t _).mp hp⟩,fun u h => unique u ⟨h.1,(E.entry u _).mpr h.2⟩⟩
  · intro t u ht hu ne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases h : k < 60
    · let j : Fin 60 := ⟨k,h⟩
      by_cases a : (m t).testBit k = true <;> by_cases b : (m u).testBit k = true
      · exact False.elim (outside j (E.uniqueMeet t u ne (E.point j) x
          ((E.entry t j).mpr a) ((E.entry u j).mpr b) ht hu))
      all_goals simp_all
    · simp [E.high t k (by omega)]

/-- Each explicit inside matrix prevents even a partial geometry satisfying
the required secant intersections and joins to the support. -/
theorem no_sixteen_extension (i : Fin 16) (X : Type) : ¬ Nonempty (Extension (insideMatrix i) X) := by
  rintro ⟨E⟩
  obtain ⟨r,s,h,gap⟩ := sixteen_excluded i
  exact gap (E.canMeet h)

#print axioms no_sixteen_extension
end ScalesSearch
