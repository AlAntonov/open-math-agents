import ScalesPivotCover

/-! Split an exact-cover search after its first choices, retaining the uncovered mask. -/

namespace ScalesSearch.Exact

def frontier (rows : Table) (steps : Nat) : Nat → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → List (Nat × Nat)) (fun left => [(0,left)])
    (fun _ next left => bif Nat.beq left 0 then [(0,0)] else
      (rows left.log2).flatMap fun (j,s) => bif Nat.beq (Nat.land s left) s then
        (next (Nat.xor left s)).map fun (picked,rem) => (Nat.add (Nat.shiftLeft 1 j) picked,rem)
      else []) steps

private theorem pivot_zero (rows : Table) (n : Nat) : pivotSearch rows n 0 = [0] := by
  cases n <;> rfl

theorem split_pivot (rows : Table) (a b left x : Nat) (mem : x ∈ pivotSearch rows (b+a) left) :
    ∃ picked rem, (picked,rem) ∈ frontier rows a left ∧
      ∃ tail ∈ pivotSearch rows b rem, x = picked + tail := by
  induction a generalizing left x with
  | zero => exact ⟨0,left,by simp [frontier],x,mem,by simp⟩
  | succ n ih =>
    by_cases stop : Nat.beq left 0 = true
    · have z := Nat.eq_of_beq_eq_true stop
      subst left
      simp only [pivot_zero,List.mem_singleton] at mem
      subst x
      exact ⟨0,0,by simp [frontier],0,by simp [pivot_zero],rfl⟩
    have nz := Bool.eq_false_iff.mpr stop
    simp only [Nat.add_succ,pivotSearch,nz,cond_false] at mem
    obtain ⟨⟨j,s⟩,entry,child⟩ := List.mem_flatMap.mp mem
    dsimp only at child
    by_cases fit : Nat.beq (Nat.land s left) s = true
    · simp only [fit,cond_true] at child
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp child
      obtain ⟨p,q,hp,t,ht,eq⟩ := ih _ _ hr
      refine ⟨(1 <<< j)+p,q,?_,t,ht,by change (1 <<< j)+r = ((1 <<< j)+p)+t; omega⟩
      simp only [frontier,nz,cond_false]
      apply List.mem_flatMap.mpr
      refine ⟨(j,s),entry,?_⟩
      simp only [fit,cond_true]
      exact List.mem_map.mpr ⟨(p,q),hp,rfl⟩
    · rw [Bool.eq_false_iff.mpr fit] at child
      exact (List.not_mem_nil child).elim

#print axioms split_pivot
end ScalesSearch.Exact
