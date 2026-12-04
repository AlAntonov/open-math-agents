import ScalesEnumerate

/-! Exact covering by a bounded number of tiles. Only occupied positions are visited. -/

namespace ScalesSearch.Exact
open Finset

def pivotSearch (rows : Table) (fuel : Nat) : Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun left => bif Nat.beq left 0 then [0] else [])
    (fun _ next left => bif Nat.beq left 0 then [0] else
      (rows left.log2).flatMap fun (i,s) => bif Nat.beq (Nat.land s left) s then
        (next (Nat.xor left s)).map (fun r => Nat.add (Nat.shiftLeft 1 i) r) else []) fuel

theorem pivot_complete (rows : Table) (shape : Nat → Nat) (fuel left : Nat) (chosen : Finset Nat)
    (ok : Covers shape left chosen) (budget : chosen.card ≤ fuel)
    (listed : ∀ i ∈ chosen, ∀ k, (shape i).testBit k = true → (i,shape i) ∈ rows k) :
    code chosen ∈ pivotSearch rows fuel left := by
  induction fuel generalizing left chosen with
  | zero =>
    have e : chosen = ∅ := card_eq_zero.mp (by omega)
    have z : left = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      cases h : left.testBit k with
      | false => simp
      | true =>
        obtain ⟨j,⟨mem,_⟩,_⟩ := ok.position k h
        simp [e] at mem
    simp [pivotSearch,z,e,code]
  | succ n ih =>
    by_cases z : left=0
    · subst left
      simp [pivotSearch,ok.zero,code]
    have hbit : left.testBit left.log2 = true := Nat.testBit_log2 (by omega)
    obtain ⟨j,⟨mem,hj⟩,_⟩ := ok.position left.log2 hbit
    have tail := ih (left ^^^ shape j) (chosen.erase j) (ok.erase mem)
      (by rw [card_erase_of_mem mem]; omega) (fun i hi => listed i (mem_erase.mp hi).2)
    have branch : Nat.beq left 0 = false := Bool.eq_false_iff.mpr (fun h => z (Nat.eq_of_beq_eq_true h))
    simp only [pivotSearch,branch,cond_false]
    apply List.mem_flatMap.mpr
    refine ⟨(j,shape j),listed j mem _ hj,?_⟩
    have fits : Nat.land (shape j) left = shape j := ok.inside j mem
    simp only [fits,Nat.beq_refl,cond_true]
    apply List.mem_map.mpr
    refine ⟨_,tail,?_⟩
    change (1 <<< j) + code (chosen.erase j) = code chosen
    simp only [Nat.shiftLeft_eq,one_mul,code]
    rw [Nat.add_comm]
    exact sum_erase_add _ _ mem

#print axioms pivot_complete

/-- Accelerating the original enumeration preserves every result when the
candidate for a position actually covers that position. -/
theorem enumerate_to_pivot (old fast : Table)
    (coversBit : ∀ k (x : Nat × Nat), x ∈ old k → x.2.testBit k = true)
    (listed : ∀ k x, x ∈ old k → x ∈ fast k)
    (n fuel left : Nat) (enough : n ≤ fuel)
    (bounded : ∀ k, n ≤ k → left.testBit k = false) :
    enumerate old n left ⊆ pivotSearch fast fuel left := by
  induction n generalizing left fuel with
  | zero =>
    have z : left = 0 := Nat.eq_of_testBit_eq (fun k => by simp [bounded k (by omega)])
    subst left
    cases fuel <;> simp [enumerate,pivotSearch]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases z : left=0
      · subst left
        simp [enumerate,pivotSearch]
      rw [enumerate,if_neg z]
      by_cases on : left.testBit n = true
      · rw [if_pos on]
        have top := (Nat.log2_eq_iff z).mpr ⟨Nat.ge_two_pow_of_testBit on,Nat.lt_pow_two_of_testBit left bounded⟩
        have nz : Nat.beq left 0 = false := Bool.eq_false_iff.mpr (fun e => z (Nat.eq_of_beq_eq_true e))
        intro a ha
        obtain ⟨⟨j,s⟩,used,choice⟩ := List.mem_flatMap.mp ha
        simp only [pivotSearch,nz,cond_false,top]
        apply List.mem_flatMap.mpr
        refine ⟨(j,s),listed n _ used,?_⟩
        dsimp only at choice ⊢
        by_cases fits : s &&& left = s
        · have f : Nat.land s left = s := fits
          simp only [fits,Nat.beq_refl,if_true] at choice
          simp only [f,Nat.beq_refl,cond_true]
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp choice
          have nextBound (k) (hk : n ≤ k) : (left ^^^ s).testBit k = false := by
            rw [Nat.testBit_xor]
            rcases Nat.eq_or_lt_of_le hk with rfl|high
            · simp [on,coversBit _ _ used]
            · have leftOff := bounded k high
              have sOff := congrArg (fun m : Nat => m.testBit k) fits
              simp only [Nat.testBit_and,leftOff,Bool.and_false] at sOff
              simp [leftOff,sOff.symm]
          refine List.mem_map.mpr ⟨r,ih fuel _ (by omega) nextBound hr,?_⟩
          simp [Nat.shiftLeft_eq]
        · have f : Nat.beq (s &&& left) s = false := Bool.eq_false_iff.mpr
              (fun e => fits (Nat.eq_of_beq_eq_true e))
          simp [f] at choice
      · rw [if_neg on]
        apply ih (fuel+1) left (by omega)
        intro k hk
        rcases Nat.eq_or_lt_of_le hk with rfl|high
        · exact Bool.eq_false_iff.mpr on
        · exact bounded k high

#print axioms enumerate_to_pivot
end ScalesSearch.Exact
