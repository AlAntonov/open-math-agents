import ScalesDisjointSearch
import ScalesPivotCover

/-! Filtering intersecting pencils preserves every completion of an exact cover. -/

namespace ScalesSearch.Fast

private theorem below_bit {a b i : Nat} (h : a &&& b = a) (yes : a.testBit i = true) :
    b.testBit i = true := by
  have eq := congrArg (fun n : Nat => n.testBit i) h
  simpa [Nat.testBit_and,yes] using eq

def BucketSound (v : Nat) := ∀ k j, (rawBucket v k).testBit j = true →
  (shapeAt (expandId v j)).testBit k = true

def Admits (v left available : Nat) := ∀ k j, (rawBucket v k).testBit j = true →
  (shapeAt (expandId v j)) &&& left = shapeAt (expandId v j) → available.testBit j = true

private theorem union_read (v : Nat) (ks : List Nat) {j : Nat}
    (h : (ks.foldr (fun k a => Nat.lor (rawBucket v k) a) 0).testBit j = true) :
    ∃ k ∈ ks, (rawBucket v k).testBit j = true := by
  induction ks with
  | nil => simp at h
  | cons k ks ih =>
    change ((rawBucket v k) ||| _).testBit j = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|rest
    · exact ⟨k,List.mem_cons_self,hit⟩
    · obtain ⟨t,mt,yes⟩ := ih rest
      exact ⟨t,List.mem_cons_of_mem _ mt,yes⟩

theorem admits_remove {v left available a : Nat} (correct : BucketSound v)
    (keeps : Admits v left available) (sub : a &&& left = a) :
    Admits v (left ^^^ a) (removeTouching v available a) := by
  intro k j slot fit
  let b := shapeAt (expandId v j)
  have away (t : Nat) (hb : b.testBit t = true) : left.testBit t = true ∧ a.testBit t = false := by
    have h := below_bit fit hb
    change (left ^^^ a).testBit t = true at h
    rw [Nat.testBit_xor] at h
    cases hl : left.testBit t <;> cases ha : a.testBit t <;> simp_all [below_bit sub]
  have before : b &&& left = b := by
    apply Nat.eq_of_testBit_eq
    intro t
    cases hb : b.testBit t <;> simp [Nat.testBit_and,hb,(fun h => (away t h).1)]
  have already := keeps k j slot before
  have free : (touching v a).testBit j = false := Bool.eq_false_iff.mpr (by
    intro yes
    obtain ⟨t,mem,hit⟩ := union_read v (setBits a) yes
    exact Bool.noConfusion ((mem_setBits_iff.mp mem).symm.trans (away t (correct t j hit)).2))
  change (available ^^^ (available &&& touching v a)).testBit j = true
  simp [Nat.testBit_xor,Nat.testBit_and,already,free]

theorem disjoint_covers (v : Nat) (correct : BucketSound v) (fuel left available : Nat)
    (keeps : Admits v left available) :
    Exact.pivotSearch (numericBucket v) fuel left ⊆ disjointSearch v fuel left available := by
  induction fuel generalizing left available with
  | zero => simp [Exact.pivotSearch,disjointSearch]
  | succ n ih =>
    by_cases empty : Nat.beq left 0 = true
    · simp [Exact.pivotSearch,disjointSearch,empty]
    have nz : Nat.beq left 0 = false := Bool.eq_false_iff.mpr empty
    simp only [Exact.pivotSearch,disjointSearch,nz,cond_false]
    intro x mem
    obtain ⟨_,entry,child⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp entry
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
    let p := shapeAt (expandId v s)
    change x ∈ (bif Nat.beq (Nat.land p left) p then _ else []) at child
    by_cases fit : Nat.beq (Nat.land p left) p = true
    · have included : p &&& left = p := Nat.eq_of_beq_eq_true fit
      have raw := mem_setBits_iff.mp hs
      have live := keeps _ _ raw included
      apply List.mem_flatMap.mpr
      refine ⟨s,mem_setBits (by change (available &&& rawBucket v left.log2).testBit s = true;
                                    simp [Nat.testBit_and,live,raw]),?_⟩
      simp only [fit,cond_true] at child
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp child
      change _ ∈ (bif Nat.beq (Nat.land p left) p then _ else [])
      rw [fit]
      exact List.mem_map.mpr ⟨r,ih _ _ (admits_remove correct keeps included) hr,rfl⟩
    · rw [Bool.eq_false_iff.mpr fit] at child
      exact (List.not_mem_nil child).elim

#print axioms disjoint_covers
end ScalesSearch.Fast
