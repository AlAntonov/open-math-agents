import ScalesOrbitMembers
import ScalesCliqueSearch

/-! A rejected state contains a second pencil with two distinct common lines. -/
namespace ScalesSearch.Orbit
open Fast

def ValidMembers (r : Nat) : Prop := ∀ j i, (members r j).testBit i = true →
  expandId r j ∈ (rep r i).ids

def ValidRows (r : Nat) : Prop := ∀ k j, (lineRow r k).testBit j = true →
  (rowsOf (expandId r j)).testBit k = true

def MayShare (a b : Nat) : Prop := a = b ∨
  ∀ u v, a.testBit u = true → b.testBit u = true → a.testBit v = true → b.testBit v = true → u=v

private theorem seen_read (r : Nat) (ks : List Nat) {j : Nat}
    (h : (track r ks).1.testBit j = true) : ∃ k ∈ ks, (lineRow r k).testBit j = true := by
  induction ks with
  | nil => simp [track] at h
  | cons k ks ih =>
    change ((track r ks).1 ||| lineRow r k).testBit j = true at h
    simp only [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨t,mt,yes⟩ := ih h
      exact ⟨t,List.mem_cons_of_mem _ mt,yes⟩
    · exact ⟨k,List.mem_cons_self,h⟩

private theorem two_rows (r : Nat) (ks : List Nat) {j : Nat} (nodup : ks.Nodup)
    (h : (track r ks).2.testBit j = true) :
    ∃ u ∈ ks, ∃ v ∈ ks, u≠v ∧ (lineRow r u).testBit j = true ∧ (lineRow r v).testBit j = true := by
  induction ks with
  | nil => simp [track] at h
  | cons k ks ih =>
    change ((track r ks).2 ||| ((track r ks).1 &&& lineRow r k)).testBit j = true at h
    simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨a,b⟩
    · obtain ⟨u,mu,v,mv,ne,hu,hv⟩ := ih nodup.of_cons h
      exact ⟨u,List.mem_cons_of_mem _ mu,v,List.mem_cons_of_mem _ mv,ne,hu,hv⟩
    · obtain ⟨u,mu,yes⟩ := seen_read r ks a
      exact ⟨k,List.mem_cons_self,u,List.mem_cons_of_mem _ mu,
        fun eq => nodup.notMem (eq ▸ mu),b,yes⟩

private theorem blocked_read (r p i : Nat) (js : List Nat) (h :
    (js.foldr (fun j a => bif Nat.beq (rowsOf (expandId r j)) (rowsOf p) then a
      else Nat.lor (members r j) a) 0).testBit i = true) :
    ∃ j ∈ js, rowsOf (expandId r j) ≠ rowsOf p ∧ (members r j).testBit i = true := by
  induction js with
  | nil => simp at h
  | cons j js ih =>
    simp only [List.foldr_cons] at h
    cases e : Nat.beq (rowsOf (expandId r j)) (rowsOf p) with
    | true =>
      rw [e] at h
      obtain ⟨t,mt,yes⟩ := ih h
      exact ⟨t,List.mem_cons_of_mem _ mt,yes⟩
    | false =>
      rw [e] at h
      change (members r j ||| _).testBit i = true at h
      simp only [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · have different : rowsOf (expandId r j) ≠ rowsOf p := by
          intro same
          rw [same,Nat.beq_refl] at e
          cases e
        exact ⟨j,List.mem_cons_self,different,h⟩
      · obtain ⟨t,mt,yes⟩ := ih h
        exact ⟨t,List.mem_cons_of_mem _ mt,yes⟩

theorem allowed_sound {r p i : Nat} (bounded : i<count r) (membership : ValidMembers r)
    (row : ValidRows r) (live : ∀ q ∈ (rep r i).ids, MayShare (rowsOf p) (rowsOf q)) :
    (allowed r p).testBit i = true := by
  let js := setBits (conflicts r p)
  let bad := js.foldr (fun j a => bif Nat.beq (rowsOf (expandId r j)) (rowsOf p)
    then a else Nat.lor (members r j) a) 0
  have off : bad.testBit i = false := Bool.eq_false_iff.mpr (by
    intro yes
    obtain ⟨j,mj,diff,hit⟩ := blocked_read r p i js yes
    obtain ⟨u,mu,v,mv,ne,hu,hv⟩ := two_rows r (setBits (rowsOf p)) (setBits_nodup _)
      (mem_setBits_iff.mp mj)
    obtain eq|one := live _ (membership j i hit)
    · exact diff eq.symm
    · exact ne (one u v (mem_setBits_iff.mp mu) (row u j hu) (mem_setBits_iff.mp mv) (row v j hv)))
  change (((1 <<< count r)-1) ^^^ (((1 <<< count r)-1) &&& bad)).testBit i = true
  simp [Nat.testBit_xor,Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,bounded,off]

#print axioms allowed_sound
end ScalesSearch.Orbit
