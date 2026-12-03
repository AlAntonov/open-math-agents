import ScalesOrbitViews

/-! A pair of incidence rows excludes every state assigning both to another pencil. -/
namespace ScalesSearch.Orbit
open Fast

def slotNumber (r p : Nat) := bif Nat.blt p 70 then p else Nat.add 70 (Nat.sub p (privateStart r))

def sharedSlot (r j : Nat) :=
  bif Nat.blt (expandId r j) 2806 then members r j else 0

def unionWith (f : Nat → Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun j a => Nat.lor (f j) a) 0

theorem union_hit (f : Nat → Nat) (xs : List Nat) {i : Nat}
    (h : (unionWith f xs).testBit i = true) : ∃ j ∈ xs, (f j).testBit i = true := by
  induction xs with
  | nil => simp [unionWith] at h
  | cons j xs ih =>
    change (f j ||| unionWith f xs).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit|old
    · exact ⟨j,List.mem_cons_self,hit⟩
    · obtain ⟨k,mem,yes⟩ := ih old
      exact ⟨k,List.mem_cons_of_mem _ mem,yes⟩

def shared (r u v : Nat) :=
  unionWith (sharedSlot r) (setBits (Nat.land (lineRow r u) (lineRow r v)))

def pairUnion (f : Nat → Nat → Nat) (xs : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun k tail prev => Nat.lor (unionWith (f k) tail) prev) xs

theorem pair_hit (f : Nat → Nat → Nat) (xs : List Nat) (unique : xs.Nodup) {i : Nat}
    (yes : (pairUnion f xs).testBit i = true) : ∃ u ∈ xs, ∃ v ∈ xs, u≠v ∧ (f u v).testBit i = true := by
  induction xs with
  | nil => simp [pairUnion] at yes
  | cons k xs ih =>
    change (unionWith (f k) xs ||| pairUnion f xs).testBit i = true at yes
    rw [Nat.testBit_or,Bool.or_eq_true] at yes
    rcases yes with first|old
    · obtain ⟨v,mem,hit⟩ := union_hit _ _ first
      exact ⟨k,List.mem_cons_self,v,List.mem_cons_of_mem _ mem,fun e => unique.notMem (e ▸ mem),hit⟩
    · obtain ⟨u,mu,v,mv,ne,hit⟩ := ih unique.of_cons old
      exact ⟨u,List.mem_cons_of_mem _ mu,v,List.mem_cons_of_mem _ mv,ne,hit⟩

def pairAllowed (pairs : Nat → Nat → Nat) (r p : Nat) : Nat :=
  let full := Nat.sub (Nat.shiftLeft 1 (count r)) 1
  let bad := pairUnion pairs (setBits (rowsOf p))
  Nat.lor (Nat.xor full (Nat.land full bad)) (members r (slotNumber r p))

theorem slot_expand (r : Fin 2) (j : Nat) : slotNumber r.val (expandId r.val j) = j := by
  have base := (by decide +kernel : ∀ s : Fin 2, 70 ≤ privateStart s.val) r
  by_cases small : j<70
  · simp [expandId,slotNumber,Nat.blt_eq.mpr small]
  · have no := Bool.eq_false_iff.mpr (fun e => small (Nat.blt_eq.mp e))
    have q : Nat.blt (privateStart r.val+(j-70)) 70 = false :=
      Bool.eq_false_iff.mpr (fun e => by have := Nat.blt_eq.mp e; omega)
    simp only [expandId,no,cond_false,slotNumber]
    change (bif Nat.blt (privateStart r.val+(j-70)) 70 then _ else 70+((privateStart r.val+(j-70))-privateStart r.val)) = j
    rw [q]
    simp only [cond_false,Nat.add_sub_cancel_left]
    omega

theorem pairAllowed_sound {r : Fin 2} {p i : Nat} (bp : p<2806) (bi : i<count r.val)
    (pairs : Nat → Nat → Nat)
    (accurate : ∀ u v, (pairs u v).testBit i = true → (shared r.val u v).testBit i = true)
    (rowInj : ∀ a b, a<2806 → b<2806 → rowsOf a=rowsOf b → a=b)
    (member : ValidMembers r.val) (row : ValidRows r.val)
    (compatible : ∀ q ∈ (rep r.val i).ids, MayShare (rowsOf p) (rowsOf q)) :
    (pairAllowed pairs r.val p).testBit i = true := by
  let bad := pairUnion pairs (setBits (rowsOf p))
  by_cases hit : bad.testBit i = true
  · obtain ⟨u,hu,v,hv,ne,edge⟩ := pair_hit pairs _ (setBits_nodup _) hit
    obtain ⟨j,atPair,hj⟩ := union_hit _ _ (accurate u v edge)
    have both := mem_setBits_iff.mp atPair
    change ((lineRow r.val u) &&& (lineRow r.val v)).testBit j = true at both
    rw [Nat.testBit_and,Bool.and_eq_true] at both
    by_cases small : Nat.blt (expandId r.val j) 2806 = true
    · have jm : (members r.val j).testBit i = true := by simpa only [sharedSlot,small,cond_true] using hj
      rcases compatible _ (member j i jm) with same|unique
      · have eq := rowInj _ _ bp (Nat.blt_eq.mp small) same
        have diag : (members r.val (slotNumber r.val p)).testBit i = true := by
          rwa [eq,slot_expand]
        simp [pairAllowed,Nat.testBit_or,diag]
      · exact (ne (unique u v (mem_setBits_iff.mp hu) (row u j both.1)
          (mem_setBits_iff.mp hv) (row v j both.2))).elim
    · simp [sharedSlot,Bool.eq_false_iff.mpr small] at hj
  · have off := Bool.eq_false_iff.mpr hit
    change (((((1 <<< count r.val)-1) ^^^ (((1 <<< count r.val)-1) &&& bad)) ||| _).testBit i) = true
    simp [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,bi,off]

#print axioms pairAllowed_sound
end ScalesSearch.Orbit
