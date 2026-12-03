import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup

/-! Iterate over the occupied positions of a large natural number in the kernel. -/
namespace ScalesSearch.Fast

def descending (fuel mask : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun _ next x => bif Nat.beq x 0 then [] else
      let j := Nat.log2 x
      j :: next (Nat.xor x (Nat.shiftLeft 1 j))) fuel mask

def setBits (mask : Nat) := (descending (mask.log2+1) mask).reverse

theorem mem_descending {fuel mask : Nat} (bound : mask < 2^fuel) {i : Nat}
    (yes : mask.testBit i = true) : i ∈ descending fuel mask := by
  induction fuel generalizing mask with
  | zero =>
    have z : mask=0 := by simpa using bound
    simp [z] at yes
  | succ n ih =>
    have nz : mask ≠ 0 := fun h => by simp [h] at yes
    have b : Nat.beq mask 0 = false := Bool.eq_false_iff.mpr (fun h => nz (Nat.eq_of_beq_eq_true h))
    simp only [descending,b,cond_false,List.mem_cons]
    by_cases top : i=mask.log2
    · exact Or.inl top
    · apply Or.inr
      change i ∈ descending n (mask ^^^ (1 <<< mask.log2))
      apply ih
      · apply Nat.lt_pow_two_of_testBit
        intro k hk
        rw [Nat.testBit_xor]
        have log_le : mask.log2 ≤ n := by
          have h := Nat.ge_two_pow_of_testBit (Nat.testBit_log2 nz)
          by_contra bad
          have := Nat.pow_le_pow_right (by decide : 0<2) (show n+1 ≤ mask.log2 by omega)
          omega
        by_cases eq : mask.log2=k
        · subst k
          simp [Nat.shiftLeft_eq,Nat.testBit_log2 nz]
        · have hi : mask < 2^k := lt_of_lt_of_le ((Nat.log2_eq_iff nz).mp rfl).2
              (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
          simp [Nat.testBit_lt_two_pow hi,Nat.shiftLeft_eq,eq]
      · simp [Nat.testBit_xor,yes,Nat.shiftLeft_eq,Ne.symm top]

theorem mem_setBits {mask i : Nat} (yes : mask.testBit i = true) : i ∈ setBits mask := by
  have nz : mask ≠ 0 := fun h => by simp [h] at yes
  exact List.mem_reverse.mpr (mem_descending ((Nat.log2_eq_iff nz).mp rfl).2 yes)

theorem descending_only {fuel mask i : Nat} (mem : i ∈ descending fuel mask) : mask.testBit i = true := by
  induction fuel generalizing mask with
  | zero => simp [descending] at mem
  | succ n ih =>
    by_cases z : mask=0
    · simp [z,descending] at mem
    have nz : Nat.beq mask 0 = false := Bool.eq_false_iff.mpr (fun e => z (Nat.eq_of_beq_eq_true e))
    simp only [descending,nz,cond_false,List.mem_cons] at mem
    by_cases eq : i = mask.log2
    · exact eq ▸ Nat.testBit_log2 z
    have yes := ih (mask:=mask ^^^ (1 <<< mask.log2)) (mem.resolve_left eq)
    simpa [Nat.testBit_xor,Nat.shiftLeft_eq,Ne.symm eq] using yes

theorem mem_setBits_iff {mask i : Nat} : i ∈ setBits mask ↔ mask.testBit i = true :=
  ⟨fun h => descending_only (List.mem_reverse.mp h),mem_setBits⟩

theorem descending_nodup (n m : Nat) : (descending n m).Nodup := by
  induction n generalizing m with
  | zero => simp [descending]
  | succ n ih =>
    by_cases stop : Nat.beq m 0 = true
    · simp [descending,stop]
    have nz : m ≠ 0 := fun e => by simp [e] at stop
    simp only [descending,Bool.eq_false_iff.mpr stop,cond_false,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro h
    have hit := descending_only (mask:=m ^^^ (1 <<< m.log2)) (fuel:=n) h
    simp [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_log2 nz] at hit

theorem setBits_nodup (m : Nat) : (setBits m).Nodup := by
  exact List.nodup_reverse.mpr (descending_nodup (m.log2+1) m)

#print axioms mem_setBits
end ScalesSearch.Fast
