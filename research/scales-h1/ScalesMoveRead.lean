import ScalesMoveData
import Mathlib.Data.Fintype.Fin

/-! Push a bit set through an injective change of positions. -/
namespace ScalesSearch.Move
open Fast

def push (f : Nat → Nat) (m : Nat) : Nat :=
  (setBits m).foldr (fun i a => Nat.lor (Nat.shiftLeft 1 (f i)) a) 0

private theorem fold_read (f : Nat → Nat) (xs : List Nat) (k : Nat) :
    (xs.foldr (fun i a => Nat.lor (Nat.shiftLeft 1 (f i)) a) 0).testBit k = true ↔
      ∃ i ∈ xs, f i = k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    change ((1 <<< f i) ||| _).testBit k = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow,decide_eq_true_eq,List.mem_cons]
    constructor
    · rintro (h|⟨j,mem,eq⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨j,Or.inr mem,eq⟩
    · rintro ⟨j,h,eq⟩
      rcases h with rfl|mem
      · exact Or.inl eq
      · exact Or.inr ⟨j,mem,eq⟩

theorem push_read {f : Nat → Nat} (inj : Function.Injective f) (m k : Nat) :
    (push f m).testBit (f k) = m.testBit k := by
  apply Bool.eq_iff_iff.mpr
  rw [push,fold_read]
  constructor
  · rintro ⟨i,hi,eq⟩
    exact inj eq ▸ mem_setBits_iff.mp hi
  · intro yes
    exact ⟨k,mem_setBits yes,rfl⟩

def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun i prev => p i && prev) n

theorem allNat_read {p n} (h : allNat n p = true) {i} (lt : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (p n && allNat n p) = true at h
    simp only [Bool.and_eq_true] at h
    by_cases e : i=n
    · simpa [e] using h.1
    · exact ih h.2 (by omega)

def pencilCheck (g i : Nat) : Bool :=
  let j := index g i
  Nat.blt j 2806 && Nat.beq (index g j) i && Nat.beq (kindAt j) (kind g (kindAt i)) &&
    Nat.beq (push (position g) (shapeAt i)) (shapeAt j)

#print axioms push_read
end ScalesSearch.Move
