import Mathlib.Data.Nat.Bitwise

/-! A packed Boolean relation product. Each shared vertex contributes an outer product. -/
namespace ScalesSearch.MatrixProduct

def stripes (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^s * stripes s n + 1

theorem split_stripes {s : Nat} (pos : 0 < s) (n a : Nat) :
    a &&& stripes s (n+1) = 2^s * ((a >>> s) &&& stripes s n) + (a &&& 1) := by
  have one : 1 < 2^s := Nat.one_lt_two_pow (by omega)
  have low : a &&& 1 < 2^s := lt_of_le_of_lt Nat.and_le_right one
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,stripes,Nat.testBit_two_pow_mul_add _ one,Nat.testBit_two_pow_mul_add _ low]
  by_cases small : k < s
  · simp only [small,if_true,Nat.testBit_and]
  · simp [small,Nat.testBit_and,Nat.testBit_shiftRight,show s+(k-s)=k by omega]

theorem outer_hit {s n a b x z : Nat} (pos : 0<s) (row : x<n) (col : z<s)
    (bounded : b < 2^s) (active : a.testBit (x*s) = true) (hit : b.testBit z = true) :
    ((a &&& stripes s n) * b).testBit (x*s+z) = true := by
  induction n generalizing x a with
  | zero => omega
  | succ n ih =>
    rw [split_stripes pos,Nat.add_mul,Nat.mul_assoc]
    have small : (a &&& 1)*b < 2^s := lt_of_le_of_lt
      (by simpa using Nat.mul_le_mul_right b (Nat.and_le_right : a &&& 1 ≤ 1)) bounded
    rw [Nat.testBit_two_pow_mul_add _ small]
    cases x with
    | zero =>
      have yes : a%2=1 := Nat.mod_two_eq_one_iff_testBit_zero.mpr (by simpa using active)
      simpa [col,yes] using hit
    | succ x =>
      have large : ¬ (x+1)*s+z < s := by rw [Nat.succ_mul]; omega
      have idx : (x+1)*s+z-s = x*s+z := by rw [Nat.succ_mul]; omega
      rw [if_neg large,idx]
      apply ih (x:=x) (a:=a >>> s) (by omega)
      simpa [Nat.testBit_shiftRight,Nat.succ_mul,Nat.add_comm] using active

def multiply (n stride stripe low : Nat) (a b : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next col row => Nat.lor (Nat.mul (Nat.land col stripe) (Nat.land row low))
      (next (Nat.shiftRight col 1) (Nat.shiftRight row stride))) n a b

theorem multiply_hit {s height n a b x y z : Nat} (pos : 0<s) (row : x<height) (col : z<s)
    (middle : y<n) (first : a.testBit (x*s+y) = true) (second : b.testBit (y*s+z) = true) :
    (multiply n s (stripes s height) (2^s-1) a b).testBit (x*s+z) = true := by
  induction n generalizing y a b with
  | zero => omega
  | succ n ih =>
    change Nat.testBit (_ ||| _) (x*s+z) = true
    simp only [Nat.testBit_or,Bool.or_eq_true]
    cases y with
    | zero =>
      apply Or.inl
      apply outer_hit pos row col
      · exact lt_of_le_of_lt Nat.and_le_right (by have := Nat.two_pow_pos s; omega)
      · simpa using first
      · simpa [Nat.testBit_and,Nat.testBit_two_pow_sub_one,col] using second
    | succ y =>
      apply Or.inr
      apply ih (y:=y) (a:=a >>> 1) (b:=b >>> s) (by omega)
      · simpa [Nat.testBit_shiftRight,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using first
      · simpa [Nat.testBit_shiftRight,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using second

#print axioms multiply_hit
end ScalesSearch.MatrixProduct
