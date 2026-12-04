import ScalesMatrixProduct

/-! Broadcast a target mask to selected rows of a packed adjacency matrix. -/
namespace ScalesSearch.MatrixProduct

theorem repeat_bit {s n a i j : Nat} (small : a < 2^s) (row : i<n) (col : j<s) :
    ((stripes s n)*a).testBit (i*s+j) = a.testBit j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [stripes,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ small]
    cases i with
    | zero => simpa [col]
    | succ i =>
      have big : s ≤ (i+1)*s+j := by rw [Nat.succ_mul]; omega
      have idx : (i+1)*s+j-s = i*s+j := by rw [Nat.succ_mul]; omega
      simpa only [if_neg (Nat.not_lt.mpr big),idx] using ih (i:=i) (by omega)

theorem outer_bit {s n a b i j : Nat} (pos : 0<s) (row : i<n) (col : j<s)
    (small : b < 2^s) :
    ((a &&& stripes s n)*b).testBit (i*s+j) = (a.testBit (i*s) && b.testBit j) := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    rw [split_stripes pos,Nat.add_mul,Nat.mul_assoc]
    have low : (a &&& 1)*b < 2^s := lt_of_le_of_lt
      (by simpa using Nat.mul_le_mul_right b (Nat.and_le_right : a &&& 1 ≤ 1)) small
    rw [Nat.testBit_two_pow_mul_add _ low]
    cases i with
    | zero =>
      by_cases has : a.testBit 0 = true
      · have m := Nat.mod_two_eq_one_iff_testBit_zero.mpr has
        simpa [col,m,has]
      · have m : a%2=0 := by
          have bnd := Nat.mod_lt a (by decide : 0<2)
          have : a%2≠1 := fun h => has (Nat.mod_two_eq_one_iff_testBit_zero.mp h)
          omega
        simp [col,m,Bool.eq_false_iff.mpr has]
    | succ i =>
      have big : s ≤ (i+1)*s+j := by rw [Nat.succ_mul]; omega
      have idx : (i+1)*s+j-s = i*s+j := by rw [Nat.succ_mul]; omega
      rw [if_neg (Nat.not_lt.mpr big),idx,ih (i:=i) (by omega)]
      simp [Nat.testBit_shiftRight,Nat.succ_mul,Nat.add_comm]

def broadcast (scatter select members mask : Nat) :=
  Nat.mul (Nat.land (Nat.mul scatter members) select) mask

theorem broadcast_bit {w n m b i j : Nat} (size : n ≤ w-1) (irow : i<n) (jcol : j<w)
    (members : m < 2^n) (bounded : b < 2^w) :
    (broadcast (stripes (w-1) n) (stripes w n) m b).testBit (i*w+j) =
      (m.testBit i && b.testBit j) := by
  have pos : 0<w := by omega
  change (((stripes (w-1) n*m) &&& stripes w n)*b).testBit _ = _
  rw [outer_bit pos irow jcol bounded]
  have idx : i*w = i*(w-1)+i := by
    conv => lhs; rw [show w=(w-1)+1 by omega,Nat.mul_add,Nat.mul_one]
  rw [idx,repeat_bit (lt_of_lt_of_le members (Nat.pow_le_pow_right (by decide) size)) irow (by omega)]

#print axioms broadcast_bit
end ScalesSearch.MatrixProduct
