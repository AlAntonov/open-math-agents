import ScalesOrbitData

namespace ScalesSearch.Orbit
open Fast

def maskFields (f : Nat → Nat) (w len start : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ prev i =>
    Nat.lor (Nat.land (f i) (Nat.sub (Nat.shiftLeft 1 w) 1))
      (Nat.shiftLeft (prev (Nat.succ i)) w)) len start

theorem maskFields_bit {f : Nat → Nat} {w len start j k : Nat} (hj : j<len) (hk : k<w) :
    (maskFields f w len start).testBit (w*j+k) = (f (start+j)).testBit k := by
  induction len generalizing start j with
  | zero => omega
  | succ n ih =>
    change (((f start) &&& ((1 <<< w)-1)) ||| (maskFields f w n (start+1) <<< w)).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_and]
    cases j with
    | zero =>
      have mask : (((1 <<< w)-1 : Nat).testBit k) = true := by
        simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hk]
      simp [Nat.testBit_shiftLeft,mask,Nat.not_le.mpr hk]
    | succ j =>
      have lo : w ≤ w*(j+1)+k := by rw [Nat.mul_succ]; omega
      have idx : w*(j+1)+k-w = w*j+k := by rw [Nat.mul_succ]; omega
      simp only [Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,idx]
      have off : (((1 <<< w)-1 : Nat).testBit (w*(j+1)+k)) = false := by
        simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,Nat.not_lt.mpr lo]
      rw [off,Bool.and_false,Bool.false_or,ih (by omega)]
      congr 2
      omega

theorem field_bit {f : Nat → Nat} {w len start j k : Nat} (hj : j<len) (hk : k<w) :
    (field w (maskFields f w len start) j).testBit k = (f (start+j)).testBit k := by
  have ones : (((1 <<< w)-1 : Nat).testBit k) = true := by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hk]
  change (((maskFields f w len start >>> (w*j)) &&& ((1 <<< w)-1)).testBit k) = _
  rw [Nat.testBit_and,ones,Bool.and_true,Nat.testBit_shiftRight]
  simpa only [Nat.add_comm k] using maskFields_bit (f:=f) (start:=start) hj hk
end ScalesSearch.Orbit
