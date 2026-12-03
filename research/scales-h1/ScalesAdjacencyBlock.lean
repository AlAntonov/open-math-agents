import ScalesBroadcast
import ScalesRelativeSlices
import ScalesPairBlocks

namespace ScalesSearch.Orbit
open Fast Move MatrixProduct

def band (n x : Nat) := Nat.land x (Nat.sub (Nat.shiftLeft 1 n) 1)
def flipped (n x : Nat) := band n (Nat.xor (Nat.sub (Nat.shiftLeft 1 n) 1) x)

theorem band_lt (n x) : band n x < 2^n :=
  lt_of_le_of_lt Nat.and_le_right (by simp [Nat.shiftLeft_eq]; have := Nat.two_pow_pos n; omega)

theorem band_read {n j} (x : Nat) (hj : j<n) : (band n x).testBit j = x.testBit j := by
  simp [band,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,hj]

theorem flipped_read {n j} (x : Nat) (hj : j<n) : (flipped n x).testBit j = !x.testBit j := by
  simp [flipped,band_read _ hj,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.shiftLeft_eq,hj]

def slotBlock (width height scatter select : Nat) (masks views : Nat → Nat) (j : Nat) :=
  let m := band height (masks j)
  bif Nat.beq m 0 then 0 else broadcast scatter select m (flipped width (views j))

def combineSlots (f : Nat → Nat) (length : Nat) : Nat :=
  Nat.rec 0 (fun k prev => Nat.lor (f k) prev) length

theorem combine_hit {f n k} (yes : (combineSlots f n).testBit k = true) : ∃ j, (f j).testBit k = true := by
  induction n with
  | zero => simp [combineSlots] at yes
  | succ n ih =>
    change ((f n) ||| combineSlots f n).testBit k = true at yes
    rw [Nat.testBit_or,Bool.or_eq_true] at yes
    exact yes.elim (fun h => ⟨n,h⟩) ih

def blockedRegion (view : Nat → Nat → Nat) (r start n d : Nat) (rel : Sym) (slots := 422) :=
  let w := count d
  combineSlots (slotBlock w n (stripes (w-1) n) (stripes w n)
    (fun k => Nat.shiftRight (members r k) start)
    (fun k => view d (actIdx (wordOf rel) (expandId r k)))) slots

theorem fold_member_bit {xs : List Nat} {f : Nat → Nat} {p j base : Nat}
    (yes : (xs.foldr (fun i acc => Nat.land (f i) acc) base).testBit j = true)
    (mem : p ∈ xs) : (f p).testBit j = true := by
  induction xs with
  | nil => simp at mem
  | cons i xs ih =>
    change ((f i) &&& _).testBit j = true at yes
    rw [Nat.testBit_and,Bool.and_eq_true] at yes
    rcases List.mem_cons.mp mem with eq | rem
    · exact eq ▸ yes.1
    · exact ih yes.2 rem

theorem region_clear {view r start n d rel i j slots} (membersOk : ValidMembers r)
    (size : n ≤ count d-1) (row : i<n) (col : j<count d)
    (edge : (canonicalSlice view r (start+i) d rel).testBit j = true) :
    (blockedRegion view r start n d rel slots).testBit (i*count d+j) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨k,hit⟩ := combine_hit yes
  let m := band n (members r k >>> start)
  change (bif Nat.beq m 0 then 0 else _).testBit _ = true at hit
  by_cases zero : Nat.beq m 0 = true
  · simp [zero] at hit
  · simp only [Bool.eq_false_iff.mpr zero,cond_false] at hit
    have bnd : flipped (count d) (view d (actIdx (wordOf rel) (expandId r k))) < 2^(count d) :=
      band_lt _ _
    rw [broadcast_bit size row col (band_lt n ((members r k).shiftRight start)) bnd,Bool.and_eq_true] at hit
    have src : (members r k).testBit (start+i) = true := by
      simpa [m,band_read _ row,Nat.testBit_shiftRight,Nat.add_comm] using hit.1
    have v := fold_member_bit edge (membersOk k (start+i) src)
    have bad := hit.2
    rw [flipped_read _ col] at bad
    simp [v] at bad

#print axioms region_clear
end ScalesSearch.Orbit
