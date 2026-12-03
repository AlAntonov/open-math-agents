import ScalesAdjacencyBlock
import ScalesPointAtlas

namespace ScalesSearch.Orbit
open Fast Move

structure Region where
  source : Nat
  page : Nat
  target : Nat
  relative : Sym
  bits : Nat
  valid : bits = blockedRegion pointAtlas source (page*256) 256 target relative

def makeRegion (r page d : Nat) (s : Sym)
    (raw : {z : Nat // z = blockedRegion pointAtlas r (page*256) 256 d s} := by
      refine ⟨?value,?eq⟩
      case eq => conv => rhs; whnf) : Region := ⟨r,page,d,s,raw.val,raw.property⟩

def regionKey (r page d : Nat) (s : Sym) := ((r*5+page)*2+d)*16+s.val
def regionRead (lookup : Nat → Region) (r i d : Nat) (s : Sym) :=
  let page := i/256
  let a := lookup (regionKey r page d s)
  bif Nat.beq a.source r && Nat.beq a.page page && Nat.beq a.target d && Nat.beq a.relative.val s.val
  then flipped (count d) (field (count d) a.bits (i%256))
  else Nat.sub (Nat.shiftLeft 1 (count d)) 1

theorem raw_field_bit {w j : Nat} (b k : Nat) (col : j<w) :
    (field w b k).testBit j = b.testBit (k*w+j) := by
  change (band w (b >>> (w*k))).testBit j = _
  rw [band_read _ col,Nat.testBit_shiftRight]
  simp [Nat.mul_comm,Nat.add_comm]

theorem region_sound (lookup : Nat → Region) (r : Fin 2) (i d : Nat) (s : Sym) (j : Nat) (col : j<count d)
    (edge : (canonicalSlice pointAtlas r.val i d s).testBit j = true) :
    (regionRead lookup r.val i d s).testBit j = true := by
  let a := lookup (regionKey r.val (i/256) d s)
  by_cases check : (Nat.beq a.source r.val && Nat.beq a.page (i/256) && Nat.beq a.target d && Nat.beq a.relative.val s.val) = true
  · change (bif _ then flipped (count d) (field (count d) a.bits (i%256)) else _).testBit j = true
    rw [check]
    simp only [cond_true,flipped_read _ col,raw_field_bit _ _ col]
    simp only [Bool.and_eq_true] at check
    rw [a.valid,Nat.eq_of_beq_eq_true check.1.1.1,Nat.eq_of_beq_eq_true check.1.1.2,
      Nat.eq_of_beq_eq_true check.1.2,Fin.ext (Nat.eq_of_beq_eq_true check.2)]
    have sz : 256 ≤ count d-1 := by cases e : Nat.beq d 0 <;> simp [count,e]
    have eq : i/256*256+i%256=i := by omega
    rw [region_clear (member_correct r) sz (Nat.mod_lt i (by decide)) col (eq.symm ▸ edge)]
    rfl
  · change (bif _ then _ else ((1 <<< count d)-1)).testBit j = true
    rw [Bool.eq_false_iff.mpr check]
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,col]

#print axioms region_sound
end ScalesSearch.Orbit
