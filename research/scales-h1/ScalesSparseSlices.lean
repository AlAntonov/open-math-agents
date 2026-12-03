import ScalesRelativeSlices
import ScalesPointAtlas

namespace ScalesSearch.Orbit
open Fast Move

structure SingleSlice where
  source : Nat
  rank : Nat
  target : Nat
  relative : Sym
  bits : Nat
  valid : bits = canonicalSlice pointAtlas source rank target relative

def singleSlice (r i d : Nat) (s : Sym)
    (raw : {v : Nat // v = canonicalSlice pointAtlas r i d s} := by
      refine ⟨?value,?eq⟩
      case eq => conv => rhs; whnf) : SingleSlice :=
  ⟨r,i,d,s,raw.val,raw.property⟩

def sliceKey (r i d : Nat) (s : Sym) := ((r*1254+i)*2+d)*16+s.val
def sparseRead (lookup : Nat → SingleSlice) (r i d : Nat) (s : Sym) :=
  let a := lookup (sliceKey r i d s)
  bif Nat.beq a.source r && Nat.beq a.rank i && Nat.beq a.target d && Nat.beq a.relative.val s.val
  then a.bits else Nat.sub (Nat.shiftLeft 1 (count d)) 1

theorem sparse_hit (lookup : Nat → SingleSlice) {r i d : Nat} {s : Sym} {j : Nat}
    (bj : j<count d) (yes : (canonicalSlice pointAtlas r i d s).testBit j = true) :
    (sparseRead lookup r i d s).testBit j = true := by
  let a := lookup (sliceKey r i d s)
  by_cases hit : (Nat.beq a.source r && Nat.beq a.rank i && Nat.beq a.target d && Nat.beq a.relative.val s.val) = true
  · change (bif _ then a.bits else _).testBit j = true
    rw [hit]
    simp only [Bool.and_eq_true] at hit
    rw [show a.bits = canonicalSlice pointAtlas r i d s by
      rw [a.valid,Nat.eq_of_beq_eq_true hit.1.1.1,Nat.eq_of_beq_eq_true hit.1.1.2,
        Nat.eq_of_beq_eq_true hit.1.2,Fin.ext (Nat.eq_of_beq_eq_true hit.2)]]
    exact yes
  · change (bif _ then a.bits else ((1 <<< count d)-1)).testBit j = true
    rw [Bool.eq_false_iff.mpr hit]
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,bj]

def graphOfSlices (read : Nat → Nat → Nat → Sym → Nat) : Domains.Graph := fun u n v =>
  glue (domainSize v.val) fun t => read (sourceOf u.val) (numberI u.val n) (sourceOf v.val)
    (relativeSym (orientation u.val (numberT u.val n)) (orientation v.val t))

#print axioms sparse_hit
end ScalesSearch.Orbit
