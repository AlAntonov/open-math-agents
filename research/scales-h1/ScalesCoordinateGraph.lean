import ScalesOrbitEdges
import ScalesDomainFilter

namespace ScalesSearch.Orbit
open Fast

def glue (w : Nat) (a : Nat → Nat) : Nat :=
  a 0 ||| ((a 1 <<< w) ||| ((a 2 <<< (w*2)) ||| (a 3 <<< (w*3))))

theorem glue_read (w : Nat) (a : Nat → Nat) (t : Fin 4) {i : Nat} (on : (a t.val).testBit i = true) :
    (glue w a).testBit (i+w*t.val) = true := by
  have shift (val k : Nat) (hit : val.testBit i = true) : (val <<< k).testBit (i+k) = true := by
    simp [Nat.testBit_shiftLeft,hit,Nat.le_add_left]
  fin_cases t
  · simp [glue,Nat.testBit_or] at on ⊢
    exact Or.inl on
  · have h := shift _ w on
    simp [glue,Nat.testBit_or,h]
  · have h := shift _ (w*2) on
    simp [glue,Nat.testBit_or,h]
  · have h := shift _ (w*3) on
    simp [glue,Nat.testBit_or,h]

def domainSize (v : Nat) := count (sourceOf v)
def number (v t i : Nat) := i + domainSize v*t
def numberT (v n : Nat) := n / domainSize v
def numberI (v n : Nat) := n % domainSize v

theorem number_decode {v t i : Nat} (hi : i<domainSize v) :
    numberT v (number v t i)=t ∧ numberI v (number v t i)=i := by
  have positive : 0 < domainSize v := by omega
  simp [numberT,numberI,number,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi]

def coordGraph (view : Nat → Nat → Nat) : Domains.Graph := fun u n v =>
  glue (domainSize v.val) (edgeSlice view u.val (numberT u.val n) (numberI u.val n) v.val)

theorem coordGraph_hit (view : Nat → Nat → Nat) {u v : Fin 8} {a b : Fin 4} {i j : Nat}
    (bi : i<domainSize u.val)
    (hit : (edgeSlice view u.val a.val i v.val b.val).testBit j = true) :
    (coordGraph view u (number u.val a.val i) v).testBit (number v.val b.val j) = true := by
  unfold coordGraph
  rw [(number_decode (t:=a.val) bi).1,(number_decode (t:=a.val) bi).2]
  exact glue_read _ _ b hit

#print axioms coordGraph_hit
end ScalesSearch.Orbit
