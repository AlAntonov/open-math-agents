import ScalesSparseSlices
import ScalesRealClique

namespace ScalesSearch.Orbit
open Fast Move

def Submask (a b : Nat) := ∀ k, a.testBit k = true → b.testBit k = true

theorem Submask.lor {a b c d} (x : Submask a b) (y : Submask c d) : Submask (a ||| c) (b ||| d) := by
  intro k on
  simp only [Nat.testBit_or,Bool.or_eq_true] at on ⊢
  exact Or.imp (x k) (y k) on

theorem Submask.shift {a b} (h : Submask a b) (n : Nat) : Submask (a <<< n) (b <<< n) := by
  intro k on
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true] at on ⊢
  exact ⟨on.1,h _ on.2⟩

theorem glue_mono (w : Nat) {a b : Nat → Nat} (incl : ∀ t, Submask (a t) (b t)) :
    Submask (glue w a) (glue w b) :=
  (incl 0).lor (((incl 1).shift w).lor (((incl 2).shift (w*2)).lor ((incl 3).shift (w*3))))

theorem andFold_le {xs : List Nat} {f : Nat → Nat} (base : Nat) :
    xs.foldr (fun k acc => Nat.land (f k) acc) base ≤ base := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.and_le_right.trans ih

theorem Coordinates.sliceClique {T} (c : Coordinates T) {read : Nat → Nat → Nat → Sym → Nat}
    (sound : ∀ (r : Fin 2) (i d : Nat) (s : Sym) (j : Nat), j<count d →
      (canonicalSlice pointAtlas r.val i d s).testBit j = true → (read r.val i d s).testBit j = true) :
    Domains.Clique (graphOfSlices read) c.tuple := by
  intro u v uv
  have br : sourceOf u.val<2 := (by decide +kernel : ∀ z : Fin 8, sourceOf z.val<2) u
  have dec := number_decode (t:=(c.label u).val) (c.bound u)
  have inc : Submask (coordGraph pointAtlas u (c.tuple u) v) (graphOfSlices read u (c.tuple u) v) := by
    apply glue_mono
    intro t j on
    change (edgeSlice pointAtlas u.val (numberT u.val (c.tuple u)) (numberI u.val (c.tuple u)) v.val t).testBit j = true at on
    rw [show numberI u.val (c.tuple u)=_ from dec.2,edge_relative _ _ _ _ _ _
      (fun _ h => rep_bounds ⟨_,br⟩ (c.bound u) h)] at on
    have bnd : canonicalSlice pointAtlas (sourceOf u.val) (c.rank u) (sourceOf v.val) (relativeSym
        (orientation u.val (numberT u.val (c.tuple u))) (orientation v.val t)) < 2^(count (sourceOf v.val)) :=
      lt_of_le_of_lt (andFold_le _) (by simp [Nat.shiftLeft_eq])
    have low : j < count (sourceOf v.val) := by
      by_contra bad
      have fact := Nat.ge_two_pow_of_testBit on
      have powers := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt bad)
      omega
    change (read _ (numberI u.val (c.tuple u)) _ _).testBit j = true
    rw [show numberI u.val (c.tuple u)=_ from dec.2]
    exact sound ⟨_,br⟩ _ _ _ _ low on
  exact inc _ (c.clique atlas_views u v uv)

#print axioms Coordinates.sliceClique
end ScalesSearch.Orbit
