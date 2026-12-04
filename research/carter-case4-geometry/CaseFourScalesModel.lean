import CaseFourScales
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace CaseFour.Scales
open ProfileTransport ProfileTransport.Carter

abbrev Q := {q : Fin 8 × Fin 8 // q.1 < q.2}
abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51

def pairs : List (Fin 8 × Fin 8) :=
  [(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(0,7),(0,4),(0,5),(0,6),
   (3,7),(5,7),(6,7),(3,4),(1,2),(0,1),(1,7),(0,2),(2,7),(0,3),(4,7),(3,5),
   (3,6),(4,5),(4,6),(5,6)]

def pair (i : Fin 28) : Q :=
  ⟨pairs[i.val]!, (by decide : ∀ j : Fin 28, (pairs[j.val]!).1 < (pairs[j.val]!).2) i⟩

def column (j : Fin 111) : P :=
  if h : j.val < 28 then .inl (.inl (pair ⟨j.val,h⟩))
  else if j.val < 60 then .inl (.inr
    (renumber scalesRows (Fin.ofNat 8 ((j.val-28)/4)), Fin.ofNat 4 (j.val-28)))
  else .inr ⟨j.val-60, by omega⟩

def incidence (a : Fin 8) : P → Bool
  | .inl (.inl q) => decide (a = q.val.1 ∨ a = q.val.2)
  | .inl (.inr x) => decide (a = x.1)
  | .inr _ => false

def support : P → Bool
  | .inl (.inl q) => !(0x3da1087 : Nat).testBit (scalesIndex q.val.1 q.val.2)
  | _ => false

private def index : P → Nat
  | .inl (.inl q) => pairs.idxOf q.val
  | .inl (.inr (b,i)) => 28 + 4 * scalesRows.idxOf b.val + i.val
  | .inr i => 60 + i.val

theorem column_injective : Function.Injective column := by
  have inverse : ∀ j : Fin 111, index (column j) = j.val := by decide +kernel
  intro i j eq
  exact Fin.ext ((inverse i).symm.trans ((congrArg index eq).trans (inverse j)))

def pointEquiv : Fin 111 ≃ P where
  toFun := column
  invFun p := Fin.ofNat 111 (index p)
  left_inv := by decide +kernel
  right_inv := by
    rintro ((q|⟨a,i⟩)|z)
    · exact (by decide +kernel : ∀ t : Q, column (Fin.ofNat 111 (index (.inl (.inl t)))) =
        .inl (.inl t)) q
    · exact (by decide +kernel : ∀ (b : Fin 8) (k : Fin 4),
        column (Fin.ofNat 111 (index (.inl (.inr (b,k))))) = .inl (.inr (b,k))) a i
    · exact (by decide +kernel : ∀ k : Fin 51,
        column (Fin.ofNat 111 (index (.inr k))) = .inr k) z

theorem fits : Fits (fun l p => incidence l p = true) (fun p => support p = true)
    pattern2_1.survivor := by
  refine ⟨renumber scalesRows,column,scalesRows_injective,fun _ _ h => column_injective h,?_,?_⟩
  · decide +kernel
  · decide +kernel

theorem fits_of_extension {L : Type} (inc : L → P → Prop) (s : P → Prop) (heavy : Fin 8 → L)
    (inj : Function.Injective heavy)
    (rows : ∀ a p, inc (heavy a) p ↔ incidence a p = true)
    (points : ∀ p, s p ↔ support p = true) : Fits inc s pattern2_1.survivor := by
  obtain ⟨r,c,hr,hc,hs,hbit⟩ := fits
  exact ⟨heavy ∘ r,c,fun i j h => hr i j (inj h),hc,
    fun j => (points _).trans (hs j),fun i j => (rows _ _).trans (hbit i j)⟩

#print axioms fits_of_extension
end CaseFour.Scales
