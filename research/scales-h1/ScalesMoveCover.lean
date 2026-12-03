import ScalesMoveTests
import ScalesCoverTransport
import Mathlib.Tactic.FinCases

/-! Every generator takes an indexed cover of a heavy line to an indexed cover of its image. -/
namespace ScalesSearch.Move
open Fast Finset

theorem checked (g : Generator) (i : Nat) (bound : i<2806) : pencilCheck g.val i = true := by
  apply allNat_read _ bound
  fin_cases g
  · exact checked0
  · exact checked1
  · exact checked2

theorem slot_inv (g : Generator) (k : Nat) : position g.val (position g.val k) = k := by
  by_cases small : k < 84
  · exact (by decide +kernel : ∀ (t : Generator) (j : Fin 84),
        position t.val (position t.val j.val) = j.val) g ⟨k,small⟩
  · simp [position,small]

theorem index_spec (g : Generator) {i : Nat} (bound : i<2806) :
    index g.val i < 2806 ∧ index g.val (index g.val i) = i ∧
      kindAt (index g.val i) = kind g.val (kindAt i) ∧
      push (position g.val) (shapeAt i) = shapeAt (index g.val i) := by
  have h := checked g i bound
  simp only [pencilCheck,Bool.and_eq_true] at h
  exact ⟨Nat.blt_eq.mp h.1.1.1,Nat.eq_of_beq_eq_true h.1.1.2,
    Nat.eq_of_beq_eq_true h.1.2,Nat.eq_of_beq_eq_true h.2⟩

theorem root_move (g : Generator) (v : Fin 8) :
    push (position g.val) (rootMask v.val) = rootMask (heavy g.val v.val) := by
  exact (by decide +kernel : ∀ (t : Generator) (u : Fin 8),
    push (position t.val) (rootMask u.val) = rootMask (heavy t.val u.val)) g v

theorem transport_line (g : Generator) (v : Fin 8) (chosen : Finset Nat)
    (bound : ∀ i ∈ chosen, i<2806) (cover : Exact.Covers shapeAt (rootMask v.val) chosen) :
    Exact.Covers shapeAt (rootMask (heavy g.val v.val)) (chosen.image (index g.val)) := by
  have inverse := slot_inv g
  apply cover.transport (index g.val) (position g.val) (fun j => ⟨_,inverse j⟩)
  · intro i hi k
    rw [← (index_spec g (bound i hi)).2.2.2]
    exact push_read (Function.LeftInverse.injective inverse) _ _
  · intro k
    rw [← root_move g v]
    exact push_read (Function.LeftInverse.injective inverse) _ _

#print axioms transport_line
end ScalesSearch.Move
