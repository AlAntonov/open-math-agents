import CaseFourArchive
import CaseFourEarlyTable

namespace CaseFour.Packed
open CNF

def RootRange (a : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ c, earlyLook i = some c → LratBits.ClauseTrue a c

theorem RootRange.append {a lo mid hi} (l : RootRange a lo mid)
    (r : RootRange a mid hi) : RootRange a lo hi := by
  intro i hl hr
  by_cases h : i < mid
  · exact l i hl h
  · exact r i (Nat.le_of_not_gt h) hr

def checkRoots (i : Nat) : List Source → Bool
  | [] => true
  | z :: zs => (match earlyLook i with
      | none => true
      | some c => covers z c) && checkRoots (i+1) zs

private theorem clauseTrue_of_deny {a : Nat → Bool} :
    ∀ c, Deny a c → LratBits.ClauseTrue a c := by
  intro c
  induction c with
  | nil => exact False.elim
  | cons l c ih =>
    obtain ⟨v,b⟩ := l
    intro d
    by_cases h : a v = b
    · simp [LratBits.ClauseTrue,h]
    · have miss : a v = !b := by cases b <;> cases e : a v <;> simp_all
      have t := ih (d miss)
      simpa [LratBits.ClauseTrue,h] using t

theorem roots_of_check_frame {A} (N : NormalForm A) (H : FrameGeometry A) (i : Nat) (zs : List Source)
    (ok : checkRoots i zs = true) : RootRange (numericVal N) i (i+zs.length) := by
  induction zs generalizing i with
  | nil => intro j hj he; simp at he; omega
  | cons z zs ih =>
    simp only [checkRoots, Bool.and_eq_true] at ok
    obtain ⟨here,tail⟩ := ok
    intro j hlow hhigh c hit
    by_cases h : j = i
    · subst j
      simp only [hit] at here
      exact clauseTrue_of_deny c (source_deny_frame N H z c here)
    · exact ih (i+1) tail j (by omega) (by simp at hhigh; omega) c hit

theorem roots_of_check {A} (N : NormalForm A) (H : Plane A) (i : Nat) (zs : List Source)
    (ok : checkRoots i zs = true) : RootRange (numericVal N) i (i+zs.length) :=
  roots_of_check_frame N H.frameGeometry i zs ok

end CaseFour.Packed
