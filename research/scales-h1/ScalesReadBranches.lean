import ScalesCliqueSearch

/-! Visit the occupied bits, consuming a variable number of proof bytes per branch. -/
namespace ScalesSearch.Domains

def readBranches (step : Nat → Nat → Option Nat) (fuel : Nat) : Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Option Nat)
    (fun m tape => bif Nat.beq m 0 then some tape else none)
    (fun _ go m tape => bif Nat.beq m 0 then some tape else
      let i := m.log2
      (step i tape).bind (go (Nat.xor m (Nat.shiftLeft 1 i)))) fuel

theorem readBranches_proves {step : Nat → Nat → Option Nat} {fuel m tape rest i : Nat}
    (success : readBranches step fuel m tape = some rest) (yes : m.testBit i = true) :
    ∃ before after, step i before = some after := by
  have nz : Nat.beq m 0 = false := Bool.eq_false_iff.mpr (fun e => by rw [Nat.eq_of_beq_eq_true e] at yes; simp at yes)
  induction fuel generalizing m tape with
  | zero => simp [readBranches,nz] at success
  | succ n ih =>
    change (bif Nat.beq m 0 then some tape else (step m.log2 tape).bind
      (readBranches step n (m ^^^ (1 <<< m.log2)))) = some rest at success
    rw [nz] at success
    cases out : step m.log2 tape with
    | none => simp [out] at success
    | some next =>
      by_cases hit : m.log2=i
      · exact ⟨tape,next,hit ▸ out⟩
      · have still : (m ^^^ (1 <<< m.log2)).testBit i = true := by
          simp [Nat.testBit_xor,show (1:Nat) <<< m.log2 = 2^m.log2 by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow,yes,hit]
        apply ih (by simpa [out] using success) still
        exact Bool.eq_false_iff.mpr (fun e => by rw [Nat.eq_of_beq_eq_true e] at still; simp at still)
end ScalesSearch.Domains
