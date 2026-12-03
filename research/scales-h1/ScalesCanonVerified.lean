import ScalesCanonicalGroup0
import ScalesCanonicalGroup6
import ScalesCanonicalGroup12
import ScalesCanonicalGroup18
import ScalesCanonicalGroup24
import ScalesCanonicalGroup30
import ScalesCanonicalGroup36
import ScalesCanonicalGroup42
import ScalesCanonicalGroup48
import ScalesCanonicalGroup54
import ScalesCanonicalGroup60
import ScalesOrbitWords
namespace ScalesSearch.Orbit
open Move Fast
theorem canon_checked (c : Fin 63) : canonCheck c.val = true := by
  fin_cases c
  exacts [canon0,canon1,canon2,canon3,canon4,canon5,canon6,canon7,canon8,canon9,canon10,canon11,canon12,canon13,canon14,canon15,canon16,canon17,canon18,canon19,canon20,canon21,canon22,canon23,canon24,canon25,canon26,canon27,canon28,canon29,canon30,canon31,canon32,canon33,canon34,canon35,canon36,canon37,canon38,canon39,canon40,canon41,canon42,canon43,canon44,canon45,canon46,canon47,canon48,canon49,canon50,canon51,canon52,canon53,canon54,canon55,canon56,canon57,canon58,canon59,canon60,canon61,canon62]

theorem state_rep (c : Fin 63) {p : Nat} (mem : (owner c.val,p) ∈ canonSearch c.val) :
    ∃ i < count (owner c.val), ∃ gs : List Generator, actHeavy gs (owner c.val) = owner c.val ∧
      pushedBits gs (rep (owner c.val) i).ids = p := by
  have bounds : ∀ t : Fin 63, allNat (numStates t.val) (fun j =>
      Nat.blt (stateHint t.val j >>> 4) (count (owner t.val))) = true := by decide +kernel
  have eq := of_decide_eq_true (canon_checked c)
  rw [eq] at mem
  obtain ⟨j,hj,same⟩ := List.mem_map.mp mem
  let h := stateHint c.val j
  refine ⟨h >>> 4,Nat.blt_eq.mp (allNat_read (bounds c) (List.mem_range.mp hj)),moves[h &&& 15]!,?_,?_⟩
  · exact congrArg Prod.fst same
  · exact congrArg Prod.snd same
#print axioms state_rep
end ScalesSearch.Orbit
