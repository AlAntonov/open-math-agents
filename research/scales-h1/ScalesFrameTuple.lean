import ScalesNumericFrame
import ScalesOrbitViews
import ScalesCompatible

/-! The eight indexed frames of any Scales configuration form a compatible tuple. -/
namespace ScalesSearch.Fast
open Finset

structure FrameTuple where
  tiles : Fin 8 → Finset Nat
  frames : ∀ v, Frame v (tiles v)
  compatible : ∀ (u v : Fin 8), ∀ i ∈ tiles u, ∀ j ∈ tiles v, Orbit.MayShare (Orbit.rowsOf i) (Orbit.rowsOf j)

theorem rows_of_index {i : Nat} (bound : i<2806) : word (atIndex i) = Orbit.rowsOf i := by
  have words : ∀ k : Kind, encodeBits 8 (fun j => through (Fin.ofNat 8 j) k) = Orbit.heavyWords[k.val]! := by
    decide +kernel
  change maskAt i ||| (_ <<< 72) = maskAt i ||| (_ <<< 72)
  rw [words]
  simp [atIndex,Nat.mod_eq_of_lt (tag_bounds ⟨i,bound⟩).1]

theorem mayShare_of_compatible {p q : Pencil} (h : ScalesSearch.compatible p q = true) :
    Orbit.MayShare (word p) (word q) := by
  unfold ScalesSearch.compatible at h
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (same|zero)|one
  · exact Or.inl (congrArg word same)
  · right
    intro u v pu qu _ _
    have a : ((word p) &&& (word q)).testBit u = true := by simp [Nat.testBit_and,pu,qu]
    rw [Nat.eq_of_beq_eq_true zero] at a
    simp at a
  · right
    intro u v pu qu pv qv
    let common := (word p) &&& (word q)
    have a : common.testBit u = true := by simp [common,Nat.testBit_and,pu,qu]
    have b : common.testBit v = true := by simp [common,Nat.testBit_and,pv,qv]
    have eq : common = 2^common.log2 := Nat.eq_of_beq_eq_true one
    have read (k : Nat) (yes : common.testBit k = true) : common.log2 = k := by
      have pwr := (congrArg (fun t : Nat => t.testBit k) eq).symm.trans yes
      simpa [Nat.testBit_two_pow] using pwr
    exact (read u a).symm.trans (read v b)

noncomputable def toFrameTuple (G : ScalesRows) : FrameTuple where
  tiles v := (active v).image (chosenIndex G)
  frames := real_frame G
  compatible u v i hi j hj := by
    have bi := ((real_frame G u).typed i hi).1
    have bj := ((real_frame G v).typed j hj).1
    have c := G.choiceCompatible u v i j ((code_read _ _).mpr hi) ((code_read _ _).mpr hj)
    rw [table_lookup bi,table_lookup bj] at c
    rw [← rows_of_index bi,← rows_of_index bj]
    exact mayShare_of_compatible c

#print axioms toFrameTuple
end ScalesSearch.Fast
