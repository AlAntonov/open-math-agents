import ScalesCanonicalPrefixes
import ScalesMoveCover

/-! The certificate for a prefix gives a word sending its representative to that prefix. -/
namespace ScalesSearch.Orbit
open Move Fast

theorem index_bounded (gs : List Generator) {i : Nat} (bound : i<2806) : actIdx gs i<2806 := by
  induction gs generalizing i with
  | nil => exact bound
  | cons g gs ih => exact ih (index_spec g bound).1

theorem index_reverse (gs : List Generator) {i : Nat} (bound : i<2806) :
    actIdx gs.reverse (actIdx gs i) = i := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    have first := index_spec g bound
    change actIdx (g::gs).reverse (actIdx gs (index g.val i)) = i
    rw [List.reverse_cons]
    simp only [actIdx,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih first.1,first.2.1]

theorem heavy_bounded (gs : List Generator) {v : Nat} (bound : v<8) : actHeavy gs v<8 := by
  induction gs generalizing v with
  | nil => exact bound
  | cons g gs ih =>
    exact ih ((by decide +kernel : ∀ (t : Generator) (w : Fin 8), heavy t.val w.val < 8) g ⟨v,bound⟩)

theorem heavy_reverse (gs : List Generator) {v : Nat} (bound : v<8) :
    actHeavy gs.reverse (actHeavy gs v) = v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    have b := heavy_bounded [g] bound
    change heavy g.val v < 8 at b
    have inverse := (by decide +kernel : ∀ (t : Generator) (w : Fin 8),
      heavy t.val (heavy t.val w.val) = w.val) g ⟨v,bound⟩
    change actHeavy (g::gs).reverse (actHeavy gs (heavy g.val v)) = v
    rw [List.reverse_cons]
    simp only [actHeavy,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih b,inverse]

theorem pushed_read (gs : List Generator) (xs : List Nat) (k : Nat) :
    (pushedBits gs xs).testBit k = true ↔ ∃ j ∈ xs, actIdx gs j = k := by
  induction xs with
  | nil => simp [pushedBits]
  | cons i xs ih =>
    change ((1 <<< actIdx gs i) ||| pushedBits gs xs).testBit k = true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (h|⟨j,h,e⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨j,Or.inr h,e⟩
    · rintro ⟨j,rfl|h,e⟩
      · exact Or.inl e
      · exact Or.inr ⟨_,h,e⟩

theorem front_rep (v : Fin 8) {p rem : Nat}
    (mem : (p,rem) ∈ Exact.frontier (numericBucket v.val) 3 (rootMask v.val)) :
    ∃ c < 63, ∃ gs : List Generator, v.val = actHeavy gs (owner c) ∧ p = pushedBits gs (triple c) := by
  have yes : frontCheck v.val = true := by
    fin_cases v
    exacts [front0,front1,front2,front3,front4,front5,front6,front7]
  have allBounds : ∀ w : Fin 8, allNat (numPrefixes w.val) (fun i => Nat.blt (frontHint w.val i >>> 4) 63) = true := by
    decide +kernel
  have hit : (v.val,p) ∈ (Exact.frontier (numericBucket v.val) 3 (rootMask v.val)).map
      (fun x => (v.val,x.1)) := List.mem_map.mpr ⟨_,mem,rfl⟩
  have eq := of_decide_eq_true yes
  rw [eq] at hit
  obtain ⟨i,hi,same⟩ := List.mem_map.mp hit
  let h := frontHint v.val i
  refine ⟨h >>> 4,Nat.blt_eq.mp (allNat_read (allBounds v) (List.mem_range.mp hi)),moves[h &&& 15]!,?_,?_⟩
  · exact (congrArg Prod.fst same).symm
  · exact (congrArg Prod.snd same).symm

#print axioms front_rep
end ScalesSearch.Orbit
