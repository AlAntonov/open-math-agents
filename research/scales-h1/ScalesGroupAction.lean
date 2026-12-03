import ScalesGroupData
import ScalesIncidenceBits
import ScalesRowIdentity

/-! Equality of two support permutations determines their action on every pencil. -/
namespace ScalesSearch.Orbit
open Fast Move

def actRow (gs : List Generator) (k : Nat) := gs.foldl (fun a g => rowPos g.val a) k

theorem row_reverse (gs : List Generator) (k : Nat) : actRow gs.reverse (actRow gs k) = k := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    change actRow (g::gs).reverse (actRow gs (rowPos g.val k)) = k
    rw [List.reverse_cons]
    simp only [actRow,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [ih,rowPos_inv]

theorem row_large (gs : List Generator) {k : Nat} (big : 80≤k) : actRow gs k = k := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have no72 : Nat.blt k 72 = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.blt_eq.mp e; omega)
    have no80 : Nat.blt k 80 = false := Bool.eq_false_iff.mpr (fun e => by have := Nat.blt_eq.mp e; omega)
    change actRow gs (rowPos g.val k) = k
    simpa only [rowPos,no72,no80,cond_false] using ih

theorem rows_under (gs : List Generator) {p : Nat} (b : p<2806) (k : Nat) :
    (rowsOf (actIdx gs p)).testBit (actRow gs k) = (rowsOf p).testBit k := by
  induction gs generalizing p k with
  | nil => rfl
  | cons g gs ih =>
    exact (ih (index_spec g b).1 (rowPos g.val k)).trans (row_image g b k)

theorem index_eq_of_rows {a b : List Generator} (same : ∀ k : Fin 80, actRow a k.val = actRow b k.val)
    {p : Nat} (bp : p<2806) : actIdx a p = actIdx b p := by
  apply rows_injective _ _ (index_bounded a bp) (index_bounded b bp) (Nat.eq_of_testBit_eq ?_)
  intro k
  let j := actRow a.reverse k
  have inv : actRow a j = k := by
    simpa only [List.reverse_reverse] using row_reverse a.reverse k
  have eq : actRow a j = actRow b j := by
    by_cases small : j<80
    · exact same ⟨j,small⟩
    · rw [row_large a (by omega : 80≤j),row_large b (by omega : 80≤j)]
  have read := (rows_under a bp j).trans (rows_under b bp j).symm
  rwa [← eq,inv] at read

theorem extend_index (t : Sym) (g : Generator) {p : Nat} (bp : p<2806) :
    actIdx (wordOf (nextSym t g)) p = index g.val (actIdx (wordOf t) p) := by
  have eq : ∀ (s : Sym) (h : Generator) (k : Fin 80),
      actRow (wordOf (nextSym s h)) k.val = actRow (wordOf s ++ [h]) k.val := by decide +kernel
  exact index_eq_of_rows (eq t g) bp |>.trans (by simp [actIdx,List.foldl_append])

theorem extend_heavy (t : Sym) (g : Generator) {v : Nat} (bv : v<8) :
    actHeavy (wordOf (nextSym t g)) v = heavy g.val (actHeavy (wordOf t) v) :=
  (by decide +kernel : ∀ (s : Sym) (h : Generator) (w : Fin 8),
    actHeavy (wordOf (nextSym s h)) w.val = heavy h.val (actHeavy (wordOf s) w.val)) t g ⟨v,bv⟩

theorem compress_word (gs : List Generator) : ∃ t : Sym,
    (∀ p, p<2806 → actIdx (wordOf t) p = actIdx gs p) ∧
    (∀ v, v<8 → actHeavy (wordOf t) v = actHeavy gs v) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨0,fun _ _ => rfl,fun _ _ => rfl⟩
  | append_singleton gs g ih =>
    obtain ⟨t,pi,heavyEq⟩ := ih
    refine ⟨nextSym t g,?_,?_⟩
    · intro p bp
      rw [extend_index t g bp,pi p bp]
      simp [actIdx,List.foldl_append]
    · intro v bv
      rw [extend_heavy t g bv,heavyEq v bv]
      simp [actHeavy,List.foldl_append]

#print axioms compress_word
end ScalesSearch.Orbit
