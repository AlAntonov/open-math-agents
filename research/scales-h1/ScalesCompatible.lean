import ScalesHeavyCover

namespace ScalesSearch
open Finset CaseFour.Scales

def word (p : Pencil) : Nat := p.mask |||
  ((encodeBits 8 fun j => through (Fin.ofNat 8 j) p.kind) <<< 72)

def compatible (p q : Pencil) : Bool :=
  let common := word p &&& word q
  decide (p=q) || Nat.beq common 0 || Nat.beq common (2^common.log2)

def rowName (k : Fin 80) : Fin 8 ⊕ Light :=
  if h : k.val<72 then .inr (light ⟨k.val,h⟩) else .inl ⟨k.val-72,by omega⟩

theorem rowName_injective : Function.Injective rowName := by
  intro a b eq
  unfold rowName at eq
  split at eq <;> split at eq
  · exact Fin.ext (congrArg (fun t : Sec => t.val) (light_injective (Sum.inr.inj eq)))
  · contradiction
  · contradiction
  · have e := congrArg Fin.val (Sum.inl.inj eq)
    apply Fin.ext
    change a.val-72=b.val-72 at e
    omega

theorem pencil_high (G : ScalesRows) (z : Label) (i : Nat) (hi : 72 ≤ i) :
    (assigned G z).mask.testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro on
  obtain ⟨t,eq,_⟩ := mem_selected.mp ((code_read _ _).mp on)
  omega

theorem word_read (G : ScalesRows) (z : Label) (i : Fin 80) :
    (word (assigned G z)).testBit i.val = true ↔
      Sum.elim incidence G.B (rowName i) (extPt z) = true := by
  simp only [word,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases small : i.val<72
  · let t : Sec := ⟨i.val,small⟩
    simpa [small,Nat.not_le.mpr small,rowName,assigned,ScalesRows.pencil,extPt,t] using
      (selected_read G (extPt z) t)
  · have hi := Nat.le_of_not_gt small
    have bound : i.val-72<8 := by omega
    rw [pencil_high G z i.val hi]
    simp [small,hi,encodeBits_read,bound,rowName,assigned,
      ScalesRows.pencil,ext_on,Fin.ofNat,Nat.mod_eq_of_lt bound]

theorem word_high (G : ScalesRows) (z : Label) (i : Nat) (hi : 80 ≤ i) :
    (word (assigned G z)).testBit i = false := by
  simp [word,Nat.testBit_or,Nat.testBit_shiftLeft,pencil_high G z i (by omega),
    encodeBits_read,show ¬i-72<8 by omega]

theorem eq_one_bit {n : Nat} (h : n ≠ 0) (uniq : ∀ i j, n.testBit i = true → n.testBit j = true → i=j) :
    n = 2^n.log2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have top := Nat.testBit_log2 h
  by_cases eq : n.log2=i
  · subst i
    simp [top]
  · have e : n.testBit i = false := Bool.eq_false_iff.mpr (fun yes => eq (uniq _ _ top yes))
    simp [e,Nat.testBit_two_pow,eq]

theorem ScalesRows.compatible (G : ScalesRows) (z w : Label) :
    ScalesSearch.compatible (assigned G z) (assigned G w) = true := by
  unfold ScalesSearch.compatible
  by_cases same : assigned G z = assigned G w
  · simp [same]
  let common := word (assigned G z) &&& word (assigned G w)
  by_cases zero : common = 0
  · simp [← show common = word (assigned G z) &&& word (assigned G w) from rfl,zero]
  have unique : ∀ i j, common.testBit i = true → common.testBit j = true → i=j := by
    intro i j a b
    simp only [common,Nat.testBit_and,Bool.and_eq_true] at a b
    have bounds (k) (h : (word (assigned G z)).testBit k = true) : k<80 := by
      by_contra bad
      simp [word_high G z k (by omega)] at h
    let r : Fin 80 := ⟨i,bounds i a.1⟩
    let s : Fin 80 := ⟨j,bounds j b.1⟩
    by_contra diff
    have ne : rowName r ≠ rowName s := fun eq => diff (congrArg Fin.val (rowName_injective eq))
    have hit := (G.meet _ _ ne).unique
      ⟨(word_read G z r).mp a.1,(word_read G z s).mp b.1⟩
      ⟨(word_read G w r).mp a.2,(word_read G w s).mp b.2⟩
    exact same (congrArg (assigned G) (ext_injective hit))
  have pow := eq_one_bit zero unique
  change (_ || _ || Nat.beq common (2^common.log2)) = true
  simp only [Bool.or_eq_true]
  exact Or.inr ((congrArg (Nat.beq common) pow.symm).trans (Nat.beq_refl common))

noncomputable def rowChoice (G : ScalesRows) (v : Fin 8) := Exact.code ((active v).image (chosenIndex G))

theorem ScalesRows.choiceCompatible (G : ScalesRows) (u v : Fin 8) (i j : Nat)
    (hi : (rowChoice G u).testBit i = true) (hj : (rowChoice G v).testBit j = true) :
    ScalesSearch.compatible (pencilTable[i]?.getD default) (pencilTable[j]?.getD default) = true := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp ((code_read _ _).mp hi)
  obtain ⟨w,_,rfl⟩ := mem_image.mp ((code_read _ _).mp hj)
  simpa [index_read] using G.compatible z w

#print axioms ScalesRows.choiceCompatible
end ScalesSearch
