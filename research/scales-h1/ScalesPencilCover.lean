import ScalesCatalogueGeometry
import ScalesEnumerate

namespace ScalesSearch
open Finset CaseFour.Scales

def tile (t : Sec) : Nat :=
  2^(endpoints[t.val]!).1.val ||| 2^(endpoints[t.val]!).2.val

theorem tile_site : ∀ (t : Sec) (i : Site),
    (tile t).testBit i.val = true ↔ supportPoint i ∈ pairSet t := by decide +kernel

theorem tile_high (t : Sec) (k : Nat) (h : 16 ≤ k) : (tile t).testBit k = false := by
  have a := (endpoints[t.val]!).1.isLt
  have b := (endpoints[t.val]!).2.isLt
  simp [tile,Nat.testBit_or,Nat.testBit_two_pow,show (endpoints[t.val]!).1.val ≠ k by omega,
    show (endpoints[t.val]!).2.val ≠ k by omega]

def hasHeavy (p : P) (i : Site) : Bool := (List.finRange 8).any fun a =>
  incidence a p && incidence a (supportPoint i)

def uncovered (p : P) : Nat := encodeBits 16 fun k => !hasHeavy p (Fin.ofNat 16 k)

theorem uncovered_site (p : P) (i : Site) :
    (uncovered p).testBit i.val = true ↔
      ¬ ∃ a, incidence a p = true ∧ incidence a (supportPoint i) = true := by
  simp [uncovered,encodeBits_read,i.isLt,hasHeavy,List.any_eq_true]

def selected (G : ScalesRows) (p : P) : Finset Nat :=
  (univ.filter (fun t : Sec => G.B (light t) p = true)).image Fin.val

theorem mem_selected {G p j} : j ∈ selected G p ↔ ∃ t : Sec, t.val = j ∧ G.B (light t) p = true := by
  simp [selected,and_comm]

def shape (j : Nat) := tile (Fin.ofNat 72 j)

theorem ScalesRows.pencil_cover (G : ScalesRows) (p : P) (hp : p ∉ fixedSupport) :
    Exact.Covers shape (uncovered p) (selected G p) := by
  have diff (i : Site) : supportPoint i ≠ p := fun eq => hp (eq ▸ support_mem i)
  have bit (t : Sec) (i : Site) : (tile t).testBit i.val = true ↔
      G.B (light t) (supportPoint i) = true :=
    (tile_site t i).trans (G.onSupport (light t) _ (support_mem i)).symm
  refine ⟨?_,?_,?_⟩
  · rintro j hj
    obtain ⟨t,rfl,_⟩ := mem_selected.mp hj
    simpa [shape] using (by decide +kernel : ∀ s : Sec, tile s ≠ 0) t
  · intro j hj
    obtain ⟨t,rfl,ht⟩ := mem_selected.mp hj
    simp only [shape,Fin.ofNat_val_eq_self]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases h : k < 16
    · let i : Site := ⟨k,h⟩
      cases hb : (tile t).testBit k with
      | false => rfl
      | true =>
        have outside : (uncovered p).testBit k = true := (uncovered_site p i).mpr (by
          rintro ⟨a,ha,hai⟩
          have impossible : (Sum.inl a : Fin 8 ⊕ Light) = .inr (light t) :=
            (G.join _ (support_mem i) p (diff i)).unique ⟨hai,ha⟩ ⟨(bit t i).mp hb,ht⟩
          contradiction)
        simp [outside]
    · simp [tile_high t k (by omega)]
  · intro k hk
    have h : k < 16 := by
      by_contra bad
      simp [uncovered,encodeBits_read,bad] at hk
    let i : Site := ⟨k,h⟩
    obtain ⟨l,hl,uniq⟩ := G.join _ (support_mem i) p (diff i)
    cases l with
    | inl a => exact ((uncovered_site p i).mp hk ⟨a,hl.2,hl.1⟩).elim
    | inr e =>
      obtain ⟨t,rfl⟩ := light_surjective e
      refine ⟨t.val,⟨mem_selected.mpr ⟨t,rfl,hl.2⟩,?_⟩,?_⟩
      · simpa [shape] using (bit t i).mpr hl.1
      · intro j hj
        obtain ⟨u,eu,hu⟩ := mem_selected.mp hj.1
        subst j
        have atI : (tile u).testBit i.val = true := by simpa [shape,i] using hj.2
        exact congrArg Fin.val (light_injective (Sum.inr.inj
          (uniq (.inr (light u)) ⟨(bit u i).mp atI,hu⟩)))

def matchingTable (k : Nat) : List (Nat × Nat) :=
  ((List.finRange 72).filter (fun t => (tile t).testBit k)).map (fun t => (t.val,tile t))

def matchings (mask : Nat) := Exact.enumerate matchingTable 16 mask

theorem ScalesRows.pencil_enumerated (G : ScalesRows) (p : P) (hp : p ∉ fixedSupport) :
    Exact.code (selected G p) ∈ matchings (uncovered p) := by
  apply Exact.complete matchingTable shape 16 _ _ (G.pencil_cover p hp)
  · intro k high
    simp [uncovered,encodeBits_read,Nat.not_lt.mpr high]
  · intro j hj k yes
    obtain ⟨t,rfl,_⟩ := mem_selected.mp hj
    apply List.mem_map.mpr
    exact ⟨t,List.mem_filter.mpr ⟨List.mem_finRange t,by simpa [shape] using yes⟩,by simp [shape]⟩

#print axioms ScalesRows.pencil_enumerated
end ScalesSearch
