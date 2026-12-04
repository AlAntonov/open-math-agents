import CaseFourScalesSupport
import CaseFourPartialGeometry
import Mathlib.Data.Finset.Powerset

namespace CaseFour.Scales
open Finset ProfileTransport ProfileTransport.Carter

def secants (s : Finset P) (A : Fin 8 → P → Bool) :=
  s.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion
    (fun a => (s.filter (fun p => A a p = true)).powersetCard 2)

private theorem pair_join {s : Finset P} {A : Fin 8 → P → Bool} (B : ↥(secants s A) → P → Bool)
    (entryB : ∀ b p, p ∈ s → (B b p = true ↔ p ∈ b.val)) {x y : P}
    (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) :
    ∃ l, Sum.elim A B l x = true ∧ Sum.elim A B l y = true := by
  classical
  by_cases h : ∃ a, A a x = true ∧ A a y = true
  · obtain ⟨a,ha⟩ := h
    exact ⟨.inl a,ha⟩
  · have mem : ({x,y} : Finset P) ∈ secants s A := by
      apply mem_sdiff.mpr
      constructor
      · apply mem_powersetCard.mpr
        exact ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair ne⟩
      · intro inHeavy
        obtain ⟨a,_,ha⟩ := mem_biUnion.mp inHeavy
        have sub := (mem_powersetCard.mp ha).1
        exact h ⟨a,(mem_filter.mp (sub (by simp : x ∈ ({x,y} : Finset P)))).2,
          (mem_filter.mp (sub (by simp : y ∈ ({x,y} : Finset P)))).2⟩
    let b : ↥(secants s A) := ⟨{x,y},mem⟩
    exact ⟨.inr b,(entryB b x hx).mpr (by simp [b]),(entryB b y hy).mpr (by simp [b])⟩

theorem frame_of_secants {s : Finset P} {A : Fin 8 → P → Bool} (B : ↥(secants s A) → P → Bool)
    (entryB : ∀ b p, p ∈ s → (B b p = true ↔ p ∈ b.val))
    (fits : Fits (fun a p => A a p = true) (fun p => p ∈ s) pattern2_1.survivor) :
    Nonempty (Frame (Sum.elim A B)) := by
  classical
  obtain ⟨r,c,hr,hc,hs,he⟩ := pattern2_1.transport pattern2_1_valid _ _ fits
  let p := fun j : Col => c (inside j)
  have pinj : Function.Injective p := fun i j e =>
    Fin.ext (congrArg (fun z : Fin 111 => z.val) (hc (inside i) (inside j) e))
  have hs' (j : Fin 16) : p (small j) ∈ s := (hs _).mpr j.isLt
  have rs : Function.Surjective r :=
    (Finite.injective_iff_surjective).mp (fun i j h => hr i j h)
  apply build_frame_on_support (Sum.elim A B) (fun i => .inl (r i)) p (fun _ _ h => pinj h)
  · intro i j
    have hb := Bool.eq_iff_iff.mpr (he i (inside j))
    simp [known,heavy,i.isLt,p,inside,entry] at hb ⊢
    exact hb.symm
  · intro a b ne
    exact pair_join B entryB (hs' a) (hs' b) ne
  · intro l off a b ne ha hb k hk
    cases l with
    | inl x =>
      obtain ⟨i,rfl⟩ := rs x
      exact (off i rfl).elim
    | inr t =>
      let u := fun a : Fin 16 => p (small a)
      have inj : Function.Injective u := fun i j e =>
        Fin.ext (congrArg (fun z : Col => z.val) (pinj e))
      have ax : u a ∈ t.val := (entryB t _ (hs' a)).mp ha
      have bx : u b ∈ t.val := (entryB t _ (hs' b)).mp hb
      have kx : u k ∈ t.val := (entryB t _ (hs' k)).mp hk
      have card := (mem_powersetCard.mp (mem_sdiff.mp t.property).1).2
      have eq : ({u a,u b} : Finset P) = t.val := eq_of_subset_of_card_le
        (insert_subset ax (singleton_subset_iff.mpr bx)) (by rw [card,card_pair (inj.ne ne)])
      rw [← eq] at kx
      simp only [mem_insert,mem_singleton] at kx
      exact kx.imp (fun h => inj h) (fun h => inj h)

#print axioms frame_of_secants
end CaseFour.Scales
