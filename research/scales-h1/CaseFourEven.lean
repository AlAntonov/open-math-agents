import CaseFourOutside
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CaseFour
open Finset ProfileTransport ProfileTransport.Carter

def heavyBit (i : Fin 8) (c : Fin 16) := pattern2_1.published[c.val]!.testBit i.val
def supports (i : Fin 8) := (univ : Finset (Fin 16)).filter (fun j => heavyBit i j = true)
def incidentHeavies (a : Fin 16) := (List.finRange 8).filter fun i => heavyBit i a

private theorem support_four : ∀ i : Fin 8, (supports i).card = 4 := by decide
private theorem two_heavies : ∀ a : Fin 16,
    let v := incidentHeavies a
    v[0]! ≠ v[1]! ∧ heavyBit v[0]! a = true ∧ heavyBit v[1]! a = true := by decide

def supportOn (A : Matrix) (s : Fin 16 → PlaneIndex) (l : PlaneIndex) :=
  (univ : Finset (Fin 16)).filter (fun a => A l (s a))

/-- Through a support point there are 15 other support points distributed
over eleven lines. Both marked four-secants account for three each. Parity
forces each of the nine remaining lines to account for exactly one. -/
theorem thin_of_even {A : Matrix} (H : Plane A)
    (h : Fin 8 → PlaneIndex) (s : Fin 16 → PlaneIndex)
    (hi : Function.Injective h) (si : Function.Injective s)
    (top : ∀ i j, A (h i) (s j) = heavyBit i j)
    (even : ∀ l, Even (supportOn A s l).card) : Thin A h s := by
  classical
  intro l light a b hab la lb c lc
  by_contra! off
  let lines := (univ : Finset PlaneIndex).filter (fun r => A r (s a))
  let peers := fun r => (supportOn A s r).erase a
  have lc11 : lines.card = 11 := H.points _
  have cover : lines.biUnion peers = univ.erase a := by
    ext j
    simp only [mem_biUnion, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨r, _, hr⟩
      exact (mem_erase.mp hr).1
    · intro ne
      obtain ⟨r, ⟨ra,rj⟩, _⟩ := H.join (s a) (s j) (si.ne ne.symm)
      exact ⟨r, mem_filter.mpr ⟨mem_univ _,ra⟩,
        mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,rj⟩⟩⟩
  have disj : (lines : Set PlaneIndex).PairwiseDisjoint peers := by
    intro r hr t ht neq
    apply Finset.disjoint_left.mpr
    intro j jr jt
    have ja := (mem_erase.mp jr).1
    obtain ⟨u, _, uniq⟩ := H.join (s a) (s j) (si.ne ja.symm)
    exact neq ((uniq r ⟨(mem_filter.mp hr).2,(mem_filter.mp (mem_erase.mp jr).2).2⟩).trans
      (uniq t ⟨(mem_filter.mp ht).2,(mem_filter.mp (mem_erase.mp jt).2).2⟩).symm)
  have total : ∑ r ∈ lines, (peers r).card = 15 := by
    rw [← card_biUnion disj, cover]
    simp
  have mk (r) (rmem : r ∈ lines) : a ∈ supportOn A s r :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp rmem).2⟩
  have each (r) (hr : r ∈ lines) : 1 ≤ (peers r).card := by
    have plus := card_erase_add_one (mk r hr)
    obtain ⟨k,hk⟩ := even r
    change 1 ≤ ((supportOn A s r).erase a).card
    omega
  let u := (incidentHeavies a)[0]!
  let v := (incidentHeavies a)[1]!
  have ⟨uv, au, av⟩ := two_heavies a
  have hu : h u ∈ lines := mem_filter.mpr ⟨mem_univ _, (top u a).trans au⟩
  have hv : h v ∈ lines := mem_filter.mpr ⟨mem_univ _, (top v a).trans av⟩
  have vu : h v ≠ h u := hi.ne uv.symm
  have heavyCount (i) (mem : h i ∈ lines) : (peers (h i)).card = 3 := by
    have e : supportOn A s (h i) = supports i := by ext j; simp [supportOn, supports, top]
    have add := card_erase_add_one (mk _ mem)
    have four : (supportOn A s (h i)).card = 4 := e ▸ support_four i
    change ((supportOn A s (h i)).erase a).card = 3
    omega
  have le : l ∈ lines := mem_filter.mpr ⟨mem_univ _, la⟩
  let rest := ((lines.erase (h u)).erase (h v)).erase l
  have hv' := mem_erase.mpr ⟨vu,hv⟩
  have hl' := mem_erase.mpr ⟨light v, mem_erase.mpr ⟨light u,le⟩⟩
  have restCard : rest.card = 8 := by
    dsimp [rest]
    rw [card_erase_of_mem hl', card_erase_of_mem hv', card_erase_of_mem hu, lc11]
  have lower : rest.card ≤ ∑ r ∈ rest, (peers r).card := by
    calc rest.card = ∑ _r ∈ rest, 1 := by simp
         _ ≤ _ := sum_le_sum (fun r hr =>
           each r ((mem_erase.mp (mem_erase.mp (mem_erase.mp hr).2).2).2))
  have su := sum_erase_add _ (fun r => (peers r).card) hu
  have sv := sum_erase_add _ (fun r => (peers r).card) hv'
  have sl := sum_erase_add _ (fun r => (peers r).card) hl'
  have hU := heavyCount u hu
  have hV := heavyCount v hv
  have pb : b ∈ peers l := mem_erase.mpr ⟨hab.symm,mem_filter.mpr ⟨mem_univ _,lb⟩⟩
  have pc : c ∈ peers l := mem_erase.mpr ⟨off.1,mem_filter.mpr ⟨mem_univ _,lc⟩⟩
  have two : 1 < (peers l).card := Finset.one_lt_card.mpr ⟨c,pc,b,pb,off.2⟩
  dsimp [rest] at restCard lower
  omega

end CaseFour
