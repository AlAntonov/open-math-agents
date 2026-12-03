import CaseFourScalesFrame
import ScalesJoinObstruction

namespace ScalesSearch
open CaseFour.Scales Finset

def supportLabels : Array (Fin 8 × Fin 8) := #[
  (0,4),(0,5),(0,6),(0,7),(1,3),(1,4),(1,5),(1,6),
  (2,3),(2,4),(2,5),(2,6),(3,4),(3,7),(5,7),(6,7)]

def supportPoint (i : Site) : P := .inl (.inl ⟨supportLabels[i.val]!,
  (by decide : ∀ j : Site, (supportLabels[j.val]!).1 < (supportLabels[j.val]!).2) i⟩)

def fixedSupport : Finset P := univ.image supportPoint

def endpoints : Array (Site × Site) := #[
  (0,4),(0,6),(0,7),(0,8),(0,10),(0,11),(0,13),(0,14),(0,15),
  (1,4),(1,5),(1,7),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),
  (2,4),(2,5),(2,6),(2,8),(2,9),(2,10),(2,12),(2,13),(2,14),
  (3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),
  (4,9),(4,10),(4,11),(4,14),(4,15),(5,8),(5,10),(5,11),(5,13),(5,14),(5,15),
  (6,8),(6,9),(6,11),(6,12),(6,13),(6,15),(7,8),(7,9),(7,10),(7,12),(7,13),(7,14),
  (8,14),(8,15),(9,13),(9,14),(9,15),(10,12),(10,13),(10,15),
  (11,12),(11,13),(11,14),(12,14),(12,15)]

def pairSet (r : Sec) : Finset P :=
  {supportPoint (endpoints[r.val]!).1, supportPoint (endpoints[r.val]!).2}

theorem support_complete : ∀ p : P, p ∈ fixedSupport ↔ support p = true := by
  rintro ((q|⟨v,j⟩)|k)
  · exact (by decide +kernel : ∀ e : Q, (Sum.inl (Sum.inl e) : P) ∈ fixedSupport ↔
      support (.inl (.inl e)) = true) q
  · exact (by decide +kernel : ∀ (a : Fin 8) (b : Fin 4),
      (Sum.inl (Sum.inr (a,b)) : P) ∈ fixedSupport ↔ support (.inl (.inr (a,b))) = true) v j
  · exact (by decide +kernel : ∀ z : Fin 51, (Sum.inr z : P) ∈ fixedSupport ↔
      support (.inr z) = true) k

theorem support_mem (i : Site) : supportPoint i ∈ fixedSupport := mem_image_of_mem _ (mem_univ i)

abbrev Light := ↥(secants fixedSupport incidence)

def light (r : Sec) : Light := by
  refine ⟨pairSet r, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact insert_subset (support_mem _) (singleton_subset_iff.mpr (support_mem _))
  · exact card_pair ((by decide +kernel : ∀ t : Sec,
      supportPoint (endpoints[t.val]!).1 ≠ supportPoint (endpoints[t.val]!).2) r)
  · intro h
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    have sub := (mem_powersetCard.mp ha).1
    have h₁ := (mem_filter.mp (sub (mem_insert_self _ _))).2
    have h₂ := (mem_filter.mp (sub (mem_insert_of_mem (mem_singleton_self _)))).2
    exact (by decide +kernel : ∀ (t : Sec) (v : Fin 8),
      ¬ (incidence v (supportPoint (endpoints[t.val]!).1) = true ∧
         incidence v (supportPoint (endpoints[t.val]!).2) = true)) r a ⟨h₁,h₂⟩

theorem light_injective : Function.Injective light := by
  have check : ∀ t u : Sec, pairSet t = pairSet u → t = u := by decide +kernel
  exact fun _ _ eq => check _ _ (congrArg Subtype.val eq)

theorem light_surjective : Function.Surjective light := by
  intro e
  obtain ⟨sub, size⟩ := mem_powersetCard.mp (mem_sdiff.mp e.property).1
  obtain ⟨p,q,ne,pairEq⟩ := card_eq_two.mp size
  obtain ⟨i,_,hp⟩ := mem_image.mp (sub (pairEq ▸ mem_insert_self _ _))
  obtain ⟨j,_,hq⟩ := mem_image.mp (sub (pairEq ▸ mem_insert_of_mem (mem_singleton_self _)))
  subst p
  subst q
  have distinct : i ≠ j := fun h => ne (congrArg supportPoint h)
  have dis (a : Fin 8) : ¬(incidence a (supportPoint i) = true ∧
      incidence a (supportPoint j) = true) := by
    rintro ⟨hi,hj⟩
    apply (mem_sdiff.mp e.property).2
    apply mem_biUnion.mpr
    refine ⟨a,mem_univ a,mem_powersetCard.mpr ⟨?_,size⟩⟩
    rw [pairEq]
    exact insert_subset (mem_filter.mpr ⟨support_mem i,hi⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨support_mem j,hj⟩))
  have cover : ∀ i j : Site, i ≠ j →
      (∀ a : Fin 8, ¬(incidence a (supportPoint i) = true ∧ incidence a (supportPoint j) = true)) →
      ∃ r : Sec, (endpoints[r.val]! = (i,j) ∨ endpoints[r.val]! = (j,i)) := by decide +kernel
  obtain ⟨r,ha|hb⟩ := cover i j distinct dis
  · exact ⟨r,Subtype.ext (by change pairSet r = e.val; simp [pairSet,ha,pairEq])⟩
  · exact ⟨r,Subtype.ext (by change pairSet r = e.val; simp [pairSet,hb,pairEq,pair_comm])⟩

#print axioms light_surjective
end ScalesSearch
