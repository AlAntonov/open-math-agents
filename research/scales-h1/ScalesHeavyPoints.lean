import ScalesPencilTable

namespace ScalesSearch
open Finset CaseFour.Scales

abbrev Label := Fin 12 ⊕ (Fin 8 × Fin 4)
def labelKind : Label → Kind
  | .inl i => ⟨i.val,by omega⟩
  | .inr (v,_) => ⟨12+v.val,by omega⟩
def copyNumber : Label → Fin 4
  | .inl _ => 0
  | .inr (_,j) => j
def extPt (z : Label) : P := exteriorPoint (labelKind z) (copyNumber z)
def assigned (G : ScalesRows) (z : Label) := G.pencil (labelKind z) (copyNumber z)

theorem ext_injective : Function.Injective extPt := by
  rintro (u|⟨v,j⟩) (u'|⟨v',j'⟩)
  · exact (by decide +kernel : ∀ i j : Fin 12, extPt (.inl i) = extPt (.inl j) →
        (Sum.inl i : Label) = .inl j) u u'
  · simp [extPt,labelKind,copyNumber,exteriorPoint]
  · simp [extPt,labelKind,copyNumber,exteriorPoint]
  · simp [extPt,labelKind,copyNumber,exteriorPoint]

theorem exterior_complete (p : P) (hp : p ∉ fixedSupport) (a : Fin 8)
    (ha : incidence a p = true) : ∃ z, extPt z = p := by
  rcases p with (q|⟨v,j⟩)|k
  · have allPairs : ∀ t : Q, decide ((Sum.inl (Sum.inl t) : P) ∈ fixedSupport) ||
        (List.finRange 12).any (fun d => decide (extPt (.inl d) = .inl (.inl t))) = true := by decide +kernel
    have h := allPairs q
    simp [hp,List.any_eq_true] at h
    obtain ⟨d,hd⟩ := h
    exact ⟨.inl d,hd⟩
  · exact ⟨.inr (v,j),by simp [extPt,labelKind,copyNumber,exteriorPoint]⟩
  · contradiction

def needs (v : Fin 8) (t : Sec) : Bool :=
  !(incidence v (supportPoint (endpoints[t.val]!).1) ||
    incidence v (supportPoint (endpoints[t.val]!).2))

theorem needs_iff : ∀ v t, needs v t = true ↔
    ¬ ∃ i : Site, supportPoint i ∈ pairSet t ∧ incidence v (supportPoint i) = true := by
  decide +kernel

theorem ext_on (v : Fin 8) (z : Label) : incidence v (extPt z) = through v (labelKind z) :=
  (point_type (labelKind z) (copyNumber z)).2.2 v

theorem ScalesRows.meets_at_exterior (G : ScalesRows) (v : Fin 8) (t : Sec) :
    (∃ z, through v (labelKind z) = true ∧ G.B (light t) (extPt z) = true) ↔
      needs v t = true := by
  have h := G.meet (.inl v) (.inr (light t)) (by simp)
  constructor
  · rintro ⟨z,hv,ht⟩
    apply (needs_iff v t).mpr
    rintro ⟨i,hi,vi⟩
    have ts : G.B (light t) (supportPoint i) = true := (G.onSupport _ _ (support_mem i)).mpr hi
    have eq : extPt z = supportPoint i := h.unique ⟨(ext_on v z).trans hv,ht⟩ ⟨vi,ts⟩
    exact (point_type (labelKind z) (copyNumber z)).1
      (show extPt z ∈ fixedSupport by rw [eq]; exact support_mem i)
  · intro need
    obtain ⟨p,⟨hv,ht⟩,_⟩ := h
    have outside : p ∉ fixedSupport := by
      intro hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (needs_iff v t).mp need ⟨i,(G.onSupport _ _ (support_mem i)).mp ht,hv⟩
    obtain ⟨z,rfl⟩ := exterior_complete p outside v hv
    exact ⟨z,(ext_on v z).symm.trans hv,ht⟩

theorem ScalesRows.one_exterior (G : ScalesRows) (v : Fin 8) (t : Sec) (z w : Label)
    (vz : through v (labelKind z) = true) (vw : through v (labelKind w) = true)
    (tz : G.B (light t) (extPt z) = true) (tw : G.B (light t) (extPt w) = true) : z = w :=
  ext_injective ((G.meet (.inl v) (.inr (light t)) (by simp)).unique
    ⟨(ext_on v z).trans vz,tz⟩ ⟨(ext_on v w).trans vw,tw⟩)

#print axioms ScalesRows.meets_at_exterior
end ScalesSearch
