import CaseFourScalesModel

namespace CaseFour.Scales
open ProfileTransport.Carter Finset

def edgeOrder : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

def edgeWord (g : Fin 8 → Fin 8 → Bool) : Nat :=
  (edgeOrder.zipIdx.map fun ((a,b),i) => if g a b then 2^i else 0).foldr Nat.lor 0

private theorem fold_bit (xs : List ((Fin 8 × Fin 8) × Nat)) (g : Fin 8 → Fin 8 → Bool) (k : Nat) :
    ((xs.map fun ((a,b),i) => if g a b then 2^i else 0).foldr Nat.lor 0).testBit k =
      xs.any (fun (p,i) => decide (i=k) && g p.1 p.2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨⟨a,b⟩,i⟩ := x
    simp only [List.map_cons,List.foldr_cons,List.any_cons]
    change Nat.testBit ((_ : Nat) ||| _) k = _
    rw [Nat.testBit_or, ih]
    cases g a b <;> simp [Nat.testBit_two_pow]

theorem word_bit (g : Fin 8 → Fin 8 → Bool) (q : Q) :
    (edgeWord g).testBit (scalesIndex q.val.1 q.val.2) = g q.val.1 q.val.2 := by
  let k := scalesIndex q.val.1 q.val.2
  have pos : ∀ e : Q, (e.val,scalesIndex e.val.1 e.val.2) ∈ edgeOrder.zipIdx := by decide +kernel
  have unique : ∀ (e : Q) (z : (Fin 8 × Fin 8) × Nat), z ∈ edgeOrder.zipIdx →
      z.2 = scalesIndex e.val.1 e.val.2 → z.1 = e.val := by
    intro e z hz hi
    have check : ∀ e : Q, edgeOrder.zipIdx.all (fun z =>
      decide (z.2 = scalesIndex e.val.1 e.val.2 → z.1 = e.val)) = true := by decide +kernel
    exact (of_decide_eq_true (List.all_eq_true.mp (check e) z hz)) hi
  unfold edgeWord
  rw [fold_bit]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨z,hz,hit⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨idx,hg⟩ := hit
    simpa [unique q z hz idx] using hg
  · intro hg
    exact List.any_eq_true.mpr ⟨(q.val,k),pos q,by simpa [k] using hg⟩

noncomputable def outsideEdge (s : Finset P) (a b : Fin 8) : Bool := by
  classical
  exact decide (b ≠ a ∧ ∃ p ∉ s, incidence a p = true ∧ incidence b p = true)

private theorem edge_outside (s : Finset P) (q : Q) :
    outsideEdge s q.val.1 q.val.2 = true ↔ (Sum.inl (Sum.inl q) : P) ∉ s := by
  have one : ∀ (e : Q) (p : P), incidence e.val.1 p = true → incidence e.val.2 p = true →
      p = .inl (.inl e) := by
    intro e p ha hb
    rcases p with (t | ⟨b,i⟩) | z
    · simp only [incidence,decide_eq_true_eq] at ha hb
      have left := e.property
      have right := t.property
      have eq : t = e := Subtype.ext (Prod.ext (by rcases ha with h|h <;> rcases hb with u|u <;> omega)
        (by rcases ha with h|h <;> rcases hb with u|u <;> omega))
      rw [eq]
    · simp only [incidence,decide_eq_true_eq] at ha hb
      exact False.elim (e.property.ne (ha.trans hb.symm))
    · contradiction
  classical
  simp only [outsideEdge,decide_eq_true_eq]
  constructor
  · rintro ⟨_,p,hp,ha,hb⟩
    exact one q p ha hb ▸ hp
  · intro no
    exact ⟨(ne_of_lt q.property).symm,.inl (.inl q), no, by simp [incidence], by simp [incidence]⟩

/-- In the registered Scales instance, the graph word and the support degrees
determine membership at every one of the 111 canonical points. -/
theorem support_of_word (s : Finset P)
    (two : ∀ p ∈ s, (univ.filter (fun a => incidence a p = true)).card = 2)
    (word : edgeWord (outsideEdge s) = 0x3da1087) :
    ∀ p, p ∈ s ↔ support p = true := by
  classical
  intro p
  rcases p with (q | ⟨a,j⟩) | z
  · have bit := word_bit (outsideEdge s) q
    rw [word] at bit
    simp only [support, Bool.not_eq_true',bit]
    have edge := edge_outside s q
    by_cases h : (Sum.inl (Sum.inl q) : P) ∈ s <;> simp_all
  · have count : ∀ (a : Fin 8) (j : Fin 4),
        (univ.filter fun b => incidence b (.inl (.inr (a,j))) = true).card = 1 := by decide +kernel
    simp only [support, Bool.false_eq_true, iff_false]
    intro h
    have bad := two _ h
    rw [count] at bad
    contradiction
  · have count : (univ.filter fun b => incidence b (.inr z) = true).card = 0 := by simp [incidence]
    simp only [support, Bool.false_eq_true, iff_false]
    intro h
    have bad := two _ h
    rw [count] at bad
    contradiction

#print axioms support_of_word
end CaseFour.Scales
