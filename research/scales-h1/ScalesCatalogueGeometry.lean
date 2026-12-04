import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import ScalesSecants
import ScalesInsideExtension

namespace ScalesSearch
open CaseFour.Scales Finset

abbrev Goal := OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1

/-- The canonical rows obtained from a counterexample to the catalogue H1. -/
structure ScalesRows where
  B : Light → P → Bool
  onSupport : ∀ t p, p ∈ fixedSupport → (B t p = true ↔ p ∈ t.val)
  meet : ∀ l m, l ≠ m → ∃! p,
    Sum.elim incidence B l p = true ∧ Sum.elim incidence B m p = true
  join : ∀ p ∈ fixedSupport, ∀ q, p ≠ q → ∃! l,
    Sum.elim incidence B l p = true ∧ Sum.elim incidence B l q = true

theorem catalog_of_no_rows (exclude : ScalesRows → False) : Goal := by
  classical
  rintro ⟨s,A,_,_,onPair,onSingle,onExtra,B,_,cover,two,_,meet,_,join,word⟩
  have roweq : A = incidence := by
    funext a p
    rcases p with (q | ⟨b,i⟩) | z
    · exact onPair a q
    · exact onSingle a b i
    · exact onExtra a z
  subst A
  have sp := support_of_word s (fun p hp => (two p hp).1) word
  have eq : s = fixedSupport := Finset.ext (fun p => (sp p).trans (support_complete p).symm)
  subst s
  exact exclude ⟨B,cover,meet,join⟩

def encodeBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, bits => encodeBits n bits ||| (if bits n then 2^n else 0)

theorem encodeBits_read (n : Nat) (bits : Nat → Bool) (k : Nat) :
    (encodeBits n bits).testBit k = (decide (k<n) && bits k) := by
  induction n with
  | zero => simp [encodeBits]
  | succ n ih =>
    rw [encodeBits,Nat.testBit_or,ih]
    by_cases eq : n = k
    · subst k
      cases h : bits n <;> simp [h]
    · cases h : bits n <;> by_cases small : k < n <;>
        simp [h,Nat.testBit_two_pow,eq,small,show (k<n+1) ↔ k<n by omega]

def ScalesRows.mask (G : ScalesRows) (lab : Fin 60 → P) (t : Sec) : Nat :=
  encodeBits 60 fun j => G.B (light t) (lab (Fin.ofNat 60 j))

def ScalesRows.insideExtension (G : ScalesRows) (lab : Fin 60 → P)
    (supportLab : ∀ i : Site, lab ⟨i.val,by omega⟩ = supportPoint i)
    (allHeavy : ∀ v p, incidence v p = true → ∃ j, lab j = p) :
    Extension (G.mask lab) P where
  point := lab
  secant t p := G.B (light t) p = true
  entry t j := by simp [mask,encodeBits_read,j.isLt]
  high t k large := by simp [mask,encodeBits_read, Nat.not_lt.mpr large]
  meet r s := by
    by_cases eq : r = s
    · subst s
      let i := (endpoints[r.val]!).1
      have h : G.B (light r) (supportPoint i) = true :=
        (G.onSupport _ _ (support_mem i)).mpr (mem_insert_self _ _)
      exact ⟨supportPoint i,h,h⟩
    · have ne : (Sum.inr (light r) : Fin 8 ⊕ Light) ≠ .inr (light s) :=
        fun e => eq (light_injective (Sum.inr.inj e))
      exact (G.meet _ _ ne).exists
  uniqueMeet r s ne x y rx sx ry sy := by
    have d : (Sum.inr (light r) : Fin 8 ⊕ Light) ≠ .inr (light s) :=
      fun e => ne (light_injective (Sum.inr.inj e))
    exact (G.meet _ _ d).unique ⟨rx,sx⟩ ⟨ry,sy⟩
  join x outside i := by
    rw [supportLab i]
    have diff : supportPoint i ≠ x := supportLab i ▸ outside ⟨i.val,by omega⟩
    obtain ⟨l,hl,uniq⟩ := G.join (supportPoint i) (support_mem i) x diff
    cases l with
    | inl v =>
      obtain ⟨j,hj⟩ := allHeavy v x hl.2
      exact (outside j hj).elim
    | inr e =>
      obtain ⟨t,rfl⟩ := light_surjective e
      exact ⟨t,⟨hl.2,hl.1⟩,fun u hu => light_injective
        (Sum.inr.inj (uniq (.inr (light u)) ⟨hu.2,hu.1⟩))⟩

theorem ScalesRows.not_listed (G : ScalesRows) (lab : Fin 60 → P)
    (supportLab : ∀ i : Site, lab ⟨i.val,by omega⟩ = supportPoint i)
    (allHeavy : ∀ v p, incidence v p = true → ∃ j, lab j = p)
    (i : Fin 16) : G.mask lab ≠ insideMatrix i := by
  intro eq
  exact no_sixteen_extension i P ⟨eq ▸ G.insideExtension lab supportLab allHeavy⟩

#print axioms ScalesRows.not_listed
end ScalesSearch
