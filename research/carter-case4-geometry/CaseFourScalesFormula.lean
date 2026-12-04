import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import CaseFourScalesRows
import CaseFourFormula

namespace CaseFour.Scales

/-- The catalogue's partial matrix already supplies every incidence used by the encoding. -/
theorem catalog_of_no_frame
    (empty : ∀ {X : Matrix}, NormalForm X → FrameGeometry X → False) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro ⟨s,A,_,_,onPair,onSingle,onExtra,B,sizes,cover,two,_,meet,_,_,word⟩
  have roweq : A = incidence := by
    funext a p
    rcases p with (q | ⟨b,i⟩) | z
    · exact onPair a q
    · exact onSingle a b i
    · exact onExtra a z
  subst A
  have word' : edgeWord (outsideEdge s) = 0x3da1087 := word
  have sp := support_of_word s (fun p hp => (two p hp).1) word'
  have fits := fits_of_extension (fun a p => incidence a p = true) (fun p => p ∈ s)
    id Function.injective_id (fun _ _ => Iff.rfl) sp
  obtain ⟨X,H,⟨N⟩⟩ := normalized_of_secants B cover fits sizes meet
  exact empty N H

/-- An ordinary DIMACS refutation suffices for the exact Scales H1. -/
theorem catalog_of_dimacs (noModel : ∀ a, ¬ CNF.NumericModel a) :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  apply catalog_of_no_frame
  intro X N H
  have sat : CNF.Satisfies (CNF.valuation N) CNF.formula := by
    intro c hc
    simp only [CNF.formula,List.mem_append] at hc
    rcases hc with (geo | loc) | glob
    · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp geo
      exact z.sound_frame N H _ (fun _ _ => rfl) _ hz
    · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp loc
      exact z.sound_frame N H _ (fun _ _ => rfl) _ hz
    · obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp glob
      exact CNF.comparison_sound N g _ hg
  apply noModel (fun n => CNF.valuation N (CNF.unnumber n))
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l,hl,yes⟩ := sat d hd
  exact ⟨_, List.mem_map.mpr ⟨l,hl,rfl⟩, by simpa [CNF.roundtrip] using yes⟩

#print axioms catalog_of_dimacs
end CaseFour.Scales
