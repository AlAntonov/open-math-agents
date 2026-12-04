import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import CaseFourScalesRows
import CaseFourRootRanges
import CaseFourChainLift

namespace CaseFour.Scales
open Finset Packed

theorem catalog_of_table
    (roots : ∀ {X : Matrix} (N : NormalForm X), FrameGeometry X →
      RootRange (CNF.numericVal N) 1 193299)
    (conflict : ∀ a, BVS.SatBelowL a look 193299 → False) :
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
  apply conflict (CNF.numericVal N)
  intro i c hi bound hit
  exact roots N H i hi bound c ((look_early (by omega)).symm.trans hit)

#print axioms catalog_of_table
end CaseFour.Scales
