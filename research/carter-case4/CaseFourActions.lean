import CaseFourFrame

namespace CaseFour

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

private theorem check0 : mapOK 0 = true := by decide
private theorem check1 : mapOK 1 = true := by decide
private theorem check2 : mapOK 2 = true := by decide
private theorem check3 : mapOK 3 = true := by decide
private theorem check4 : mapOK 4 = true := by decide
private theorem check5 : mapOK 5 = true := by decide
private theorem check6 : mapOK 6 = true := by decide
private theorem check7 : mapOK 7 = true := by decide
private theorem check8 : mapOK 8 = true := by decide
private theorem check9 : mapOK 9 = true := by decide
private theorem check10 : mapOK 10 = true := by decide
private theorem check11 : mapOK 11 = true := by decide
private theorem check12 : mapOK 12 = true := by decide
private theorem check13 : mapOK 13 = true := by decide
private theorem check14 : mapOK 14 = true := by decide
private theorem check15 : mapOK 15 = true := by decide

theorem all_preserve (g : Sym) : Preserves g := by
  match g with
  | 0 => exact preserves_of_ok check0
  | 1 => exact preserves_of_ok check1
  | 2 => exact preserves_of_ok check2
  | 3 => exact preserves_of_ok check3
  | 4 => exact preserves_of_ok check4
  | 5 => exact preserves_of_ok check5
  | 6 => exact preserves_of_ok check6
  | 7 => exact preserves_of_ok check7
  | 8 => exact preserves_of_ok check8
  | 9 => exact preserves_of_ok check9
  | 10 => exact preserves_of_ok check10
  | 11 => exact preserves_of_ok check11
  | 12 => exact preserves_of_ok check12
  | 13 => exact preserves_of_ok check13
  | 14 => exact preserves_of_ok check14
  | 15 => exact preserves_of_ok check15
  | ⟨n+16, h⟩ => omega

theorem global_lex {L P} {inc : L → P → Bool} (F : Frame inc) :
    ∃ G : Frame inc, ∀ g, (Lex.clauses true G.word (G.renamed g (all_preserve g)).word).all id = true :=
  canonical F all_preserve

end CaseFour
