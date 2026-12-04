import ScalesPointRanges
import ScalesTableAgreement

/-! Index the geometric pencil enumeration by the fields used during search. -/

namespace ScalesSearch.Fast

def starts := #[0,6,12,20,23,29,35,41,47,53,59,67,70,402,754,1106,1438,1770,2122,2474]
def sizes := #[6,6,8,3,6,6,6,6,6,6,8,3,332,352,352,332,332,352,352,332]
def indexes (k : Kind) := (List.range sizes[k.val]!).map (fun t => starts[k.val]!+t)
def atIndex (i : Nat) : Pencil := ⟨Fin.ofNat 20 (kindAt i),maskAt i⟩

theorem range_spec (k : Kind) : pencils k.val = (indexes k).map maskAt := by
  fin_cases k <;> simp only [indexes,List.map_map,Function.comp_def]
  · exact maskRange0
  · exact maskRange1
  · exact maskRange2
  · exact maskRange3
  · exact maskRange4
  · exact maskRange5
  · exact maskRange6
  · exact maskRange7
  · exact maskRange8
  · exact maskRange9
  · exact maskRange10
  · exact maskRange11
  · exact maskRange12
  · exact maskRange13
  · exact maskRange14
  · exact maskRange15
  · exact maskRange16
  · exact maskRange17
  · exact maskRange18
  · exact maskRange19

theorem kind_spec (k : Kind) (i : Nat) (mem : i ∈ indexes k) : (atIndex i).kind = k := by
  have check : ∀ v : Kind, (indexes v).all (fun j => kindAt j == v.val) = true := by decide +kernel
  have eq := beq_iff_eq.mp (List.all_eq_true.mp (check k) i mem)
  exact Fin.ext (by change kindAt i % 20 = k.val; rw [eq,Nat.mod_eq_of_lt k.isLt])

theorem stored_table : pencilTable = (List.range 2806).map atIndex := by
  have allSlots : (List.finRange 20).flatMap indexes = List.range 2806 := by
    set_option maxRecDepth 20000 in decide +kernel
  rw [← allSlots,List.map_flatMap]
  unfold pencilTable
  apply congrArg (fun f : Kind → List Pencil => (List.finRange 20).flatMap f)
  funext k
  rw [← fast_pencils,range_spec,List.map_map]
  apply List.map_congr_left
  intro i hi
  change (⟨k,maskAt i⟩ : Pencil) = ⟨(atIndex i).kind,maskAt i⟩
  rw [kind_spec k i hi]

theorem table_lookup {i : Nat} (h : i < 2806) : pencilTable[i]? = some (atIndex i) := by
  simp [stored_table,h]

#print axioms table_lookup
end ScalesSearch.Fast
