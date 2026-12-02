import CaseFourIncidence
import CaseFourColumns
import CaseFourPivots

namespace CaseFour

abbrev Block := Fin 9
def width (g : Block) := if g.val = 8 then 5 else 4
def blockCol (g : Block) (i : Fin (width g)) : FullCol :=
  ⟨28 + 4*g.val + i.val, by have := i.isLt; unfold width at this; split at this <;> omega⟩
def anchor (g : Block) : Row := if g.val = 8 then 17 else Fin.ofNat 80 g.val
def pivot (g : Block) : Fin 16 := Fin.ofNat 16 pivots[g.val]!
def marks (g : Block) := markTable[g.val]!.toList

private theorem anchor_spec {A} (G : Labeling A) (g : Block) (j : Fin (width g)) :
    G.bit (anchor g) (blockCol g j) = true := by
  by_cases h : g.val = 8
  · let i : Fin 5 := ⟨j.val,by simpa [width,h] using j.isLt⟩
    have ec : blockCol g j = extra i := Fin.ext (by dsimp [blockCol,extra,i]; omega)
    simpa [anchor,h,Labeling.bit,ec] using (G.outside i).1
  · have lo : (blockCol g j).val < 60 := by have := j.isLt; simp [width,h] at this; dsimp [blockCol]; omega
    let c : Col := ⟨_,lo⟩
    have tab : ∀ (b : Block) (t : Fin (width b)), b.val ≠ 8 →
      known (anchor b) (Fin.ofNat 60 (blockCol b t).val) = some true := by decide
    have ec : old c = blockCol g j := rfl
    rw [Labeling.bit, ← ec, G.inside]
    apply G.frame.fixed
    simpa [Fin.ofNat, Nat.mod_eq_of_lt lo, c] using tab g j h

private theorem pivot_off {A} (G : Labeling A) (g : Block) :
    A (G.frame.row (anchor g)) (G.frame.col (small (pivot g))) = false := by
  have table : ∀ b : Block, known (anchor b) (small (pivot b)) = some false := by decide
  exact G.frame.fixed _ _ _ (table g)

private def sieve (g : Block) (r : Row) : Bool :=
  !(known r (small (pivot g)) == some true) || (marks g).contains r.val ||
  decide (r.val < 8) ||
  (List.finRange 16).any fun a => known r (small a) == some true &&
    known (anchor g) (small a) == some true

private theorem sieve_ok (g : Block) (r : Row) : sieve g r = true := by
  have check : (List.finRange 9).all (fun b => (List.finRange 80).all (sieve b)) = true := by decide
  exact List.all_eq_true.mp (List.all_eq_true.mp check g (List.mem_finRange _)) r (List.mem_finRange _)

private theorem other_heavy {A} (G : Labeling A) (g : Block) (i : Fin (width g))
    (h : Fin 8) (ne : heavy h ≠ anchor g) : G.bit (heavy h) (blockCol g i) = false := by
  by_cases last : g.val = 8
  · let j : Fin 5 := ⟨i.val,by simpa [width,last] using i.isLt⟩
    have ec : blockCol g i = extra j := Fin.ext (by dsimp [blockCol,extra,j]; omega)
    simpa [Labeling.bit,ec] using (G.outside j).2 h
  · have lo : (blockCol g i).val < 60 := by have := i.isLt; simp [width,last] at this; dsimp [blockCol]; omega
    let c : Col := ⟨_,lo⟩
    have tab : ∀ (b : Block) (t : Fin (width b)) (k : Fin 8), b.val ≠ 8 →
      heavy k ≠ anchor b → known (heavy k) (Fin.ofNat 60 (blockCol b t).val) = some false := by decide
    have ec : old c = blockCol g i := rfl
    rw [Labeling.bit, ← ec, G.inside]
    apply G.frame.fixed
    simpa [Fin.ofNat,Nat.mod_eq_of_lt lo,c] using tab g i h last ne

theorem mark_exists_frame {A} (H : FrameGeometry A) (G : Labeling A) (g : Block) (i : Fin (width g)) :
    ∃ r : Row, known r (small (pivot g)) = some true ∧ G.bit r (blockCol g i) = true ∧
       r.val ∈ marks g := by
  have ne (a : Fin 16) : old (small a) ≠ blockCol g i := by
    intro eq
    have v := congrArg Fin.val eq
    dsimp [old, small, blockCol] at v
    omega
  obtain ⟨r,rp,ri⟩ := point_join_frame H G (pivot g) (blockCol g i) (ne _)
  have rr : r ≠ anchor g := by
    intro eq
    have yes := G.frame.fixed _ _ _ rp
    rw [eq,pivot_off G g] at yes
    contradiction
  refine ⟨r,rp,ri,?_⟩
  have test := sieve_ok g r
  simp only [sieve,rp,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.contains_iff_mem,decide_eq_true_eq,List.any_eq_true,List.mem_finRange,true_and,
    Bool.and_eq_true,beq_iff_eq] at test
  rcases test with (mem | h) | ⟨a,ha,oa⟩
  · exact mem
  · let k : Fin 8 := ⟨r.val,h⟩
    have eq : heavy k = r := rfl
    have no := other_heavy G g i k (eq ▸ rr)
    rw [eq,ri] at no
    contradiction
  · have on₁ : G.bit r (old (small a)) = true := by simpa [Labeling.bit,G.inside] using G.frame.fixed _ _ _ ha
    have on₂ : G.bit (anchor g) (old (small a)) = true := by simpa [Labeling.bit,G.inside] using G.frame.fixed _ _ _ oa
    have no := rectangles_frame H G rr (ne a) on₁ on₂ ri
    rw [anchor_spec] at no
    contradiction

theorem mark_exists {A} (H : Plane A) (G : Labeling A) (g : Block) (i : Fin (width g)) :
    ∃ r : Row, known r (small (pivot g)) = some true ∧ G.bit r (blockCol g i) = true ∧
       r.val ∈ marks g :=
  mark_exists_frame H.frameGeometry G g i

theorem block_sortable_frame {A} (H : FrameGeometry A) (G : Labeling A) (g : Block) :
    ∃ (row : Fin (width g) → Row) (rank : Fin (width g) → Fin (marks g).length)
      (σ : Equiv.Perm (Fin (width g))),
      (∀ i, known (row i) (small (pivot g)) = some true ∧ G.bit (row i) (blockCol g i) = true ∧
        (marks g)[(rank i).val]! = (row i).val) ∧ StrictMono (rank ∘ σ) := by
  classical
  choose row pk hit mem using mark_exists_frame H G g
  let rank := fun i => (⟨(marks g).idxOf (row i).val, List.idxOf_lt_length_of_mem (mem i)⟩ :
    Fin (marks g).length)
  have er (i) : (marks g)[(rank i).val]! = (row i).val := by
    simp [rank, List.idxOf_lt_length_of_mem (mem i)]
  have inj : Function.Injective rank := by
    intro i j eq
    have same : row i = row j := Fin.ext (by rw [← er i,← er j,eq])
    by_contra ne
    have dc : blockCol g i ≠ blockCol g j := fun e => ne (Fin.ext (by
      have v := congrArg Fin.val e; dsimp [blockCol] at v; omega))
    have da : anchor g ≠ row i := by
      intro e
      have yes := G.frame.fixed _ _ _ (pk i)
      rw [← e,pivot_off G g] at yes
      contradiction
    have no := rectangles_frame H G da dc (anchor_spec G g i) (hit i) (anchor_spec G g j)
    rw [same, hit] at no
    contradiction
  obtain ⟨σ,hs⟩ := Columns.sort_block rank inj
  exact ⟨row,rank,σ,fun i => ⟨pk i,hit i,er i⟩,hs⟩

theorem block_sortable {A} (H : Plane A) (G : Labeling A) (g : Block) :
    ∃ (row : Fin (width g) → Row) (rank : Fin (width g) → Fin (marks g).length)
      (σ : Equiv.Perm (Fin (width g))),
      (∀ i, known (row i) (small (pivot g)) = some true ∧ G.bit (row i) (blockCol g i) = true ∧
        (marks g)[(rank i).val]! = (row i).val) ∧ StrictMono (rank ∘ σ) :=
  block_sortable_frame H.frameGeometry G g

end CaseFour
