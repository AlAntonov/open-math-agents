import ScalesHeavyPoints

namespace ScalesSearch
open CaseFour.Scales Finset

def Roster := Fin 44 → Pencil
def rosterMask (rep : Roster) (r : Sec) := encodeBits 60 (fun k =>
  if k < 16 then (tile r).testBit k else (rep (Fin.ofNat 44 (k-16))).mask.testBit r.val)

theorem ScalesRows.hits_secant (G : ScalesRows) (z : Label) : ∃ t, G.B (light t) (extPt z) = true := by
  have any : ∀ k : Kind, ∃ i : Site, (uncovered (exteriorPoint k 0)).testBit i.val = true := by decide +kernel
  obtain ⟨i,hi⟩ := any (labelKind z)
  obtain ⟨off,same,_⟩ := point_type (labelKind z) (copyNumber z)
  rw [← same] at hi
  obtain ⟨j,⟨hj,_⟩,_⟩ := (G.pencil_cover _ off).position i.val hi
  obtain ⟨t,_,ht⟩ := mem_selected.mp hj
  exact ⟨t,ht⟩

theorem ScalesRows.assigned_injective (G : ScalesRows) : Function.Injective (assigned G) := by
  intro z w eq
  have kind := congrArg Pencil.kind eq
  change labelKind z = labelKind w at kind
  obtain ⟨v,hv⟩ := (by decide +kernel : ∀ k : Kind, ∃ v, through v k = true) (labelKind z)
  obtain ⟨t,hit⟩ := G.hits_secant z
  have bit : (assigned G z).mask.testBit t.val = true := (selected_read G _ t).mpr hit
  rw [eq] at bit
  exact G.one_exterior v t z w hv (kind ▸ hv) hit ((selected_read G _ t).mp bit)

/-- An unordered list of all the actual exterior pencils suffices to recover
the listed inside matrix; arbitrary private-point names disappear here. -/
theorem ScalesRows.extension_of_roster (G : ScalesRows) (rep : Roster)
    (sound : ∀ c, ∃ z, assigned G z = rep c)
    (exhaustive : ∀ z, ∃ c, rep c = assigned G z) :
    Nonempty (Extension (rosterMask rep) P) := by
  classical
  choose who lookup using sound
  let lab := fun c : Fin 60 => if h : c.val<16 then supportPoint ⟨c.val,h⟩
    else extPt (who ⟨c.val-16,by omega⟩)
  have sup (i : Site) : lab ⟨i.val,by omega⟩ = supportPoint i := by simp [lab,i.isLt]
  have ext (j : Fin 44) : lab ⟨16+j.val,by omega⟩ = extPt (who j) := by
    simp [lab,show ¬16+j.val<16 by omega]
  have cover (v : Fin 8) (p : P) (hp : incidence v p = true) : ∃ j, lab j = p := by
    by_cases h : p ∈ fixedSupport
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨_,sup i⟩
    · obtain ⟨z,rfl⟩ := exterior_complete p h v hp
      obtain ⟨j,hj⟩ := exhaustive z
      exact ⟨_,(ext j).trans (congrArg extPt (G.assigned_injective ((lookup j).trans hj)))⟩
  have equal : G.mask lab = rosterMask rep := by
    funext t
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [ScalesRows.mask,rosterMask,encodeBits_read]
    by_cases small : k < 60
    · simp only [small,decide_true,Bool.true_and]
      by_cases first : k < 16
      · let i : Site := ⟨k,first⟩
        have eq : Fin.ofNat 60 k = ⟨i.val,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt small)
        rw [if_pos first,eq,sup i]
        exact Bool.eq_iff_iff.mpr ((G.onSupport _ _ (support_mem i)).trans (tile_site t i).symm)
      · let j : Fin 44 := ⟨k-16,by omega⟩
        have e : Fin.ofNat 60 k = ⟨16+j.val,by omega⟩ := Fin.ext (by dsimp [j,Fin.ofNat]; omega)
        have f : Fin.ofNat 44 (k-16) = j := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [if_neg first,e,ext j,f,← lookup j]
        exact Bool.eq_iff_iff.mpr (selected_read G (extPt (who j)) t).symm
    · simp [small]
  exact ⟨equal ▸ G.insideExtension lab sup cover⟩

#print axioms ScalesRows.extension_of_roster
end ScalesSearch
