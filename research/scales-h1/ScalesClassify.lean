import ScalesRoster
import ScalesCompatible

/-! Identify the exterior pencils of the sixteen listed matrices independently of their labels. -/

namespace ScalesSearch
open CaseFour.Scales Finset

def listedRoster (i : Fin 16) (c : Fin 44) : Pencil :=
  ⟨if h : c.val < 12 then ⟨c.val,by omega⟩ else ⟨12+(c.val-12)/4,by omega⟩,
   encodeBits 72 fun t => (insideMatrix i (Fin.ofNat 72 t)).testBit (16+c.val)⟩

theorem roster_matrix (i : Fin 16) : rosterMask (listedRoster i) = insideMatrix i := by
  have bounds : ∀ (a : Fin 16) (r : Sec), insideMatrix a r < 2^60 ∧
      insideMatrix a r % 2^16 = tile r := by decide +kernel
  funext r
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [rosterMask,encodeBits_read]
  by_cases small : k < 60
  · simp only [small,decide_true,Bool.true_and]
    by_cases first : k < 16
    · rw [if_pos first,← (bounds i r).2,Nat.testBit_mod_two_pow]
      simp [first]
    · rw [if_neg first]
      have index : (k-16)%44 = k-16 := Nat.mod_eq_of_lt (by omega)
      simp [listedRoster,encodeBits_read,r.isLt,index,show 16+(k-16)=k by omega]
  · have high := Nat.testBit_lt_two_pow (i:=k) (lt_of_lt_of_le (bounds i r).1
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    simp [small,high]

def used (rows : Fin 8 → Nat) (p : Pencil) : Prop :=
  ∃ v j, (rows v).testBit j = true ∧ pencilTable[j]? = some p

theorem ScalesRows.used_iff (G : ScalesRows) (p : Pencil) :
    used (rowChoice G) p ↔ ∃ z, assigned G z = p := by
  constructor
  · rintro ⟨v,j,bit,lookup⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp ((code_read _ _).mp bit)
    exact ⟨z,Option.some.inj ((index_read G z).symm.trans lookup)⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := (by decide +kernel : ∀ k : Kind, ∃ v, through v k = true) (labelKind z)
    exact ⟨v,chosenIndex G z,(code_read _ _).mpr (mem_image.mpr ⟨z,by simpa [active] using hv,rfl⟩),
      index_read G z⟩

/-- The finite classification needed to close the catalogue goal. -/
def CompleteRosters : Prop := ∀ rows : Fin 8 → Nat,
  (∀ v, rows v ∈ lineOptions v) →
  (∀ u v a b, (rows u).testBit a = true → (rows v).testBit b = true →
    compatible (pencilTable[a]?.getD default) (pencilTable[b]?.getD default) = true) →
  ∃ i, ∀ p, used rows p ↔ ∃ c, listedRoster i c = p

theorem catalog_of_complete_rosters (classify : CompleteRosters) : Goal := by
  apply catalog_of_no_rows
  intro G
  obtain ⟨i,found⟩ := classify (rowChoice G) G.line_option G.choiceCompatible
  have ext := G.extension_of_roster (listedRoster i)
    (fun c => (G.used_iff _).mp ((found _).mpr ⟨c,rfl⟩))
    (fun z => (found _).mp ((G.used_iff _).mpr ⟨z,rfl⟩))
  exact no_sixteen_extension i P (roster_matrix i ▸ ext)

#print axioms catalog_of_complete_rosters
end ScalesSearch
