import ScalesEndpointRoster
import ScalesRealClique

namespace ScalesSearch.Orbit
open Fast CaseFour.Scales

theorem endpoint_impossible (G : ScalesRows) (c : Coordinates (toFrameTuple G)) (s : Fin 16)
    (same : ∀ v, c.tuple v = endpoint s.val v.val) : False := by
  have line (v : Fin 8) : (toFrameTuple G).tiles v = (endpointLine s v).toFinset := by
    have dec := number_decode (t:=(c.label v).val) (c.bound v)
    rw [c.represents]
    unfold endpointLine
    rw [← same v]
    exact congrArg List.toFinset (by
      change stateList v.val (c.label v).val (c.rank v) =
        stateList v.val (numberT v.val (c.tuple v)) (numberI v.val (c.tuple v))
      rw [show numberT v.val (c.tuple v) = _ from dec.1,
          show numberI v.val (c.tuple v) = _ from dec.2])
  have lookup (v : Fin 8) (j : Nat) (hj : j ∈ endpointLine s v) :
      pencilTable[j]? = some (atIndex j) :=
    table_lookup (((toFrameTuple G).frames v).typed j ((line v).symm ▸ List.mem_toFinset.mpr hj)).1
  have usedAt (p : Pencil) : used (rowChoice G) p ↔ ∃ z, listedRoster (board s) z = p := by
    constructor
    · rintro ⟨v,j,bit,hp⟩
      have hit : j ∈ (toFrameTuple G).tiles v := (code_read _ _).mp bit
      rw [line] at hit
      obtain ⟨z,hz⟩ := (endpoint_roster s j).mp ⟨v,List.mem_toFinset.mp hit⟩
      refine ⟨z,(board_columns _ z).symm.trans ?_⟩
      rw [hz]
      exact Option.some.inj ((lookup _ _ (List.mem_toFinset.mp hit)).symm.trans hp)
    · rintro ⟨z,rfl⟩
      obtain ⟨v,hv⟩ := (endpoint_roster s _).mpr ⟨z,rfl⟩
      have hit : columnId (board s) z ∈ (toFrameTuple G).tiles v := (line v).symm ▸ List.mem_toFinset.mpr hv
      exact ⟨v,_,(code_read _ _).mpr hit,(lookup _ _ hv).trans (congrArg some (board_columns _ _))⟩
  have ext := G.extension_of_roster (listedRoster (board s))
    (fun z => (G.used_iff _).mp ((usedAt _).mpr ⟨z,rfl⟩))
    (fun z => (usedAt _).mp ((G.used_iff _).mpr ⟨z,rfl⟩))
  exact no_sixteen_extension (board s) P (roster_matrix (board s) ▸ ext)

#print axioms endpoint_impossible
end ScalesSearch.Orbit
