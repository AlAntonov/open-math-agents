import CaseFourClauses
import CaseFourLocalRules
import CaseFourComparisons

namespace CaseFour.CNF

def localClauses := localRules.filterMap ColRule.emit
def globalClauses := ((List.finRange 16).drop 1).flatMap (fun g => compareRules g 0 none (compared g))
def formula := geometric ++ localClauses ++ globalClauses

theorem model_of_plane {A : Matrix} (H : Plane A) (S : PlaneIndex → Prop)
    (even : ∀ l, Even (physicalSupport A S l).card)
    (fits : ProfileTransport.Fits (fun l p => A l p = true) S ProfileTransport.Carter.pattern2_1.survivor) :
    ∃ a, Satisfies a formula := by
  obtain ⟨N⟩ := normal_form H S even fits
  refine ⟨valuation N, ?_⟩
  intro c hc
  simp only [formula,List.mem_append] at hc
  rcases hc with (geo | loc) | glob
  · exact geometric_sound N H _ (fun _ _ => rfl) _ geo
  · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp loc
    exact z.sound N H _ (fun _ _ => rfl) _ hz
  · obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp glob
    exact comparison_sound N g _ hg

theorem roundtrip (v : Var) : unnumber (number v) = v := by
  cases v with
  | entry p =>
    obtain ⟨r,c⟩ := p
    change unnumber (111*r.val+c.val+1) = Var.entry (r,c)
    have hb : 111*r.val+c.val+1 ≤ 8834 := by have := r.isLt; have := c.isLt; omega
    rw [unnumber,if_pos hb]
    congr 1
    apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.ofNat]
    all_goals have := r.isLt; have := c.isLt; omega
  | aux g k =>
    have hg := g.isLt
    by_cases ok : 0 < g.val ∧ k < 155
    · simp only [number,if_pos ok,unnumber,if_neg (show ¬ 8835+155*(g.val-1)+k ≤ 8834 by omega),
        if_pos (show 8835+155*(g.val-1)+k ≤ 11159 by omega),Var.aux.injEq,Fin.ext_iff,Fin.ofNat]
      constructor <;> omega
    · simp only [number,if_neg ok,unnumber,if_neg (show ¬ 11160+16*k+g.val ≤ 8834 by omega),
        if_neg (show ¬ 11160+16*k+g.val ≤ 11159 by omega),Var.aux.injEq,Fin.ext_iff,Fin.ofNat]
      constructor <;> omega

def dimacs := formula.map (fun c => c.map fun l => (number l.1,l.2))
def NumericModel (a : Nat → Bool) :=
  ∀ c ∈ dimacs, ∃ l ∈ c, a l.1 = l.2

theorem dimacs_model_of_plane {A : Matrix} (H : Plane A) (S : PlaneIndex → Prop)
    (even : ∀ l, Even (physicalSupport A S l).card)
    (fits : ProfileTransport.Fits (fun l p => A l p = true) S ProfileTransport.Carter.pattern2_1.survivor) :
    ∃ a, NumericModel a := by
  obtain ⟨a, ha⟩ := model_of_plane H S even fits
  refine ⟨fun n => a (unnumber n), ?_⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l,hl,yes⟩ := ha d hd
  exact ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,by simpa [roundtrip] using yes⟩

end CaseFour.CNF
