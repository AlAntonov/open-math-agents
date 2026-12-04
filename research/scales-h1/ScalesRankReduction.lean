import ScalesRealClique
import ScalesNormalizeTuple
import ScalesRankTree
import ScalesRankDomain

namespace ScalesSearch.Orbit
open Domains Fast Move

def RanksSound (ranks : Nat) := ∀ i, i < count 1 → ranks.testBit i = false → Denied 1 i

theorem domain_live {ranks : Nat} (allowed : RanksSound ranks) {T} (c : Coordinates T) :
    Live (domainOf ranks) c.tuple := by
  intro v
  by_cases small : Nat.beq (sourceOf v.val) 1 = true
  · simp only [domainOf,small,cond_true]
    apply glue_read _ _ (c.label v)
    by_contra miss
    have eq := Nat.eq_of_beq_eq_true small
    have b := c.bound v
    change c.rank v < count (sourceOf v.val) at b
    have no := allowed _ (eq ▸ b) (Bool.eq_false_iff.mpr miss)
    exact (forbidden_orientation (T:=T) (t:=c.label v) (eq.symm ▸ no) b) (c.represents v)
  · simp only [domainOf,Bool.eq_false_iff.mpr small,cond_false]
    change ((1 <<< (4*domainSize v.val))-1).testBit (c.rank v+domainSize v.val*(c.label v).val) = true
    have bound := c.bound v
    have labelBound : (c.label v).val+1 ≤ 4 := (c.label v).isLt
    have hi := Nat.mul_le_mul_left (domainSize v.val) labelBound
    rw [Nat.mul_succ,Nat.mul_comm _ 4] at hi
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,show c.rank v+domainSize v.val*(c.label v).val < 4*domainSize v.val by omega]

noncomputable def rootCoordinates (T : FrameTuple) (i : Nat) (hi : i < count 1)
    (root : T.tiles 1 = (rep 1 i).ids.toFinset) : Coordinates T where
  label v := if v=1 then 0 else (coordinates T).label v
  rank v := if v=1 then i else (coordinates T).rank v
  bound v := by
    by_cases eq : v=1
    · subst v
      simp only [eq_self,ite_true]
      change i < domainSize 1
      rw [show domainSize 1 = count 1 by decide +kernel]
      exact hi
    · simpa [eq] using (coordinates T).bound v
  represents v := by
    by_cases eq : v=1
    · subst v
      simp only [ite_true,eq_self]
      change T.tiles 1 = ((rep 1 i).ids.map id).toFinset
      simpa using root
    · simpa [eq] using (coordinates T).represents v

theorem deny_rank {ranks i : Nat} (previous : RanksSound ranks) (hi : i < count 1)
    {g : Graph} (valid : ∀ {T : FrameTuple} (c : Coordinates T), Clique g c.tuple) (depth tape rest : Nat)
    (checked : readTree g depth (restrict g (domainOf ranks) 1 i) tape = some rest) : Denied 1 i := by
  intro T realization
  let c := rootCoordinates T i hi realization
  have atRoot : c.tuple 1 = i := by simp [c,Coordinates.tuple,rootCoordinates,number]
  have live := restrict_live (valid c) (domain_live previous c) 1
  rw [atRoot] at live
  exact tree_refutes (valid c) depth live checked

#print axioms deny_rank
end ScalesSearch.Orbit
