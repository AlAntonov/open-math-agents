module
public import CaseFourTable

namespace CaseFour.Packed

public theorem look_early {i : Nat} (h : i < 262144) : look i = earlyLook i := by
  have yes : Nat.blt i 262144 = true := Nat.ble_eq_true_of_le h
  simp only [look, yes, cond_true]

public theorem liftEarly {s e : Nat} (hs : s ≤ e) (he : e ≤ 262144)
    (p : BVS.ChainL earlyLook s e) : BVS.ChainL look s e := by
  intro a h i c hi bound hit
  apply p a ?_ i c hi bound ((look_early (by omega)).symm.trans hit)
  intro j d hj lim found
  exact h j d hj lim ((look_early (by omega)).trans found)

end CaseFour.Packed
