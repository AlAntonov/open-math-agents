import ScalesRankReduction

namespace ScalesSearch.Orbit
open Fast

def allSmall := Nat.sub (Nat.shiftLeft 1 (count 1)) 1
def removeRank (ranks i : Nat) := Nat.xor ranks (Nat.shiftLeft 1 i)

theorem initially_sound : RanksSound allSmall := by
  intro i hi miss
  change (((1 : Nat) <<< count 1)-1).testBit i = false at miss
  simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hi] at miss

theorem remove_sound {ranks i : Nat} (prior : RanksSound ranks) (deny : Denied 1 i) :
    RanksSound (removeRank ranks i) := by
  intro k hk bit
  by_cases same : i=k
  · exact same ▸ deny
  · apply prior k hk
    change (ranks ^^^ ((1 : Nat) <<< i)).testBit k = false at bit
    simpa [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.testBit_two_pow,same] using bit

#print axioms remove_sound
end ScalesSearch.Orbit
