module

public import BVS.Lrat.Chain

@[expose] public section
namespace CaseFour.Packed

/-- Read consecutive unsigned fields from the low end of a numeral. -/
def readFields {α : Type} (width : Nat) (decode : Nat → α) (count data : Nat) : List α :=
  Nat.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun _ rest n => decode (Nat.land n (Nat.sub (Nat.shiftLeft 1 width) 1)) ::
      rest (Nat.shiftRight n width)) count data

def lookupGroup (offsets data slot : Nat) : Option BVS.Clause :=
  let header := Nat.shiftRight offsets (Nat.mul slot 16)
  let low := Nat.land header 65535
  let high := Nat.land (Nat.shiftRight header 16) 65535
  some (readFields 15 (fun n => (Nat.shiftRight n 1, Nat.beq (Nat.land n 1) 0))
    (Nat.sub high low) (Nat.shiftRight data (Nat.mul low 15)))

def hints (count data : Nat) : List (Nat × Nat) :=
  readFields 40 (fun n => (Nat.shiftRight n 15, Nat.land n 32767)) count data

theorem finish {look : Nat → Option BVS.Clause} {base last : Nat}
    (chain : BVS.ChainL look base (last+1)) (positive : 1 ≤ last)
    (empty : look last = some []) (a : Nat → Bool)
    (initial : BVS.SatBelowL a look base) : False := by
  have h := chain a initial last [] positive (Nat.lt_succ_self last) empty
  exact Bool.noConfusion h

end CaseFour.Packed
