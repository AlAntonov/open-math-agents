import ScalesDomainFilter

namespace ScalesSearch.Domains

/-- A bounded traversal of the set bits. Exhausting the budget on a nonempty
mask leaves the check unsuccessful. -/
def allBits (p : Nat → Bool) (budget : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun mask => Nat.beq mask 0)
    (fun _ rec mask => bif Nat.beq mask 0 then true else
      let j := Nat.log2 mask
      p j && rec (Nat.xor mask (Nat.shiftLeft 1 j))) budget

theorem allBits_sound {p n mask} (h : allBits p n mask = true) {i}
    (mem : mask.testBit i = true) : p i = true := by
  induction n generalizing mask with
  | zero =>
    have zero := Nat.eq_of_beq_eq_true h
    simp [zero] at mem
  | succ n ih =>
    have no : Nat.beq mask 0 = false := Bool.eq_false_iff.mpr (fun e => by
      rw [Nat.eq_of_beq_eq_true e] at mem; simp at mem)
    change (bif Nat.beq mask 0 then true else
      p mask.log2 && allBits p n (mask ^^^ (1 <<< mask.log2))) = true at h
    simp only [no,cond_false,Bool.and_eq_true] at h
    by_cases eq : mask.log2=i
    · exact eq ▸ h.1
    · apply ih h.2
      simp [Nat.testBit_xor,mem,eq,show (1 : Nat) <<< mask.log2 = 2^mask.log2 by simp [Nat.shiftLeft_eq]]

def empty (d : Masks) := (List.finRange 8).any (fun v => Nat.beq (d v) 0)

theorem live_not_empty {d x} (h : Live d x) : empty d = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨v,_,zero⟩ := List.any_eq_true.mp yes
  have atV := h v
  rw [Nat.eq_of_beq_eq_true zero] at atV
  simp at atV

/-- Rejection at a leaf may use a previously proved obstruction. The branch
rule only assumes that refinement preserves every live clique. -/
def check (g : Graph) (refineD : Masks → Masks) (leaf : Masks → Bool)
    (budget : Nat) : List Vertex → Masks → Bool
  | [], d => empty d || leaf d
  | u::rest, d => empty d || allBits (fun i =>
      check g refineD leaf budget rest (refineD (restrict g d u i))) budget (d u)

theorem check_sound {g refineD leaf budget x}
    (hc : Clique g x) (refinement : ∀ d, Live d x → Live (refineD d) x)
    (endpoint : ∀ d, Live d x → leaf d = false) (plan : List Vertex) (d : Masks)
    (alive : Live d x) : check g refineD leaf budget plan d = false := by
  induction plan generalizing d with
  | nil => simp [check,live_not_empty alive,endpoint d alive]
  | cons u rest ih =>
    simp only [check,live_not_empty alive,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro ok
    have child := allBits_sound ok (alive u)
    have no := ih _ (refinement _ (restrict_live hc alive u))
    simp [no] at child

#print axioms check_sound
end ScalesSearch.Domains
