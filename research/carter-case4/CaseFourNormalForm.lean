import CaseFourRealization
import CaseFourBlockMarks

namespace CaseFour

inductive Position
  | initial (i : Fin 28)
  | block (g : Block) (i : Fin (width g))
  deriving DecidableEq

def encode : Position → FullCol
  | .initial i => ⟨i.val, by omega⟩
  | .block g i => blockCol g i

def decode (c : FullCol) : Position :=
  if h : c.val < 28 then .initial ⟨c.val,h⟩
  else if hs : c.val < 60 then
    let g : Block := ⟨(c.val - 28) / 4, by omega⟩
    .block g ⟨(c.val-28) % 4, by
      have ne : g.val ≠ 8 := by dsimp [g]; omega
      simp [width,ne,Nat.mod_lt _ (by decide : 0 < 4)]⟩
  else .block 8 ⟨c.val-60,by change c.val-60 < 5; omega⟩

theorem decode_encode : ∀ p, decode (encode p) = p := by
  intro p
  cases p with
  | initial i => exact (by decide : ∀ i : Fin 28, decode (encode (.initial i)) = .initial i) i
  | block g i => exact (by decide : ∀ g (i : Fin (width g)), decode (blockCol g i) = .block g i) g i

def numbering : Position ≃ FullCol where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := by decide

abbrev BlockPerm := (g : Block) → Equiv.Perm (Fin (width g))
def move (σ : BlockPerm) : Position → Position
  | .initial j => .initial j
  | .block g i => .block g (σ g i)

def shuffle (σ : BlockPerm) : Equiv.Perm FullCol :=
  numbering.symm.trans <| Equiv.trans
    (show Equiv.Perm Position from
      ⟨move σ,move (fun g => (σ g).symm), by intro p; cases p <;> simp [move],
        by intro p; cases p <;> simp [move]⟩) numbering

theorem shuffle_encode (σ : BlockPerm) (p : Position) :
    shuffle σ (encode p) = encode (move σ p) := by
  change encode (move σ (decode (encode p))) = _
  rw [decode_encode]

theorem shuffle_low (σ : BlockPerm) (c : FullCol) (h : c.val < 28) : shuffle σ c = c :=
  shuffle_encode σ (.initial ⟨c.val,h⟩)

theorem shuffle_block (σ : BlockPerm) (g : Block) (i : Fin (width g)) :
    shuffle σ (blockCol g i) = blockCol g (σ g i) := shuffle_encode σ (.block g i)

def base (r : Row) (c : FullCol) : Option Bool :=
  if h : c.val < 60 then known r ⟨c.val,h⟩
  else if r.val < 8 then some false else if r.val = 17 then some true else none

theorem base_invariant (σ : BlockPerm) (r : Row) (c : FullCol) :
    base r (shuffle σ c) = base r c := by
  obtain ⟨p,rfl⟩ := numbering.surjective c
  change base r (shuffle σ (encode p)) = base r (encode p)
  rw [shuffle_encode]
  cases p with
  | initial i => rfl
  | block g i =>
    have allSimple : ∀ (r : Row) (g : Block) (i : Fin (width g)),
        base r (blockCol g i) = base r (blockCol g ⟨0,by unfold width; split <;> decide⟩) := by decide
    exact (allSimple r g _).trans (allSimple r g i).symm

theorem Labeling.base_sound {A} (G : Labeling A) (r c b) (h : base r c = some b) :
    G.bit r c = b := by
  unfold base at h
  split at h
  next hc =>
    let j : Col := ⟨c.val,hc⟩
    have ec : old j = c := rfl
    rw [Labeling.bit,← ec,G.inside]
    exact G.frame.fixed _ _ _ h
  next hc =>
    let j : Fin 5 := ⟨c.val-60,by omega⟩
    have ec : extra j = c := Fin.ext (by dsimp [extra,j]; omega)
    rw [Labeling.bit,← ec]
    split at h
    next hr =>
      let i : Fin 8 := ⟨r.val,hr⟩
      exact ((G.outside j).2 i).trans (Option.some.inj h)
    next =>
      split at h
      next e =>
        have er : r = 17 := Fin.ext e
        exact er ▸ (G.outside j).1.trans (Option.some.inj h)
      next => contradiction

structure NormalForm (A : Matrix) where
  labels : Labeling A
  global : ∀ g, (Lex.clauses true labels.frame.word (labels.frame.renamed g (all_preserve g)).word).all id = true
  perm : BlockPerm
  row : (g : Block) → Fin (width g) → Row
  rank : (g : Block) → Fin (width g) → Fin (marks g).length
  chosen : ∀ g i, known (row g i) (small (pivot g)) = some true ∧
    labels.bit (row g i) (blockCol g (perm g i)) = true ∧
    (marks g)[(rank g i).val]! = (row g i).val
  increasing : ∀ g, StrictMono (rank g)

theorem normal_form {A : Matrix} (H : Plane A) (S : PlaneIndex → Prop)
    (even : ∀ l, Even (physicalSupport A S l).card)
    (fits : ProfileTransport.Fits (fun l p => A l p = true) S
      ProfileTransport.Carter.pattern2_1.survivor) : Nonempty (NormalForm A) := by
  classical
  obtain ⟨G,global⟩ := canonical_labeling_of_pattern H S even fits
  choose row rank perm marked inc using block_sortable H G
  exact ⟨⟨G,global,perm,fun g i => row g (perm g i),fun g i => rank g (perm g i),
    fun g i => marked g (perm g i),inc⟩⟩

def NormalForm.bit {A} (N : NormalForm A) (r c) := N.labels.bit r (shuffle N.perm c)

theorem NormalForm.fixed {A} (N : NormalForm A) (r c b) (h : base r c = some b) :
    N.bit r c = b := N.labels.base_sound _ _ _ ((base_invariant _ _ _).trans h)

end CaseFour
