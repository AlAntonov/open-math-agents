import CaseFourFixed

namespace CaseFour.CNF
inductive Var
  | entry (p : Cell)
  | aux (g : Sym) (position : Nat)
  deriving DecidableEq, Repr

abbrev Lit := Var × Bool
abbrev Clause := List Lit
abbrev Val := Var → Bool
def Holds (a : Val) (c : Clause) := ∃ l ∈ c, a l.1 = l.2
def Satisfies (a : Val) (f : List Clause) := ∀ c ∈ f, Holds a c
def atom (r : Row) (c : FullCol) (b : Bool) : Lit := (.entry (r,c),b)
def closed (p : Cell) := table closedNegative p.1 p.2

def reduce (b : Bool) (xs : List Cell) : Option Clause :=
  if xs.any (fun p => closed p == some b) then none else
    some ((xs.filter fun p => (closed p).isNone).map fun p => (Var.entry p,b))

inductive Geom
  | unit (r : Row) (c : FullCol)
  | rect (r s : Row) (c d : FullCol)
  | join (a : Fin 16) (c : FullCol)
  | meet (i : Fin 8) (r : Row)
  deriving Repr

def Geom.emit : Geom → Option Clause
  | .unit r c => (table inputNegative r c).map fun b => [atom r c b]
  | .rect r s c d => if r < s && c < d then reduce false [(r,c),(r,d),(s,c),(s,d)] else none
  | .join a c => if c.val < 16 then none else reduce true
      (((List.finRange 80).filter fun r => known r (small a) == some true).map fun r => (r,c))
  | .meet i r => if r.val < 8 then none else reduce true
      (((List.finRange 65).filter fun c => base (heavy i) c == some true).map fun c => (r,c))

def geometricRules : List Geom := Id.run do
  let rs := List.finRange 80
  let cs := List.finRange 65
  let mut f : Array Geom := #[]
  for r in rs do for c in cs do f := f.push (.unit r c)
  for r in rs do for s in rs do
    if r < s then
      let available := cs.filter fun c => closed (r,c) != some false && closed (s,c) != some false
      for c in available do for d in available do
        if c < d then f := f.push (.rect r s c d)
  for j in List.finRange 16 do for c in cs do
    if 16 ≤ c.val then f := f.push (.join j c)
  for i in List.finRange 8 do for r in rs do
    if 8 ≤ r.val then f := f.push (.meet i r)
  return f.toList

def geometric : List Clause := geometricRules.filterMap Geom.emit

abbrev Rank (g : Block) := Fin (marks g).length
def markedRow (g : Block) (k : Rank g) : Row := Fin.ofNat 80 (marks g)[k.val]!

inductive ColRule
  | corner (g : Block) (j : Fin (width g)) (k : Rank g)
  | inversion (g : Block) (i j : Fin (width g)) (big little : Rank g)

def ColRule.emit : ColRule → Option Clause
  | .corner g j k =>
    if k.val < j.val ∨ (marks g).length + j.val < k.val + width g then
      some [atom (markedRow g k) (blockCol g j) false] else none
  | .inversion g i j big little =>
    if i < j ∧ little < big then
      some [atom (markedRow g little) (blockCol g j) false,
            atom (markedRow g big) (blockCol g i) false] else none

abbrev Compared := Cell × Cell
def compared (g : Sym) : List Compared := lexCells.toList.map fun (r,c) =>
  let i := Fin.ofNat 80 r
  let j := Fin.ofNat 60 c
  ((i,old j),(rowMap g i,old (colMap g j)))

def flags (v : Cell → Bool) : Bool → List Compared → List Bool
  | _, [] => []
  | active, (x,y)::tail =>
    let next := active && (v x == v y)
    next :: flags v next tail

def valuation {A} (N : NormalForm A) : Val
  | .entry (r,c) => N.bit r c
  | .aux g k => (flags (fun p => N.bit p.1 p.2) true (compared g))[k]!

def compareRules (g : Sym) : Nat → Option Var → List Compared → List Clause
  | _, _, [] => []
  | k, last, (x,y) :: tail =>
    let prefixLit : List Lit := last.toList.map fun v => (v,false)
    let test : Clause := [(.entry x,false),(.entry y,true)] ++ prefixLit
    if tail.isEmpty then [test] else
      test :: ([(.entry x,false),(.aux g k,true)] ++ prefixLit) ::
        ([(.entry y,true),(.aux g k,true)] ++ prefixLit) ::
        compareRules g (k+1) (some (.aux g k)) tail

def evalClause (a : Val) (c : Clause) := c.any fun l => a l.1 == l.2

def number : Var → Nat
  | .entry (r,c) => 111*r.val+c.val+1
  | .aux g k => if 0 < g.val ∧ k < 155 then 8835 + 155*(g.val-1) + k
    else 11160 + 16*k + g.val

def unnumber (n : Nat) : Var :=
  if n ≤ 8834 then .entry (Fin.ofNat 80 ((n-1)/111),Fin.ofNat 65 ((n-1)%111))
  else if n ≤ 11159 then .aux (Fin.ofNat 16 ((n-8835)/155+1)) ((n-8835)%155)
  else .aux (Fin.ofNat 16 ((n-11160)%16)) ((n-11160)/16)

end CaseFour.CNF
