import ScalesPencilCover
import Mathlib.Combinatorics.Colex

namespace ScalesSearch
open Finset CaseFour.Scales

theorem code_read (s : Finset Nat) (k : Nat) : (Exact.code s).testBit k = true ↔ k ∈ s := by
  rw [← Nat.mem_bitIndices,← List.mem_toFinset]
  simp [Exact.code]

theorem selected_read (G : ScalesRows) (p : P) (t : Sec) :
    (Exact.code (selected G p)).testBit t.val = true ↔ G.B (light t) p = true := by
  rw [code_read,mem_selected]
  exact ⟨fun ⟨u,e,h⟩ => Fin.ext e ▸ h, fun h => ⟨t,rfl,h⟩⟩

abbrev Kind := Fin 20
def doubleLabels : Array (Fin 8 × Fin 8) :=
  #[(0,1),(0,2),(0,3),(1,2),(1,7),(2,7),(3,5),(3,6),(4,5),(4,6),(4,7),(5,6)]

def exteriorPoint (k : Kind) (j : Fin 4) : P :=
  if h : k.val < 12 then
    .inl (.inl ⟨doubleLabels[k.val]!, (by decide : ∀ i : Fin 12,
      (doubleLabels[i.val]!).1 < (doubleLabels[i.val]!).2) ⟨k.val,h⟩⟩)
  else .inl (.inr (⟨k.val-12,by omega⟩,j))

def through (v : Fin 8) (k : Kind) := incidence v (exteriorPoint k 0)

theorem point_type (k : Kind) (j : Fin 4) : exteriorPoint k j ∉ fixedSupport ∧
    uncovered (exteriorPoint k j) = uncovered (exteriorPoint k 0) ∧
    ∀ v, incidence v (exteriorPoint k j) = through v k := by
  exact (by decide +kernel : ∀ (t : Kind) (s : Fin 4),
    exteriorPoint t s ∉ fixedSupport ∧ uncovered (exteriorPoint t s) = uncovered (exteriorPoint t 0) ∧
    ∀ v, incidence v (exteriorPoint t s) = through v t) k j

structure Pencil where
  kind : Kind
  mask : Nat
  deriving Inhabited, DecidableEq, BEq, Repr

def pencilTable : List Pencil := (List.finRange 20).flatMap fun k =>
  (matchings (uncovered (exteriorPoint k 0))).map (fun m => ⟨k,m⟩)

def ScalesRows.pencil (G : ScalesRows) (k : Kind) (j : Fin 4) : Pencil :=
  ⟨k,Exact.code (selected G (exteriorPoint k j))⟩

theorem ScalesRows.mem_pencilTable (G : ScalesRows) (k : Kind) (j : Fin 4) :
    G.pencil k j ∈ pencilTable := by
  obtain ⟨hp,eq,_⟩ := point_type k j
  have h := G.pencil_enumerated _ hp
  rw [eq] at h
  exact List.mem_flatMap.mpr ⟨k,List.mem_finRange k,List.mem_map.mpr ⟨_,h,rfl⟩⟩

/-- The double slot is an extra bit above the seventy-two secant bits. This
ensures the three double points on a line are each represented exactly once. -/
def marked (p : Pencil) := p.mask ||| (if p.kind.val < 12 then 2^(72+p.kind.val) else 0)

def lineTarget (v : Fin 8) : Nat :=
  encodeBits 84 fun k => if k<72 then
    let ab := endpoints[k]!
    !(incidence v (supportPoint ab.1) || incidence v (supportPoint ab.2))
  else if k<84 then through v (Fin.ofNat 20 (k-72)) else false

def lineEntries (v : Fin 8) : List (Nat × Nat) :=
  pencilTable.zipIdx.filterMap (fun (p,i) => if through v p.kind then some (i,marked p) else none)

def lineTable (v : Fin 8) (k : Nat) : List (Nat × Nat) :=
  (lineEntries v).filter (fun e => e.2.testBit k)

def lineOptions (v : Fin 8) := Exact.enumerate (lineTable v) 84 (lineTarget v)

#print axioms ScalesRows.mem_pencilTable
end ScalesSearch
