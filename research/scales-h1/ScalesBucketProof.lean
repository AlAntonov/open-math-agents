import ScalesBucketData
import ScalesStoredPencils
import ScalesCliqueSearch
import ScalesPivotCover

/-! Coverage of the small bit tables used in the heavy-line factorization. -/

namespace ScalesSearch

theorem Exact.enumerate_mono (a b : Exact.Table) (n left : Nat)
    (sub : ∀ k x, x ∈ a k → x ∈ b k) :
    Exact.enumerate a n left ⊆ Exact.enumerate b n left := by
  induction n generalizing left with
  | zero => simp [Exact.enumerate]
  | succ n ih =>
    simp only [Exact.enumerate]
    split
    · exact fun _ h => h
    split
    · intro x hx
      obtain ⟨⟨j,m⟩,mem,h⟩ := List.mem_flatMap.mp hx
      refine List.mem_flatMap.mpr ⟨(j,m),sub _ _ mem,?_⟩
      dsimp only at h ⊢
      split at h
      next test =>
        rw [if_pos test]
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
        exact List.mem_map.mpr ⟨r,ih _ hr,rfl⟩
      next => simp at h
    · exact ih _

namespace Fast
def heavies := #[3,5,9,6,130,132,40,72,48,80,144,96,1,2,4,8,16,32,64,128]
def present (v i : Nat) := (heavies[kindAt i]!).testBit v
def localId (v i : Nat) := bif Nat.blt i 70 then i else Nat.add 70 (Nat.sub i (starts[12+v]!))

def bucketCheck (v i : Nat) : Bool := !present v i ||
  (Nat.beq (expandId v (localId v i)) i &&
   Domains.allBits (fun k => (rawBucket v k).testBit (localId v i)) 8 (shapeAt i))

set_option maxRecDepth 100000 in
theorem tag_bounds : ∀ i : Fin 2806, kindAt i.val < 20 ∧
    (i.val < 70 ↔ kindAt i.val < 12) := by decide +kernel

theorem shape_spec {i : Nat} (bound : i < 2806) : shapeAt i = marked (atIndex i) := by
  have h := tag_bounds ⟨i,bound⟩
  change kindAt i < 20 ∧ (i < 70 ↔ kindAt i < 12) at h
  simp only [atIndex,marked,Fin.val_ofNat,Nat.mod_eq_of_lt h.1]
  by_cases s : i < 70
  · have cmp : Nat.blt i 70 = true := Nat.blt_eq.mpr s
    simp [shapeAt,cmp,h.2.mp s,Nat.shiftLeft_eq]
  · have cmp : Nat.blt i 70 = false := Bool.eq_false_iff.mpr (fun h => s (Nat.blt_eq.mp h))
    simp [shapeAt,cmp,mt h.2.mpr s]

theorem present_spec (v : Fin 8) {i : Nat} (bound : i < 2806) :
    present v.val i = through v (atIndex i).kind := by
  have tags : ∀ (q : Kind) (u : Fin 8), (heavies[q.val]!).testBit u.val = through u q := by
    decide +kernel
  simpa [present,atIndex,Nat.mod_eq_of_lt (tag_bounds ⟨i,bound⟩).1] using tags (atIndex i).kind v

theorem bucket_superset (ok : ∀ (v : Fin 8) (i : Fin 2806), bucketCheck v.val i.val = true)
    (v : Fin 8) (k : Nat) (x : Nat × Nat) (inRow : x ∈ lineTable v k) :
    x ∈ numericBucket v.val k := by
  obtain ⟨inList,bit⟩ := List.mem_filter.mp inRow
  obtain ⟨⟨p,i⟩,get,eq⟩ := List.mem_filterMap.mp inList
  have lookup := List.mk_mem_zipIdx_iff_getElem?.mp get
  have bound : i < 2806 := by
    simpa [stored_table] using (List.getElem?_eq_some_iff.mp lookup).choose
  have pi := Option.some.inj ((table_lookup bound).symm.trans lookup)
  subst p
  by_cases on : through v (atIndex i).kind = true
  · have same : (i,marked (atIndex i)) = x := by simpa [on] using eq
    subst x
    have visit := ok v ⟨i,bound⟩
    have presentNow := (present_spec v bound).trans on
    simp only [bucketCheck,presentNow,Bool.not_true,Bool.false_or,Bool.and_eq_true] at visit
    have mem := Domains.allBits_sound visit.2 (by simpa [shape_spec bound] using bit)
    apply List.mem_map.mpr
    refine ⟨i,List.mem_map.mpr ⟨localId v.val i,mem_setBits mem,
      Nat.eq_of_beq_eq_true visit.1⟩,?_⟩
    simp [shape_spec bound]
  · simp [on] at eq

theorem numeric_options (ok : ∀ (v : Fin 8) (i : Fin 2806), bucketCheck v.val i.val = true)
    (v : Fin 8) : lineOptions v ⊆ Exact.enumerate (numericBucket v.val) 84 (rootMask v.val) := by
  have root : ∀ u : Fin 8, rootMask u.val = lineTarget u := by decide +kernel
  rw [root]
  exact Exact.enumerate_mono _ _ _ _ (bucket_superset ok v)

#print axioms numeric_options

theorem pivot_options (ok : ∀ (v : Fin 8) (i : Fin 2806), bucketCheck v.val i.val = true)
    (v : Fin 8) : lineOptions v ⊆ Exact.pivotSearch (numericBucket v.val) 84 (rootMask v.val) := by
  have root : ∀ u : Fin 8, rootMask u.val = lineTarget u := by decide +kernel
  rw [root]
  have cover : ∀ k (x : Nat × Nat), x ∈ lineTable v k → x.2.testBit k = true :=
    fun _ _ h => (List.mem_filter.mp h).2
  exact Exact.enumerate_to_pivot _ _ cover (bucket_superset ok v) 84 84 _ (by decide)
    (fun k hk => by simp [lineTarget,encodeBits_read,Nat.not_lt.mpr hk])

#print axioms pivot_options
end Fast
end ScalesSearch
