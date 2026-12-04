import CaseFourLabeling

namespace CaseFour

def Labeling.bit {A} (G : Labeling A) (r : Row) (c : FullCol) := A (G.frame.row r) (G.col c)

/-- Unsimplified geometric clauses from the archived case-4 encoding. -/
theorem rectangles_frame {A : Matrix} (H : FrameGeometry A) (G : Labeling A)
    {r s : Row} (rs : r ≠ s) {i j : FullCol} (ij : i ≠ j)
    (ri : G.bit r i = true) (si : G.bit s i = true) (rj : G.bit r j = true) :
    G.bit s j = false := by
  apply Bool.eq_false_iff.mpr
  intro sj
  obtain ⟨p,_,uniq⟩ := H.meet G.frame _ _ rs
  exact ij (G.colInj ((uniq _ ⟨ri,si⟩).trans (uniq _ ⟨rj,sj⟩).symm))

theorem rectangles {A : Matrix} (H : Plane A) (G : Labeling A)
    {r s : Row} (rs : r ≠ s) {i j : FullCol} (ij : i ≠ j)
    (ri : G.bit r i = true) (si : G.bit s i = true) (rj : G.bit r j = true) :
    G.bit s j = false :=
  rectangles_frame H.frameGeometry G rs ij ri si rj

theorem point_join_frame {A : Matrix} (H : FrameGeometry A) (G : Labeling A)
    (a : Fin 16) (c : FullCol) (ne : old (small a) ≠ c) :
    ∃ r, known r (small a) = some true ∧ G.bit r c = true := by
  have distinct : G.frame.col (small a) ≠ G.col c := by
    rw [← G.inside]
    exact G.colInj.ne ne
  obtain ⟨l,as',cs⟩ := H.join G.frame a _ distinct
  obtain ⟨r,hr,ha⟩ := saturated_points_frame H G.frame _ _ as'
  exact ⟨r,ha,by simpa [Labeling.bit,hr] using cs⟩

theorem point_join {A : Matrix} (H : Plane A) (G : Labeling A)
    (a : Fin 16) (c : FullCol) (ne : old (small a) ≠ c) :
    ∃ r, known r (small a) = some true ∧ G.bit r c = true :=
  point_join_frame H.frameGeometry G a c ne

theorem line_meet_frame {A : Matrix} (H : FrameGeometry A) (G : Labeling A)
    (i : Fin 8) (r : Row) (ne : heavy i ≠ r) :
    ∃ c, known (heavy i) c = some true ∧ G.bit r (old c) = true := by
  obtain ⟨p, ⟨ip,rp⟩, _⟩ := H.meet G.frame _ _ ne
  obtain ⟨c,hc,hi⟩ := saturated_lines_frame H G.frame _ _ ip
  exact ⟨c,hi,by simpa [Labeling.bit,G.inside,hc] using rp⟩

theorem line_meet {A : Matrix} (H : Plane A) (G : Labeling A)
    (i : Fin 8) (r : Row) (ne : heavy i ≠ r) :
    ∃ c, known (heavy i) c = some true ∧ G.bit r (old c) = true :=
  line_meet_frame H.frameGeometry G i r ne

/-- Constants can be substituted into any clause. A true constant drops
the whole clause. A false constant drops the literal. -/
theorem simplify_clause {α} (truth : α → Bool) (fixed : α → Option Bool)
    (sound : ∀ x b, fixed x = some b → truth x = b) (xs : List α)
    (good : ∃ x ∈ xs, truth x = true) :
    (∃ x ∈ xs, fixed x = some true) ∨
       ∃ x ∈ xs.filter (fun z => (fixed z).isNone), truth x = true := by
  obtain ⟨x,hx,yes⟩ := good
  cases h : fixed x with
  | none => exact Or.inr ⟨x,List.mem_filter.mpr ⟨hx, by simp [h]⟩,yes⟩
  | some b =>
    have eq := sound x b h
    exact Or.inl ⟨x,hx,by rw [h,← eq,yes]⟩

end CaseFour
