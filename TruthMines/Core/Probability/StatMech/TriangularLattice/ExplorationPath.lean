module

public import TruthMines.Core.Probability.StatMech.RandomCurves.Polygon
public import TruthMines.Core.Probability.StatMech.TriangularLattice.Observable

/-!
# The exploration path of critical percolation

Consider site percolation in the triangle with the boundary colour `1` on the arc `i` and the colour
`0` on the two other arcs. The exploration path is the path of faces along the interface between the
two colours which joins the ends of the arc `i`.

* `existsUnique_explorationPath`: there is exactly one path with these ends in the interface;
* `explorationCurve`: the polygonal curve through the centres of its faces, in the triangle rescaled
  by `1 / N`;
* `exists_sites_along`: along each segment of the exploration path there is a connected set of sites
  of each colour, and disjoint segments use each site at most `6` times.

Reference: F. Camia, C. M. Newman, *Critical percolation exploration path and SLE₆: a proof of
convergence*, Probab. Theory Related Fields 139 (2007) 473–519.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Face

/-! ## Paths in graphs without branch points -/

private theorem path_unique_aux {W : Type*} {H : SimpleGraph W}
    (h2 : ∀ w a b c, H.Adj w a → H.Adj w b → H.Adj w c → a = b ∨ b = c ∨ a = c) {v : W}
    (hv : ∀ a b, H.Adj v a → H.Adj v b → a = b) {w : W} (p : H.Walk w v) :
    ∀ (q : H.Walk w v) (w' : W), p.IsPath → q.IsPath → H.Adj w w' → w' ∉ p.support →
      w' ∉ q.support → p = q := by
  induction p with
  | nil =>
    intro q w' _ _ hw _ hq'
    cases q with
    | nil => rfl
    | cons h q => exact absurd (by simp [hv _ _ hw h]) hq'
  | @cons w w₁ v h p ih =>
    intro q w' hp hq hw hp' hq'
    cases q with
    | nil => exact absurd (by simp [hv _ _ hw h]) hp'
    | @cons _ w₂ _ h' q =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp hq
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp' hq'
      rcases h2 w w' w₁ w₂ hw h h' with rfl | rfl | rfl
      · exact absurd p.start_mem_support hp'.2
      · rw [ih hv q w hp.1 hq.1 h.symm hp.2 hq.2]
      · exact absurd q.start_mem_support hq'.2

/-- If every vertex of a graph has at most two neighbours, then there is at most one path between
two vertices with at most one neighbour. -/
theorem path_unique {W : Type*} {H : SimpleGraph W}
    (h2 : ∀ w a b c, H.Adj w a → H.Adj w b → H.Adj w c → a = b ∨ b = c ∨ a = c) {u v : W}
    (hu : ∀ a b, H.Adj u a → H.Adj u b → a = b) (hv : ∀ a b, H.Adj v a → H.Adj v b → a = b)
    (hne : u ≠ v) {p q : H.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h p =>
    cases q with
    | nil => exact absurd rfl hne
    | cons h' q =>
      obtain rfl := hu _ _ h h'
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp hq
      rw [path_unique_aux h2 hv p q u hp.1 hq.1 h.symm hp.2 hq.2]

/-! ## The exploration path -/

variable {N : ℤ} {i : ZMod 3} {ω : Set (ℤ × ℤ)} {f : Face} {x y : ℤ × ℤ}

/-- The interface contains exactly one path between the ends of the arc `i`. -/
theorem existsUnique_explorationPath (hN : 0 < N) (i : ZMod 3) (ω : Set (ℤ × ℤ)) :
    ∃! w : (strandGraph (arcInterface N i ω)).Walk (gate N (i + 1)) (gate N (i + 2)),
      w.IsPath := by
  have hD := isDisc_triangle N
  have hne : gate N (i + 1) ≠ gate N (i + 2) := fun h ↦ absurd (gate_injective N h)
    (by clear * -; revert i; decide)
  have hη := arcInterface_mem hN i ω
  -- The strand of one end contains the other end.
  have hreach : (strandGraph (arcInterface N i ω)).Reachable (gate N (i + 1)) (gate N (i + 2)) := by
    obtain ⟨y, hy, hyK, hys⟩ := exists_mem_strand_ne hη (x := gate N (i + 1)) (by
      rw [arcSource, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
      exact one_ne_zero)
    by_cases h : y = gate N (i + 2)
    · exact h ▸ hyK
    · exact absurd (by simp [arcSource, hy, h]) hys
  obtain ⟨w, hw⟩ := hreach.exists_isPath
  refine ⟨w, hw, fun w' hw' ↦ path_unique (fun v a b d ha hb hd ↦ ?_)
    (fun _ _ ↦ hD.leaf (gate_notMem N _)) (fun _ _ ↦ hD.leaf (gate_notMem N _)) hne hw' hw⟩
  by_cases hv : v ∈ triangleFaces N
  · obtain ⟨k, rfl, hk, -⟩ := ha
    obtain ⟨l, rfl, hl, -⟩ := hb
    obtain ⟨m, rfl, hm, -⟩ := hd
    exact (two_of_source_eq_zero (source_interface hv) hk hl hm).imp (congrArg _)
      (Or.imp (congrArg _) (congrArg _))
  · exact .inl (hD.leaf hv ha hb)

open Classical in
/-- The faces of the path between the ends of the arc `i` in a contour `η`, and its length. For
contours without such a path the value is arbitrary. -/
noncomputable def contourPath (N : ℤ) (i : ZMod 3) (η : ZMod 3 → Face → ZMod 2) : (ℕ → Face) × ℕ :=
  if h : ∃ w : (strandGraph η).Walk (gate N (i + 1)) (gate N (i + 2)), w.IsPath then
    (h.choose.getVert, h.choose.length) else (fun _ ↦ gate N (i + 1), 0)

theorem contourPath_arcInterface (hN : 0 < N) (i : ZMod 3) (ω : Set (ℤ × ℤ)) :
    ∃ w : (strandGraph (arcInterface N i ω)).Walk (gate N (i + 1)) (gate N (i + 2)), w.IsPath ∧
      contourPath N i (arcInterface N i ω) = (w.getVert, w.length) := by
  have h := (existsUnique_explorationPath hN i ω).exists
  exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩

/-- The centre of a site in the plane. -/
noncomputable def sitePoint (x : ℤ × ℤ) : ℂ := x.1 + x.2 * cubeRoot

/-- The centre of a face in the plane. -/
noncomputable def facePoint (f : Face) : ℂ := (∑ k, sitePoint (f.vert k)) / 3

/-- **The exploration path** in the triangle of size `N`, as a curve in the plane. It passes through
the centres of the faces along the interface which starts and ends at the ends of the arc `i`, and
it is rescaled by `1 / N`. The first and the last face lie outside the triangle, next to its
corners. -/
noncomputable def explorationCurve (N : ℤ) (i : ZMod 3) (ω : Set (ℤ × ℤ)) : C(I, ℂ) :=
  polygon (fun j ↦ facePoint ((contourPath N i (arcInterface N i ω)).1 j) / N)
    (contourPath N i (arcInterface N i ω)).2

/-- The class of the exploration path modulo reparametrization is a random variable. -/
theorem measurable_explorationCurve (N : ℤ) (i : ZMod 3) :
    Measurable fun ω ↦ CurveSpace.mk (explorationCurve N i ω) := fun s _ ↦
  measurableSet_arcInterface N i fun η ↦ CurveSpace.mk (polygon
    (fun j ↦ facePoint ((contourPath N i η).1 j) / N) (contourPath N i η).2) ∈ s

/-! ## The sites along the exploration path -/

/-- A site is a vertex of at most `6` faces. -/
theorem ncard_faces_le (x : ℤ × ℤ) :
    {f : Face | ∃ k, f.vert k = x}.Finite ∧ {f : Face | ∃ k, f.vert k = x}.ncard ≤ 6 := by
  obtain ⟨a, b⟩ := x
  let F : Finset Face := {⟨a, b, true⟩, ⟨a - 1, b, true⟩, ⟨a - 1, b - 1, true⟩,
    ⟨a - 1, b - 1, false⟩, ⟨a, b - 1, false⟩, ⟨a, b, false⟩}
  have hF : {f : Face | ∃ k, f.vert k = (a, b)} ⊆ F := by
    rintro ⟨a', b', _ | _⟩ ⟨k, hk⟩ <;> obtain rfl | rfl | rfl := zmod_three_eq k <;>
      simp [F] at hk ⊢ <;> omega
  refine ⟨F.finite_toSet.subset hF, (Set.ncard_le_ncard hF F.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact Finset.card_le_six

/-- The number of steps of the exploration path is positive. -/
theorem contourPath_length_pos (hN : 0 < N) (i : ZMod 3) (ω : Set (ℤ × ℤ)) :
    0 < (contourPath N i (arcInterface N i ω)).2 := by
  obtain ⟨w, -, h⟩ := contourPath_arcInterface hN i ω
  rw [h]
  refine Nat.pos_of_ne_zero fun h₀ ↦ ?_
  exact absurd (gate_injective N (SimpleGraph.Walk.eq_of_length_eq_zero h₀))
    (by clear * -; revert i; decide)

/-- For each colour `ε` there are sites `x 0, x 1, …` of this colour such that `x j` is an endpoint
of the edge which the exploration path crosses in its step `j`. -/
theorem exists_sites_along (hN : 0 < N) (i : ZMod 3) (ω : Set (ℤ × ℤ)) (ε : ZMod 2) :
    ∃ x : ℕ → ℤ × ℤ, ∀ j < (contourPath N i (arcInterface N i ω)).2,
      x j ∈ triangleSites N ∧ colouring N (arcColour N i) ω (x j) = ε ∧
        (∃ k, ((contourPath N i (arcInterface N i ω)).1 j).vert k = x j) ∧
        ∃ k, ((contourPath N i (arcInterface N i ω)).1 (j + 1)).vert k = x j := by
  obtain ⟨w, -, h⟩ := contourPath_arcInterface hN i ω
  rw [h]
  have key (j : ℕ) : ∃ x : ℤ × ℤ, j < w.length → x ∈ triangleSites N ∧
      colouring N (arcColour N i) ω x = ε ∧ (∃ k, (w.getVert j).vert k = x) ∧
        ∃ k, (w.getVert (j + 1)).vert k = x := by
    by_cases hj : j < w.length
    · obtain ⟨k, hk, h₁, h₂⟩ := w.adj_getVert_succ hj
      obtain ⟨hf, h₁⟩ := interface_eq_one h₁
      obtain ⟨x, hx, hxε⟩ := exists_isEnd h₁ ε
      refine ⟨x, fun _ ↦ ⟨(isDisc_triangle N).isEnd_mem hf hx, hxε, ?_, ?_⟩⟩
      · exact hx.elim (fun h ↦ ⟨_, h.symm⟩) fun h ↦ ⟨_, h.symm⟩
      · rw [← hk]
        exact (isEnd_nbr.2 hx).elim (fun h ↦ ⟨_, h.symm⟩) fun h ↦ ⟨_, h.symm⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose x hx using key
  exact ⟨x, hx⟩

section

variable {g : ℕ → Face} {n : ℕ} {u : ℕ → ℤ × ℤ}

/-- Sites on consecutive faces are joined. -/
theorem joined_sites (hu : ∀ j < n, (∃ k, (g j).vert k = u j) ∧ ∃ k, (g (j + 1)).vert k = u j)
    {a b : ℕ} (hab : a ≤ b) (hb : b < n) : Joined (u '' Set.Icc a b) (u a) (u b) := by
  induction b, hab using Nat.le_induction with
  | base => exact .refl ⟨a, ⟨le_rfl, le_rfl⟩, rfl⟩
  | succ b hab ih =>
    have hsub : u '' Set.Icc a b ⊆ u '' Set.Icc a (b + 1) :=
      Set.image_mono (Set.Icc_subset_Icc_right b.le_succ)
    have h₁ := (ih (b.lt_succ_self.trans hb)).mono subset_rfl hsub
    have h₂ : u (b + 1) ∈ u '' Set.Icc a (b + 1) := ⟨_, ⟨hab.trans b.le_succ, le_rfl⟩, rfl⟩
    obtain ⟨k, hk⟩ := (hu b (b.lt_succ_self.trans hb)).2
    obtain ⟨l, hl⟩ := (hu (b + 1) hb).1
    by_cases hkl : k = l
    · rw [← hl, ← hkl, hk]
      exact h₁
    · refine h₁.trans (Joined.of_adj ?_ h₁.right_mem h₂)
      rw [← hk, ← hl]
      exact adj_of_ne hkl

/-- Separate segments of a sequence of distinct faces use each site at most `6` times. -/
theorem ncard_segments_le (hg : Set.InjOn g (Set.Iio n))
    (hu : ∀ j < n, ∃ k, (g j).vert k = u j) {k : ℕ} {a b : Fin k → ℕ} (hb : ∀ i, b i ≤ n)
    (hab : ∀ i j, i < j → b i ≤ a j) (x : ℤ × ℤ) :
    {i | x ∈ u '' Set.Ico (a i) (b i)}.ncard ≤ 6 := by
  classical
  have key (i : Fin k) : ∃ j, x ∈ u '' Set.Ico (a i) (b i) → j ∈ Set.Ico (a i) (b i) ∧ u j = x := by
    by_cases h : x ∈ u '' Set.Ico (a i) (b i)
    · obtain ⟨j, hj, hjx⟩ := h
      exact ⟨j, fun _ ↦ ⟨hj, hjx⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose j hj using key
  refine (Set.ncard_le_ncard_of_injOn (fun i ↦ g (j i)) (fun i hi ↦ ?_) (fun i hi i' hi' h ↦ ?_)
    (ncard_faces_le x).1).trans (ncard_faces_le x).2
  · obtain ⟨h₁, h₂⟩ := hj i hi
    obtain ⟨l, hl⟩ := hu (j i) (h₁.2.trans_le (hb i))
    exact ⟨l, hl.trans h₂⟩
  · obtain ⟨h₁, -⟩ := hj i hi
    obtain ⟨h₂, -⟩ := hj i' hi'
    have h₃ : j i = j i' := hg (h₁.2.trans_le (hb i)) (h₂.2.trans_le (hb i')) h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hab i i' hlt
      have := h₁.2
      have := h₂.1
      omega
    · have := hab i' i hlt
      have := h₂.2
      have := h₁.1
      omega

end

end TruthMines.Core.Probability.StatMech.TriangularLattice
