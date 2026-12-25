module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.Triangle

/-!
# The cyclic order of three arms

The boundary of the triangle `0 ≤ b ≤ a ≤ N` consists of three arcs, separated by three boundary
edges at the corners. The faces outside the triangle at these edges are the gates. Consider a
contour in the triangle which joins the three neighbours of a face `v` to the three gates by
disjoint paths which avoid `v`. Then the cyclic order of the neighbours around `v` agrees with the
cyclic order of the gates (`exists_eq_add_of_mem_strand`).

The proof is an oriented Sperner count. The paths give three colourings of the triangle. One counts
the oriented edges at which their values change in a certain way. In the sum over all faces the
interior edges cancel, one boundary edge remains, and every face except `v` contributes `0`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open Face

variable {N : ℤ} {f v : Face} {i j k m : ZMod 3} {x y : ℤ × ℤ}
  {η : ZMod 3 → Face → ZMod 2}

/-! ## Gates and arcs -/

/-- The faces outside the triangle at the first edges of the three sides. -/
def gate (N : ℤ) : ZMod 3 → Face := ![⟨0, -1, false⟩, ⟨N, 0, false⟩, ⟨N - 1, N - 1, false⟩]

/-- The arcs of the boundary of the triangle between the gates. The arc `i` lies opposite to the
gate `i`. -/
def arc (N : ℤ) : ZMod 3 → Set (ℤ × ℤ) :=
  ![{x | x.1 = N ∧ 1 ≤ x.2}, {x | x.1 = x.2 ∧ x.1 < N}, {x | x.2 = 0 ∧ 1 ≤ x.1}]

@[simp] theorem gate_zero : gate N 0 = ⟨0, -1, false⟩ := rfl
@[simp] theorem gate_one : gate N 1 = ⟨N, 0, false⟩ := rfl
@[simp] theorem gate_two : gate N 2 = ⟨N - 1, N - 1, false⟩ := rfl

theorem mem_arc_zero : x ∈ arc N 0 ↔ x.1 = N ∧ 1 ≤ x.2 := .rfl
theorem mem_arc_one : x ∈ arc N 1 ↔ x.1 = x.2 ∧ x.1 < N := .rfl
theorem mem_arc_two : x ∈ arc N 2 ↔ x.2 = 0 ∧ 1 ≤ x.1 := .rfl

theorem gate_notMem (N : ℤ) (i : ZMod 3) : gate N i ∉ triangleFaces N := by
  obtain rfl | rfl | rfl := zmod_three_eq i <;> simp [mem_down]

theorem nbr_gate_mem (hN : 0 < N) (i : ZMod 3) : (gate N i).nbr i ∈ triangleFaces N := by
  obtain rfl | rfl | rfl := zmod_three_eq i <;> simp [mem_up] <;> omega

theorem gate_injective (N : ℤ) : Function.Injective (gate N) := by
  intro i j h
  obtain rfl | rfl | rfl := zmod_three_eq i <;> obtain rfl | rfl | rfl := zmod_three_eq j <;>
    simp at h ⊢ <;> omega

theorem eq_of_mem_arc (h : x ∈ arc N i) (h' : x ∈ arc N j) : i = j := by
  obtain rfl | rfl | rfl := zmod_three_eq i <;> obtain rfl | rfl | rfl := zmod_three_eq j <;>
    simp only [mem_arc_zero, mem_arc_one, mem_arc_two] at h h' <;> first | rfl | (exfalso; omega)

/-- A boundary edge lies in an arc, or it is the edge at a gate, and then it leads from one arc to
the next one. -/
theorem boundary_cases (hf : f ∈ triangleFaces N) (hk : f.nbr k ∉ triangleFaces N) :
    f.nbr k = gate N k ∧ f.vert k ∈ arc N (k + 1) ∧ f.vert (k + 1) ∈ arc N (k + 2) ∨
      (∀ j, f.nbr k ≠ gate N j) ∧ ∃ j, f.vert k ∈ arc N j ∧ f.vert (k + 1) ∈ arc N j := by
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  have h₃ : (1 + 2 : ZMod 3) = 0 := rfl
  have h₄ : (2 + 2 : ZMod 3) = 1 := rfl
  obtain ⟨a, b, _ | _⟩ := f
  · exact absurd (nbr_mem_of_down hf k) hk
  · rw [mem_up] at hf
    obtain rfl | rfl | rfl := zmod_three_eq k <;> simp only [nbr_up_zero, nbr_up_one, nbr_up_two,
      mem_down] at hk <;> simp only [nbr_up_zero, nbr_up_one, nbr_up_two, zero_add, h₁, h₂, h₃, h₄,
      vert_up_zero, vert_up_one, vert_up_two, gate_zero, gate_one, gate_two, mem_arc_zero,
      mem_arc_one, mem_arc_two, Face.mk.injEq, and_true]
    · by_cases ha : a = 0
      · left; omega
      · refine .inr ⟨fun j ↦ ?_, 2, by rw [mem_arc_two, mem_arc_two]; simp only; omega⟩
        obtain rfl | rfl | rfl := zmod_three_eq j <;> simp <;> omega
    · by_cases hb : b = 0
      · left; omega
      · refine .inr ⟨fun j ↦ ?_, 0, by rw [mem_arc_zero, mem_arc_zero]; simp only; omega⟩
        obtain rfl | rfl | rfl := zmod_three_eq j <;> simp <;> omega
    · by_cases ha : a = N - 1
      · left; omega
      · refine .inr ⟨fun j ↦ ?_, 1, by rw [mem_arc_one, mem_arc_one]; simp only; omega⟩
        obtain rfl | rfl | rfl := zmod_three_eq j <;> simp <;> omega

open Classical in
/-- The boundary colours which are `1` on one arc and `0` on the other two arcs. -/
noncomputable def arcColour (N : ℤ) (i : ZMod 3) (x : ℤ × ℤ) : ZMod 2 :=
  if x ∈ arc N i then 1 else 0

theorem arcColour_of_mem (h : x ∈ arc N j) : arcColour N i x = if j = i then 1 else 0 := by
  by_cases hij : j = i
  · subst hij
    simp [arcColour, h]
  · have h' : x ∉ arc N i := fun h' ↦ hij (eq_of_mem_arc h h')
    simp [arcColour, hij, h']

/-- The interfaces with these boundary colours have two sources, at the ends of the arc. -/
theorem source_interface_arcColour (hN : 0 < N) (i : ZMod 3) :
    source (interface (triangleFaces N) (arcColour N i)) =
      Pi.single (gate N (i + 1)) 1 + Pi.single (gate N (i + 2)) 1 := by
  funext f
  by_cases hf : f ∈ triangleFaces N
  · have h (j : ZMod 3) : f ≠ gate N j := fun h ↦ gate_notMem N j (h ▸ hf)
    simp [source_interface hf, h]
  · by_cases hk : ∃ k, f.nbr k ∈ triangleFaces N
    · obtain ⟨k, hk⟩ := hk
      rw [(isDisc_triangle N).source_outer hf hk, ← disagree_nbr, disagree]
      rcases boundary_cases hk (by rwa [nbr_nbr]) with ⟨h, h₁, h₂⟩ | ⟨h, j, h₁, h₂⟩
      · rw [nbr_nbr] at h
        rw [arcColour_of_mem h₁, arcColour_of_mem h₂, h, Pi.add_apply, Pi.single_apply,
          Pi.single_apply]
        simp only [(gate_injective N).eq_iff]
        clear * -
        revert i k; decide
      · rw [arcColour_of_mem h₁, arcColour_of_mem h₂, CharTwo.add_self_eq_zero]
        simp only [nbr_nbr] at h
        simp [h]
    · push Not at hk
      have h (j : ZMod 3) : f ≠ gate N j := fun h ↦ hk j (h ▸ nbr_gate_mem hN j)
      simp only [Pi.add_apply, Pi.single_apply, h, ite_false, add_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [interface, hf, hk k]

/-! ## The oriented count -/

/-- The discrete form of Stokes' theorem: in the sum of an antisymmetric function over the oriented
sides of the faces of `D` the interior edges cancel. -/
theorem sum_eq_sum_boundary (D : Finset Face) {θ : ℤ × ℤ → ℤ × ℤ → ℤ}
    (hθ : ∀ x y, θ y x = -θ x y) : ∑ f ∈ D, ∑ k, θ (f.vert k) (f.vert (k + 1)) =
      ∑ q ∈ (D ×ˢ Finset.univ).filter (fun q : Face × ZMod 3 ↦ q.1.nbr q.2 ∉ D),
        θ (q.1.vert q.2) (q.1.vert (q.2 + 1)) := by
  rw [← Finset.sum_product', ← Finset.sum_filter_not_add_sum_filter _
    (fun q : Face × ZMod 3 ↦ q.1.nbr q.2 ∉ D), add_eq_right]
  refine Finset.sum_involution (fun q _ ↦ (q.1.nbr q.2, q.2)) (fun q _ ↦ ?_) (fun q _ _ h ↦ ?_)
    (fun q hq ↦ ?_) fun q _ ↦ ?_
  · simp only [vert_nbr, vert_nbr_add_one]
    rw [hθ, neg_add_cancel]
  · exact nbr_ne _ _ (congrArg Prod.fst h)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, not_not] at hq ⊢
    exact ⟨hq.2, by rw [nbr_nbr]; exact hq.1⟩
  · simp

/-- The oriented count of the changes from `(0, 1)` to `(0, 0)`. -/
private def change (p q : ZMod 2 × ZMod 2) : ℤ :=
  if p = (0, 1) ∧ q = (0, 0) then 1 else if p = (0, 0) ∧ q = (0, 1) then -1 else 0

private theorem change_swap (p q : ZMod 2 × ZMod 2) : change q p = -change p q := by
  revert p q; decide

private theorem change_self (p : ZMod 2 × ZMod 2) : change p p = 0 := by revert p; decide

private theorem change_eq_zero {p q : ZMod 2 × ZMod 2} (h : p.1 + q.1 ≠ 0) : change p q = 0 := by
  revert p q; decide

private theorem change_eq_one {p q : ZMod 2 × ZMod 2} (h : change p q = 1) :
    p = (0, 1) ∧ q = (0, 0) := by
  revert p q; decide

/-- The sources of three arms: the gates and the neighbours of the face `v`. -/
def armSource (N : ℤ) (v : Face) : Face → ZMod 2 :=
  ∑ j, Pi.single (gate N j) 1 + ∑ j, Pi.single (v.nbr j) 1

theorem armSource_apply (N : ℤ) (v f : Face) : armSource N v f =
    ∑ j, (if f = gate N j then 1 else 0) + ∑ j, if f = v.nbr j then 1 else 0 := by
  simp [armSource, Pi.single_apply]

section Arms

variable (hv : ∀ j, v.nbr j ∈ triangleFaces N)

include hv

theorem armSource_gate (i : ZMod 3) : armSource N v (gate N i) = 1 := by
  have h (j : ZMod 3) : gate N i ≠ v.nbr j := fun h ↦ gate_notMem N i (h ▸ hv j)
  simp [armSource_apply, (gate_injective N).eq_iff, h]

theorem armSource_nbr (i : ZMod 3) : armSource N v (v.nbr i) = 1 := by
  have h (j : ZMod 3) : v.nbr i ≠ gate N j := fun h ↦ gate_notMem N j (h ▸ hv i)
  simp [armSource_apply, (nbr_injective v).eq_iff, h]

omit hv in
theorem armSource_ne_zero (h : armSource N v f ≠ 0) :
    (∃ j, f = gate N j) ∨ ∃ j, f = v.nbr j := by
  by_contra! h'
  exact h (by simp [armSource_apply, h'.1, h'.2])

variable (hη : η ∈ contours (triangleFaces N) (armSource N v)) (hηv : ∀ k, η k v = 0)

include hη hηv

omit hv in
/-- A neighbour of `v` has at most one edge. -/
theorem nbr_leaf (hv : ∀ j, v.nbr j ∈ triangleFaces N) (m : ZMod 3) {a b : Face}
    (ha : (strandGraph η).Adj (v.nbr m) a) (hb : (strandGraph η).Adj (v.nbr m) b) : a = b := by
  obtain ⟨k, rfl, hk, -⟩ := ha
  obtain ⟨l, rfl, hl, -⟩ := hb
  have h₀ : η m (v.nbr m) = 0 := by rw [hη.1, hηv]
  have h₁ : source η (v.nbr m) = 1 := by rw [hη.2.2, armSource_nbr hv]
  rw [source, sum_zmod_three _ m, h₀, zero_add] at h₁
  have hkm : k ≠ m := by rintro rfl; rw [h₀] at hk; exact absurd hk (by decide)
  have hlm : l ≠ m := by rintro rfl; rw [h₀] at hl; exact absurd hl (by decide)
  rcases zmod_three_cases k m with h | rfl | rfl <;>
    rcases zmod_three_cases l m with h' | rfl | rfl <;>
    first
      | exact absurd h hkm
      | exact absurd h' hlm
      | rfl
      | (rw [hk, hl] at h₁; exact absurd h₁ (by decide))

omit hη hηv in
/-- The gates and the neighbours of `v` are the only ends of the strands. -/
theorem eq_of_mem_strand_gate (hη : η ∈ contours (triangleFaces N) (armSource N v))
    (hηv : ∀ k, η k v = 0) {a b : Face} (ha : a ∈ strand η (gate N i))
    (hb : b ∈ strand η (gate N i)) (ha' : armSource N v a ≠ 0) (hb' : armSource N v b ≠ 0)
    (ha₀ : a ≠ gate N i) (hb₀ : b ≠ gate N i) : a = b := by
  have hleaf {w : Face} (hw : armSource N v w ≠ 0) : ∀ a b, (strandGraph η).Adj w a →
      (strandGraph η).Adj w b → a = b := by
    rcases armSource_ne_zero hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rintro _ _ ⟨k, rfl, hk, -⟩ ⟨l, rfl, hl, -⟩
      have h := gate_notMem N j
      rw [(isDisc_triangle N).outer _ h k l
        ((hη.2.1 k _ (zmod_two_ne_zero.2 hk)).resolve_left h)
        ((hη.2.1 l _ (zmod_two_ne_zero.2 hl)).resolve_left h)]
    · exact fun _ _ ↦ nbr_leaf hη hηv hv j
  refine eq_of_leaves (fun w a b c hwa hwb hwc ↦ ?_) (hleaf (by rw [armSource_gate hv]; decide))
    (hleaf ha') (hleaf hb') ha hb ha₀.symm hb₀.symm
  by_cases hw : armSource N v w = 0
  · obtain ⟨k, rfl, hk, -⟩ := hwa
    obtain ⟨l, rfl, hl, -⟩ := hwb
    obtain ⟨m, rfl, hm, -⟩ := hwc
    exact (two_of_source_eq_zero (by rw [hη.2.2, hw]) hk hl hm).imp (congrArg _)
      (Or.imp (congrArg _) (congrArg _))
  · exact .inl (hleaf hw _ _ hwa hwb)

/-- **The cyclic order of three arms.** Suppose that the strands of a contour join the gates to the
neighbours of the face `v`, where the contour has no edge at `v`. Then the cyclic orders agree. -/
theorem exists_eq_add_of_mem_strand (hN : 0 < N) (hvN : v ∈ triangleFaces N) {κ : ZMod 3 → ZMod 3}
    (hκ : ∀ j, v.nbr (κ j) ∈ strand η (gate N j)) : ∃ c, ∀ j, κ j = j + c := by
  classical
  set D := triangleFaces N with hDdef
  have hne (i j : ZMod 3) : v.nbr i ≠ gate N j := fun h ↦ gate_notMem N j (h ▸ hv i)
  have hs₁ (i : ZMod 3) : armSource N v (gate N i) ≠ 0 := by rw [armSource_gate hv]; decide
  have hs₂ (i : ZMod 3) : armSource N v (v.nbr i) ≠ 0 := by rw [armSource_nbr hv]; decide
  have hinj : Function.Injective κ := by
    intro i j hij
    by_contra h
    have h₁ : gate N j ∈ strand η (gate N i) :=
      mem_strand_trans (hκ i) (mem_strand_comm.1 (hij ▸ hκ j))
    exact hne _ _ (eq_of_mem_strand_gate hv hη hηv (hκ i) h₁ (hs₂ _) (hs₁ _) (hne _ _)
      fun h' ↦ h (gate_injective N h').symm)
  -- The three arms, continued to `v`.
  let S (j : ZMod 3) : ZMod 3 → Face → ZMod 2 :=
    strandContour η (gate N j) + edgeContour (κ j) v
  have hS (j : ZMod 3) : S j ∈ contours D (Pi.single (gate N j) 1 + Pi.single v 1) := by
    refine ⟨(hη.1.strandContour _).add (isContour_edgeContour _ _),
      Touches.add (fun k f h ↦ hη.2.1 k f fun h' ↦ h (by simp [strandContour, h']))
        (touches_edgeContour (.inl hvN)), ?_⟩
    have h₁ : source (strandContour η (gate N j)) =
        Pi.single (gate N j) 1 + Pi.single (v.nbr (κ j)) 1 := by
      funext f
      rw [source_strandContour, hη.2.2]
      by_cases hf₁ : f = gate N j
      · subst hf₁
        rw [ite_eq_left (.refl _), armSource_gate hv]
        simp [(hne (κ j) j).symm]
      · by_cases hf₂ : f = v.nbr (κ j)
        · subst hf₂
          rw [ite_eq_left (show (strandGraph η).Reachable _ _ from hκ j), armSource_nbr hv]
          simp [hne (κ j) j]
        · simp only [Pi.add_apply, Pi.single_apply, hf₁, hf₂, ite_false, add_zero, ite_eq_right_iff]
          intro h
          by_contra h'
          exact hf₂ (eq_of_mem_strand_gate hv hη hηv h (hκ j) h' (hs₂ _) hf₁ (hne _ _))
    rw [source_add', h₁, source_edgeContour]
    rw [add_assoc, add_comm (Pi.single v 1), ← add_assoc (Pi.single (v.nbr (κ j)) 1),
      add_self_source, zero_add]
  have hSv (j m : ZMod 3) : S j m v = if m = κ j then 1 else 0 := by
    simp [S, strandContour, hηv, edgeContour]
  -- A face other than `v` has a side which is not crossed by an arm.
  have hSf {f : Face} (hf : f ∈ D) (hfv : f ≠ v) : ∃ k, ∀ j, S j k f = 0 := by
    have h₁ (k j : ZMod 3) (h : η k f = 0) (h' : f = v.nbr (κ j) → k ≠ κ j) : S j k f = 0 := by
      have : ¬ (k = κ j ∧ f = v.nbr (κ j)) := fun h ↦ h' h.2 h.1
      simp [S, strandContour, h, edgeContour, hfv, this]
    by_cases hfn : ∃ m, f = v.nbr m
    · obtain ⟨m, rfl⟩ := hfn
      have h₂ : η m (v.nbr m) = 0 := by rw [hη.1, hηv]
      have h₃ : source η (v.nbr m) = 1 := by rw [hη.2.2, armSource_nbr hv]
      rw [source, sum_zmod_three _ m, h₂, zero_add] at h₃
      have h₄ (j : ZMod 3) (h : v.nbr m = v.nbr (κ j)) : m = κ j := nbr_injective v h
      by_cases h₅ : η (m + 1) (v.nbr m) = 0
      · exact ⟨m + 1, fun j ↦ h₁ _ j h₅ fun h ↦ by rw [← h₄ j h]; clear * -; revert m; decide⟩
      · rw [zmod_two_ne_zero.1 h₅, add_eq_left] at h₃
        exact ⟨m + 2, fun j ↦ h₁ _ j h₃ fun h ↦ by rw [← h₄ j h]; clear * -; revert m; decide⟩
    · have h₂ : source η f = 0 := by
        rw [hη.2.2]
        by_contra h
        exact (armSource_ne_zero h).elim (fun ⟨j, hj⟩ ↦ gate_notMem N j (hj ▸ hf)) hfn
      obtain ⟨k, hk⟩ : ∃ k, η k f = 0 := by
        by_contra! h
        rw [source, sum_zmod_three _ 0, zmod_two_ne_zero.1 (h _), zmod_two_ne_zero.1 (h _),
          zmod_two_ne_zero.1 (h _)] at h₂
        exact absurd h₂ (by decide)
      exact ⟨k, fun j ↦ h₁ k j hk fun h ↦ absurd ⟨_, h⟩ hfn⟩
  -- The colourings which change along two arms.
  have hc (j : ZMod 3) : ∃ c : ℤ × ℤ → ZMod 2,
      (∀ f ∈ D, ∀ k, S (j + 1) k f + S (j + 2) k f = disagree c k f) ∧
        ∀ x ∈ triangleSites N, x ∉ innerSites N → c x = arcColour N j x := by
    refine exists_colouring_of_contour (η := S (j + 1) + S (j + 2)) ?_
    have := add_mem_contours (hS (j + 1)) (hS (j + 2))
    rwa [source_interface_arcColour hN, ← add_zero (Pi.single (gate N (j + 1)) 1 + _),
      ← add_self_source (Pi.single v 1), add_add_add_comm]
  choose c hc hb using hc
  have key (j : ZMod 3) : c (j + 1) (v.vert (κ j)) = 1 ∧ c (j + 1) (v.vert (κ j + 1)) = 0 ∧
      c j (v.vert (κ j + 1)) = 0 := by
    let r (x : ℤ × ℤ) : ZMod 2 × ZMod 2 := (c j x, c (j + 1) x)
    have hsum := sum_eq_sum_boundary D (θ := fun x y ↦ change (r x) (r y))
      fun x y ↦ change_swap _ _
    -- The boundary contributes `1`.
    rw [Finset.sum_eq_single ((gate N j).nbr j, j), Finset.sum_eq_single v] at hsum
    rotate_left
    · -- The faces other than `v` contribute `0`.
      intro f hf hfv
      obtain ⟨k, hk⟩ := hSf hf hfv
      have h₁ (i : ZMod 3) : c i (f.vert k) = c i (f.vert (k + 1)) := by
        have := hc i f hf k
        rw [hk, hk, add_zero, disagree] at this
        exact (CharTwo.add_eq_zero.1 this.symm)
      have h₂ : r (f.vert k) = r (f.vert (k + 1)) := Prod.ext (h₁ j) (h₁ (j + 1))
      rw [sum_zmod_three _ k, h₂, show k + 1 + 1 = k + 2 by ring, show k + 2 + 1 = k by
        clear * -; revert k; decide, h₂, change_self, zero_add, change_swap, neg_add_cancel]
    · exact fun h ↦ absurd hvN h
    · rintro ⟨f, k⟩ hq hne'
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq
      have h₁ (i : ZMod 3) {x : ℤ × ℤ} (hx : IsEnd f k x) : c i x = arcColour N i x :=
        hb i x ((isDisc_triangle N).isEnd_mem (.inl hq.1) hx) (vert_notMem_innerSites hq.1 hq.2 hx)
      simp only [r, h₁ _ (.inl rfl), h₁ _ (.inr rfl)]
      rcases boundary_cases hq.1 hq.2 with ⟨h, h₂, h₃⟩ | ⟨h, m, h₂, h₃⟩
      · have hjk : j ≠ k := by
          rintro rfl
          exact hne' (by rw [← h, nbr_nbr])
        simp only [arcColour_of_mem h₂, arcColour_of_mem h₃]
        clear * - hjk
        revert j k; decide
      · simp only [arcColour_of_mem h₂, arcColour_of_mem h₃, change_self]
    · intro h
      refine absurd ?_ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, nbr_nbr]
      exact ⟨nbr_gate_mem hN j, gate_notMem N j⟩
    have hbd : change (r (((gate N j).nbr j).vert j))
        (r (((gate N j).nbr j).vert (j + 1))) = 1 := by
      have h₀ := nbr_gate_mem hN j
      have h₀' : ((gate N j).nbr j).nbr j ∉ D := by rw [nbr_nbr]; exact gate_notMem N j
      have h₁ (i : ZMod 3) {x : ℤ × ℤ} (hx : IsEnd ((gate N j).nbr j) j x) :
          c i x = arcColour N i x := hb i x ((isDisc_triangle N).isEnd_mem (.inl h₀) hx)
            (vert_notMem_innerSites h₀ h₀' hx)
      simp only [r, h₁ _ (.inl rfl), h₁ _ (.inr rfl)]
      rcases boundary_cases h₀ h₀' with ⟨h, h₂, h₃⟩ | ⟨h, -⟩
      · simp only [arcColour_of_mem h₂, arcColour_of_mem h₃]
        clear * -
        revert j; decide
      · exact absurd (nbr_nbr _ _) (h j)
    rw [hbd, Finset.sum_eq_single (κ j)] at hsum
    · obtain ⟨h₁, h₂⟩ := change_eq_one hsum
      exact ⟨congrArg Prod.snd h₁, congrArg Prod.snd h₂, congrArg Prod.fst h₂⟩
    · -- At `v` only the side which is crossed by the arm `j` contributes.
      intro m _ hm
      refine change_eq_zero ?_
      have := hc j v hvN m
      rw [disagree, hSv, hSv] at this
      simp only [r]
      rw [← this]
      obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) m
      have hij : i ≠ j := fun h ↦ hm (h ▸ rfl)
      simp only [hinj.eq_iff]
      clear * - hij
      revert i j; decide
    · simp
  -- Compare the colours at the end of one side and at the beginning of the next one.
  have hstep (j : ZMod 3) : κ (j + 1) = κ j + 1 := by
    have h₁ := key j
    have h₂ := key (j + 1)
    have hne' : κ (j + 1) ≠ κ j := fun h ↦ absurd (hinj h) (by clear * -; revert j; decide)
    rcases zmod_three_cases (κ (j + 1)) (κ j) with h | h | h
    · exact absurd h hne'
    · exact h
    · rw [h, show κ j + 2 + 1 = κ j by generalize κ j = m; clear * -; revert m; decide] at h₂
      rw [h₂.2.2] at h₁
      exact absurd h₁.1 (by decide)
  refine ⟨κ 0, fun j ↦ ?_⟩
  have h₁ := hstep 0
  have h₂ := hstep 1
  rw [zero_add] at h₁
  rw [show (1 + 1 : ZMod 3) = 2 from rfl] at h₂
  obtain rfl | rfl | rfl := zmod_three_eq j
  · rw [zero_add]
  · rw [h₁, add_comm]
  · rw [h₂, h₁, add_assoc, add_comm]
    rfl

end Arms

end TruthMines.Core.Probability.StatMech.TriangularLattice
