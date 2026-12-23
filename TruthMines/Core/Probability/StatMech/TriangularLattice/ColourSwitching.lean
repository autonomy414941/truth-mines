module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.ThreeArms

/-!
# Smirnov's colour switching identity

Let `T` be the triangle `0 ≤ b ≤ a ≤ N` with the boundary colour `1` on the arc `i` and `0` on the
other two arcs, and with independent uniformly random colours of the interior sites. The interface
has one strand `K` which joins the two ends of the arc `i`. The event `Separated N i v` says that
the face `v` is joined to the gate `i` in the complement of `K`, so that a path of the colour `0`
separates `v` from the arc `i`.

* `card_separated_sdiff`: let `v` be a face of the triangle whose three neighbours belong to the
  triangle. For the neighbour `u = v.nbr k`, the number of configurations in
  `Separated N i u \ Separated N i v` depends only on `k - i` and `v`. It is the number of the
  contours with three arms from the neighbours of `v` to the gates in a cyclic order given by
  `k - i`;
* `sum_card_separated_le` and `le_sum_card_separated`: the three events `Separated N i v` have total
  probability at most `1`. For a face `v` as above, the defect is at most the number of the contours
  with three arms, divided by the number of the configurations.

References: S. Smirnov, *C. R. Acad. Sci. Paris* 333 (2001) 239–244; M. Khristoforov and S. Smirnov,
*Percolation and O(1) loop model*, arXiv:2111.15612.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open Face

variable {N : ℤ} {f g v x : Face} {i j k m c : ZMod 3} {D : Finset Face}
  {η ζ : ZMod 3 → Face → ZMod 2} {s : Face → ZMod 2}

/-! ## Changes of a contour at one face -/

theorem strand_eq_singleton (h : ∀ k, η k v = 0) : strand η v = {v} :=
  Set.Subset.antisymm (strand_subset rfl fun f hf _ k hk ↦ by
    obtain rfl := Set.mem_singleton_iff.1 hf
    exact absurd (h k) hk) (Set.singleton_subset_iff.2 self_mem_strand)

theorem notMem_strand (h : ∀ k, η k v = 0) (hx : x ≠ v) : v ∉ strand η x := fun h' ↦ by
  have := mem_strand_comm.1 h'
  rw [strand_eq_singleton h] at this
  exact hx this

theorem strand_mono (h : ∀ k f, η k f ≠ 0 → ζ k f ≠ 0) (hζ : IsContour ζ) (x : Face) :
    strand η x ⊆ strand ζ x :=
  strand_subset self_mem_strand fun f hf _ k hk ↦ hζ.nbr_mem_strand hf (h k f hk)

/-- The edges of `ζ` are among the three edges of the face `v`. -/
def EdgesAt (v : Face) (ζ : ZMod 3 → Face → ZMod 2) : Prop :=
  ∀ k f, ζ k f ≠ 0 → f = v ∨ f = v.nbr k

theorem edgesAt_edgeContour (k : ZMod 3) (v : Face) : EdgesAt v (edgeContour k v) :=
  fun _ _ h ↦ by
    obtain ⟨rfl, h⟩ := edgeContour_ne_zero h
    exact h

theorem EdgesAt.add {ζ' : ZMod 3 → Face → ZMod 2} (h : EdgesAt v ζ) (h' : EdgesAt v ζ') :
    EdgesAt v (ζ + ζ') := fun k f hk ↦ by
  by_cases h₁ : ζ k f = 0
  · exact h' k f fun h₂ ↦ hk (by simp [h₁, h₂])
  · exact h k f h₁

/-- If the edges at `v` are removed, then a strand which contained `v` contains a neighbour of
`v`. -/
theorem exists_nbr_mem_strand (hη : IsContour η) (hζ : IsContour ζ) (hζv : EdgesAt v ζ)
    (h₀ : ∀ k, (η + ζ) k v = 0) (hx : x ≠ v) (h : v ∈ strand η x) :
    ∃ m, v.nbr m ∈ strand (η + ζ) x := by
  by_contra! h'
  have hv := notMem_strand h₀ hx
  have := strand_congr (hη.add hζ) hη (x := x) fun f hf k ↦ by
    by_contra hne
    have h₁ : ζ k f ≠ 0 := fun h₁ ↦ hne (by simp [h₁])
    rcases hζv k f h₁ with rfl | rfl
    exacts [hv hf, h' _ hf]
  exact hv (this ▸ h)

/-- The three edges of the face `v`. -/
def star (v : Face) : ZMod 3 → Face → ZMod 2 :=
  edgeContour 0 v + edgeContour 1 v + edgeContour 2 v

theorem star_apply (k : ZMod 3) (v : Face) : star v k v = 1 := by
  simp only [star, Pi.add_apply, edgeContour, true_or, and_true]
  revert k; decide

theorem star_mem (hv : v ∈ D) :
    star v ∈ contours D (Pi.single v 1 + ∑ j, Pi.single (v.nbr j) 1) := by
  have := add_mem_contours (add_mem_contours (edgeContour_mem (D := D) (k := 0) (.inl hv))
    (edgeContour_mem (k := 1) (.inl hv))) (edgeContour_mem (k := 2) (.inl hv))
  have key (t a b c : Face → ZMod 2) (h : t + t = 0) :
      t + a + (t + b) + (t + c) = t + (a + b + c) :=
    calc t + a + (t + b) + (t + c) = t + t + (t + (a + b + c)) := by abel
      _ = t + (a + b + c) := by rw [h, zero_add]
  rw [sum_zmod_three _ 0, zero_add, zero_add]
  rwa [key _ _ _ _ (add_self_source _)] at this

theorem edgesAt_star (v : Face) : EdgesAt v (star v) :=
  ((edgesAt_edgeContour 0 v).add (edgesAt_edgeContour 1 v)).add (edgesAt_edgeContour 2 v)

/-! ## The events -/

/-- The face `v` is joined to the gate `i` in the complement of the strand which joins the other two
gates. -/
def Separated (N : ℤ) (i : ZMod 3) (v : Face) (η : ZMod 3 → Face → ZMod 2) : Prop :=
  DualJoined (triangleFaces N) (strand η (gate N (i + 1)))ᶜ (gate N i) v

/-- The sources at the two ends of the arc `i`. -/
def arcSource (N : ℤ) (i : ZMod 3) : Face → ZMod 2 :=
  Pi.single (gate N (i + 1)) 1 + Pi.single (gate N (i + 2)) 1

/-- The sources at the three gates and at `v`. -/
def pointSource (N : ℤ) (v : Face) : Face → ZMod 2 :=
  ∑ j, Pi.single (gate N j) 1 + Pi.single v 1

theorem arcSource_add (N : ℤ) (i : ZMod 3) (v : Face) :
    arcSource N i + (Pi.single (gate N i) 1 + Pi.single v 1) = pointSource N v := by
  rw [arcSource, pointSource, sum_zmod_three _ i]
  abel

/-- The contours with three arms from the neighbours of `v` to the gates. The arm to the gate `j`
starts at the neighbour `j + c`. -/
def threeArms (N : ℤ) (c : ZMod 3) (v : Face) : Set (ZMod 3 → Face → ZMod 2) :=
  {η | η ∈ contours (triangleFaces N) (armSource N v) ∧ (∀ k, η k v = 0) ∧
    ∀ j, v.nbr (j + c) ∈ strand η (gate N j)}

theorem finite_threeArms (N : ℤ) (c : ZMod 3) (v : Face) : (threeArms N c v).Finite :=
  (finite_contours _ _).subset fun _ h ↦ h.1

theorem ne_gate (hv : v ∈ triangleFaces N) (j : ZMod 3) : gate N j ≠ v :=
  fun h ↦ gate_notMem N j (h ▸ hv)

theorem pointSource_ne_zero (h : pointSource N v f ≠ 0) : (∃ j, f = gate N j) ∨ f = v := by
  by_contra! h'
  exact h (by simp [pointSource, h'.1, h'.2])

theorem pointSource_gate (hv : v ∈ triangleFaces N) (i : ZMod 3) :
    pointSource N v (gate N i) = 1 := by
  simp [pointSource, Pi.single_apply, (gate_injective N).eq_iff, ne_gate hv i]

theorem pointSource_self (hv : v ∈ triangleFaces N) : pointSource N v v = 1 := by
  simp [pointSource, (ne_gate hv _).symm]

/-! ### The sum rule -/

/-- With sources at the gates and at `v`, the event `Separated N i v` says that the strand of `v`
contains the gate `i` and no other gate. -/
theorem separated_iff (hv : v ∈ triangleFaces N)
    (hη : η ∈ contours (triangleFaces N) (pointSource N v)) : Separated N i v η ↔
      gate N i ∈ strand η v ∧ gate N (i + 1) ∉ strand η v ∧ gate N (i + 2) ∉ strand η v := by
  constructor
  · intro h
    have h₁ : gate N i ∉ strand η (gate N (i + 1)) := h.left_mem
    have h₂ : v ∉ strand η (gate N (i + 1)) := h.right_mem
    have h₃ : gate N (i + 2) ∈ strand η (gate N (i + 1)) := by
      obtain ⟨y, hy, hyK, hys⟩ := exists_mem_strand_ne hη (x := gate N (i + 1))
        (by rw [pointSource_gate hv]; decide)
      rcases pointSource_ne_zero hys with ⟨j, rfl⟩ | rfl
      · rcases zmod_three_cases j i with rfl | rfl | rfl
        exacts [absurd hyK h₁, absurd rfl hy, hyK]
      · exact absurd hyK h₂
    have h₄ : gate N (i + 1) ∉ strand η v := fun h ↦ h₂ (mem_strand_comm.1 h)
    have h₅ : gate N (i + 2) ∉ strand η v := fun h ↦ h₂ (mem_strand_trans h₃ (mem_strand_comm.1 h))
    refine ⟨?_, h₄, h₅⟩
    obtain ⟨y, hy, hyK, hys⟩ := exists_mem_strand_ne hη (x := v)
      (by rw [pointSource_self hv]; decide)
    rcases pointSource_ne_zero hys with ⟨j, rfl⟩ | rfl
    · rcases zmod_three_cases j i with rfl | rfl | rfl
      exacts [hyK, absurd hyK h₄, absurd hyK h₅]
    · exact absurd rfl hy
  · rintro ⟨h₁, h₂, -⟩
    exact (dualJoined_of_mem_strand hη h₁).symm.mono subset_rfl fun f hf hf' ↦
      h₂ (mem_strand_trans hf (mem_strand_comm.1 hf'))

/-- The number of the configurations in `Separated N i v`, in terms of contours with sources at the
gates and at `v`. -/
theorem card_separated (N : ℤ) (i : ZMod 3) (v : Face) :
    Nat.card {η // η ∈ contours (triangleFaces N) (arcSource N i) ∧ Separated N i v η} =
      Nat.card {η // η ∈ contours (triangleFaces N) (pointSource N v) ∧ Separated N i v η} := by
  have := card_switch (triangleFaces N) (arcSource N i) (gate N (i + 1)) (gate N i) v fun _ ↦ True
  simpa only [arcSource_add, and_true, Separated] using this

theorem separated_disjoint (hv : v ∈ triangleFaces N)
    (hη : η ∈ contours (triangleFaces N) (pointSource N v)) (hi : Separated N i v η)
    (hj : Separated N j v η) : i = j := by
  have h₁ := (separated_iff hv hη).1 hi
  have h₂ := (separated_iff hv hη).1 hj
  rcases zmod_three_cases j i with rfl | rfl | rfl
  exacts [rfl, absurd h₂.1 h₁.2.1, absurd h₂.1 h₁.2.2]

/-- The three events have total probability at most `1`. -/
theorem sum_card_separated_le (hv : v ∈ triangleFaces N) :
    ∑ i, Nat.card {η // η ∈ contours (triangleFaces N) (arcSource N i) ∧ Separated N i v η} ≤
      Nat.card (contours (triangleFaces N) (pointSource N v)) := by
  classical
  have hfin := finite_contours (triangleFaces N) (pointSource N v)
  have h (Q : (ZMod 3 → Face → ZMod 2) → Prop) :
      Nat.card {η // η ∈ contours (triangleFaces N) (pointSource N v) ∧ Q η} =
        (hfin.toFinset.filter Q).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun η ↦ by simp)
  simp only [card_separated, h]
  rw [← Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_filter.2 fun η hη hi hj ↦
    hij (separated_disjoint hv (hfin.mem_toFinset.1 hη) hi hj)]
  refine (Finset.card_le_card (Finset.biUnion_subset.2 fun i _ ↦ Finset.filter_subset _ _)).trans ?_
  rw [Nat.card_eq_card_finite_toFinset hfin]

/-- Let the neighbours of `v` belong to the triangle. A contour which is in none of the three events
has three arms at `v`, after the addition of the three edges of `v`. -/
theorem add_star_mem_threeArms (hN : 0 < N) (hv : v ∈ triangleFaces N)
    (hv' : ∀ j, v.nbr j ∈ triangleFaces N)
    (hη : η ∈ contours (triangleFaces N) (pointSource N v)) (h : ∀ i, ¬ Separated N i v η) :
    ∃ c, η + star v ∈ threeArms N c v := by
  -- All gates belong to the strand of `v`.
  have hs (j : ZMod 3) : pointSource N v (gate N j) ≠ 0 := by rw [pointSource_gate hv]; decide
  have hall (j : ZMod 3) : gate N j ∈ strand η v := by
    obtain ⟨y, hy, hyK, hys⟩ := exists_mem_strand_ne hη (x := v)
      (by rw [pointSource_self hv]; decide)
    obtain ⟨i, rfl⟩ : ∃ i, y = gate N i := (pointSource_ne_zero hys).resolve_right hy
    have h₁ : gate N (i + 1) ∈ strand η v ∨ gate N (i + 2) ∈ strand η v := by
      by_contra! h'
      exact h i ((separated_iff hv hη).2 ⟨hyK, h'⟩)
    -- The strand of the third gate contains another source.
    have h₂ {a b : ZMod 3} (ha : gate N a ∈ strand η v) (hb : gate N b ∈ strand η v)
        (hj : ∀ m, m = a ∨ m = b ∨ m = j) : gate N j ∈ strand η v := by
      obtain ⟨z, hz, hzK, hzs⟩ := exists_mem_strand_ne hη (hs j)
      rcases pointSource_ne_zero hzs with ⟨m, rfl⟩ | rfl
      · rcases hj m with rfl | rfl | rfl
        exacts [mem_strand_trans ha (mem_strand_comm.1 hzK),
          mem_strand_trans hb (mem_strand_comm.1 hzK), absurd rfl hz]
      · exact mem_strand_comm.1 hzK
    rcases zmod_three_cases j i with rfl | rfl | rfl
    · exact hyK
    · rcases h₁ with h₁ | h₁
      · exact h₁
      · exact h₂ hyK h₁ (by clear * -; revert i; decide)
    · rcases h₁ with h₁ | h₁
      · exact h₂ hyK h₁ (by clear * -; revert i; decide)
      · exact h₁
  -- The face `v` has three edges, because otherwise it is a leaf.
  have hsv : source η v = 1 := by rw [hη.2.2, pointSource_self hv]
  have h₃ (k : ZMod 3) : η k v = 1 := by
    by_contra hk
    have hk : η k v = 0 := by
      by_contra h
      exact hk (zmod_two_ne_zero.1 h)
    have hgate (j : ZMod 3) : ∀ a b, (strandGraph η).Adj (gate N j) a →
        (strandGraph η).Adj (gate N j) b → a = b := by
      rintro _ _ ⟨k, rfl, hk, -⟩ ⟨l, rfl, hl, -⟩
      have h := gate_notMem N j
      rw [(isDisc_triangle N).outer _ h k l
        ((hη.2.1 k _ (zmod_two_ne_zero.2 hk)).resolve_left h)
        ((hη.2.1 l _ (zmod_two_ne_zero.2 hl)).resolve_left h)]
    have hleaf : ∀ a b, (strandGraph η).Adj v a → (strandGraph η).Adj v b → a = b := by
      rintro _ _ ⟨l, rfl, hl, -⟩ ⟨m, rfl, hm, -⟩
      rw [source, sum_zmod_three _ k, hk, zero_add] at hsv
      have hlk : l ≠ k := by rintro rfl; rw [hk] at hl; exact absurd hl (by decide)
      have hmk : m ≠ k := by rintro rfl; rw [hk] at hm; exact absurd hm (by decide)
      rcases zmod_three_cases l k with h | rfl | rfl <;>
        rcases zmod_three_cases m k with h' | rfl | rfl <;>
        first
          | exact absurd h hlk
          | exact absurd h' hmk
          | rfl
          | (rw [hl, hm] at hsv; exact absurd hsv (by decide))
    have := eq_of_leaves (fun w a b c hwa hwb hwc ↦ ?_) hleaf (hgate 0) (hgate 1) (hall 0) (hall 1)
      (ne_gate hv 0).symm (ne_gate hv 1).symm
    · exact absurd (gate_injective N this) (by decide)
    · by_cases hw : pointSource N v w = 0
      · obtain ⟨k, rfl, hk, -⟩ := hwa
        obtain ⟨l, rfl, hl, -⟩ := hwb
        obtain ⟨m, rfl, hm, -⟩ := hwc
        exact (two_of_source_eq_zero (by rw [hη.2.2, hw]) hk hl hm).imp (congrArg _)
          (Or.imp (congrArg _) (congrArg _))
      · rcases pointSource_ne_zero hw with ⟨j, rfl⟩ | rfl
        · exact .inl (hgate j _ _ hwa hwb)
        · exact .inl (hleaf _ _ hwa hwb)
  have h₀ (k : ZMod 3) : (η + star v) k v = 0 := by
    change η k v + star v k v = 0
    rw [h₃, star_apply]; decide
  have hmem : η + star v ∈ contours (triangleFaces N) (armSource N v) := by
    have := add_mem_contours hη (star_mem hv)
    rwa [pointSource, add_assoc, ← add_assoc (Pi.single v 1), add_self_source, zero_add] at this
  have hκ (j : ZMod 3) : ∃ m, v.nbr m ∈ strand (η + star v) (gate N j) :=
    exists_nbr_mem_strand hη.1 (star_mem (D := triangleFaces N) hv).1 (edgesAt_star v) h₀
      (ne_gate hv j) (mem_strand_comm.1 (hall j))
  choose κ hκ using hκ
  obtain ⟨c, hc⟩ := exists_eq_add_of_mem_strand hv' hmem h₀ hN hv hκ
  exact ⟨c, hmem, h₀, fun j ↦ hc j ▸ hκ j⟩

/-- If the neighbours of `v` belong to the triangle, the defect in the sum over the three events is
at most the number of the contours with three arms. -/
theorem le_sum_card_separated (hN : 0 < N) (hv : v ∈ triangleFaces N)
    (hv' : ∀ j, v.nbr j ∈ triangleFaces N) :
    Nat.card (contours (triangleFaces N) (pointSource N v)) ≤
      ∑ i, Nat.card {η // η ∈ contours (triangleFaces N) (arcSource N i) ∧ Separated N i v η} +
        ∑ c, Nat.card (threeArms N c v) := by
  classical
  have hfin := finite_contours (triangleFaces N) (pointSource N v)
  have h (Q : (ZMod 3 → Face → ZMod 2) → Prop) :
      Nat.card {η // η ∈ contours (triangleFaces N) (pointSource N v) ∧ Q η} =
        (hfin.toFinset.filter Q).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun η ↦ by simp)
  have h' (c : ZMod 3) : Nat.card (threeArms N c v) = ((finite_threeArms N c v).toFinset.image
      (· + star v)).card := by
    rw [Finset.card_image_of_injective _ (add_left_injective _),
      Nat.card_eq_card_finite_toFinset (finite_threeArms N c v)]
  simp only [card_separated, h, h']
  rw [Nat.card_eq_card_finite_toFinset hfin]
  refine (Finset.card_le_card fun η hη ↦ ?_).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_biUnion_le (s := Finset.univ)) (Finset.card_biUnion_le
      (s := Finset.univ))))
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
    Finset.mem_image, Set.Finite.mem_toFinset]
  have hη := hfin.mem_toFinset.1 hη
  by_cases hs : ∃ i, Separated N i v η
  · obtain ⟨i, hi⟩ := hs
    exact .inl ⟨i, hη, hi⟩
  · obtain ⟨c, hc⟩ := add_star_mem_threeArms hN hv hv' hη (not_exists.1 hs)
    exact .inr ⟨c, _, hc, by rw [add_assoc, add_self_contour, add_zero]⟩

/-! ### The identity -/

/-- **Smirnov's identity.** Let the neighbours of `v` belong to the triangle. The number of the
configurations for which the neighbour `v.nbr k` is separated from the arc `i` but `v` lies on the
strand depends only on `k - i` and `v`. -/
theorem card_separated_sdiff (hN : 0 < N) (hv : v ∈ triangleFaces N)
    (hv' : ∀ j, v.nbr j ∈ triangleFaces N) (i k : ZMod 3) :
    Nat.card {η // η ∈ contours (triangleFaces N) (arcSource N i) ∧ Separated N i (v.nbr k) η ∧
      v ∈ strand η (gate N (i + 1))} = Nat.card (threeArms N (k - i) v) := by
  set D := triangleFaces N
  have h := card_switch D (arcSource N i) (gate N (i + 1)) (gate N i) (v.nbr k) fun K ↦ v ∈ K
  rw [arcSource_add] at h
  refine h.trans ?_
  -- Add the other two edges of `v`.
  set ζ := edgeContour (k + 1) v + edgeContour (k + 2) v with hζdef
  have hk₁ : k + 1 ≠ k := by clear * -; revert k; decide
  have hk₂ : k + 2 ≠ k := by clear * -; revert k; decide
  have hk₃ : k + 1 ≠ k + 2 := by clear * -; revert k; decide
  have hζ : ζ ∈ contours D (Pi.single (v.nbr (k + 1)) 1 + Pi.single (v.nbr (k + 2)) 1) := by
    have := add_mem_contours (edgeContour_mem (D := D) (k := k + 1) (.inl hv))
      (edgeContour_mem (k := k + 2) (.inl hv))
    rwa [add_add_add_comm, add_self_source, zero_add] at this
  have hζv : EdgesAt v ζ := (edgesAt_edgeContour _ v).add (edgesAt_edgeContour _ v)
  have hζ₀ : ζ k v = 0 := by simp [ζ, edgeContour_of_ne hk₁.symm, edgeContour_of_ne hk₂.symm]
  have hζ₁ : ζ (k + 1) v = 1 := by simp [ζ, edgeContour_self, edgeContour_of_ne hk₃]
  have hζ₂ : ζ (k + 2) v = 1 := by simp [ζ, edgeContour_self, edgeContour_of_ne hk₃.symm]
  have hζf {l : ZMod 3} {f : Face} (h : ζ l f ≠ 0) :
      f = v ∨ f = v.nbr (k + 1) ∨ f = v.nbr (k + 2) := by
    rcases hζv l f h with rfl | rfl
    · exact .inl rfl
    · rcases zmod_three_cases l k with rfl | rfl | rfl
      · rw [hζ.1] at h
        exact absurd hζ₀ h
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  have hsrc : pointSource N (v.nbr k) +
      (Pi.single (v.nbr (k + 1)) 1 + Pi.single (v.nbr (k + 2)) 1) = armSource N v := by
    rw [pointSource, armSource, sum_zmod_three (fun j ↦ Pi.single (v.nbr j) 1) k]
    abel
  have hne (j m : ZMod 3) : v.nbr m ≠ gate N j := fun h ↦ gate_notMem N j (h ▸ hv' m)
  have hs₂ (m : ZMod 3) : armSource N v (v.nbr m) ≠ 0 := by rw [armSource_nbr hv']; decide
  refine Nat.card_congr
    { toFun := fun η ↦ ⟨η.1 + ζ, ?_⟩
      invFun := fun η ↦ ⟨η.1 + ζ, ?_⟩
      left_inv := fun η ↦ Subtype.ext (by simp only [add_assoc, add_self_contour, add_zero])
      right_inv := fun η ↦ Subtype.ext (by simp only [add_assoc, add_self_contour, add_zero]) }
  · obtain ⟨η, hη, hsep, hvK⟩ := η
    simp only at hsep hvK ⊢
    have hgi : gate N i ∉ strand η (gate N (i + 1)) := hsep.left_mem
    have hu : v.nbr k ∉ strand η (gate N (i + 1)) := hsep.right_mem
    have hηk : η k v = 0 := by
      by_contra h
      exact hu (hη.1.nbr_mem_strand hvK h)
    have hs (j : ZMod 3) : pointSource N (v.nbr k) (gate N j) ≠ 0 := by
      rw [pointSource_gate (hv' k)]; decide
    have hsv : source η v = 0 := by
      rw [hη.2.2]
      by_contra h
      rcases pointSource_ne_zero h with ⟨j, h⟩ | h
      exacts [ne_gate hv j h.symm, nbr_ne v k h.symm]
    have hηv : η (k + 1) v = 1 ∧ η (k + 2) v = 1 := by
      rw [source, sum_zmod_three _ k, hηk, zero_add] at hsv
      have h₁ : η (k + 2) v = η (k + 1) v := (CharTwo.add_eq_zero.1 hsv).symm
      rw [h₁, and_self]
      by_contra h₂
      have h₂ : η (k + 1) v = 0 := by
        by_contra h
        exact h₂ (zmod_two_ne_zero.1 h)
      refine notMem_strand (fun l ↦ ?_) (ne_gate hv (i + 1)) hvK
      rcases zmod_three_cases l k with rfl | rfl | rfl
      exacts [hηk, h₂, h₁.trans h₂]
    have h₀ (l : ZMod 3) : (η + ζ) l v = 0 := by
      change η l v + ζ l v = 0
      rcases zmod_three_cases l k with rfl | rfl | rfl
      · rw [hηk, hζ₀, add_zero]
      · rw [hηv.1, hζ₁]; decide
      · rw [hηv.2, hζ₂]; decide
    have hmem : η + ζ ∈ contours D (armSource N v) := hsrc ▸ add_mem_contours hη hζ
    -- The strand of the gate `i` ends at `v.nbr k`, and it does not change.
    have hi : v.nbr k ∈ strand (η + ζ) (gate N i) := by
      have h₁ : v.nbr k ∈ strand η (gate N i) := by
        obtain ⟨y, hy, hyK, hys⟩ := exists_mem_strand_ne hη (hs i)
        rcases pointSource_ne_zero hys with ⟨j, rfl⟩ | rfl
        · rcases zmod_three_cases j i with rfl | rfl | rfl
          · exact absurd rfl hy
          · exact absurd (mem_strand_comm.1 hyK) hgi
          · -- The gates `i + 1` and `i + 2` belong to the same strand.
            obtain ⟨z, hz, hzK, hzs⟩ := exists_mem_strand_ne hη (hs (i + 1))
            rcases pointSource_ne_zero hzs with ⟨l, rfl⟩ | rfl
            · rcases zmod_three_cases l i with rfl | rfl | rfl
              exacts [absurd hzK hgi, absurd rfl hz,
                absurd (mem_strand_trans hzK (mem_strand_comm.1 hyK)) hgi]
            · exact absurd hzK hu
        · exact hyK
      have h₂ : strand (η + ζ) (gate N i) = strand η (gate N i) :=
        strand_congr hη.1 hmem.1 fun f hf l ↦ by
          have hf' : f ∉ strand η (gate N (i + 1)) := fun h ↦
            hgi (mem_strand_trans h (mem_strand_comm.1 hf))
          have : ζ l f = 0 := by
            by_contra h
            rcases hζf h with rfl | rfl | rfl
            · exact hf' hvK
            · exact hf' (hη.1.nbr_mem_strand hvK (by rw [hηv.1]; decide))
            · exact hf' (hη.1.nbr_mem_strand hvK (by rw [hηv.2]; decide))
          simp [this]
      rwa [h₂]
    have hi₂ : gate N (i + 2) ∈ strand η (gate N (i + 1)) := by
      obtain ⟨z, hz, hzK, hzs⟩ := exists_mem_strand_ne hη (hs (i + 1))
      rcases pointSource_ne_zero hzs with ⟨l, rfl⟩ | rfl
      · rcases zmod_three_cases l i with rfl | rfl | rfl
        exacts [absurd hzK hgi, absurd rfl hz, hzK]
      · exact absurd hzK hu
    have hκ (j : ZMod 3) : ∃ m, v.nbr m ∈ strand (η + ζ) (gate N j) := by
      rcases zmod_three_cases j i with rfl | rfl | rfl
      · exact ⟨k, hi⟩
      · exact exists_nbr_mem_strand hη.1 hζ.1 hζv h₀ (ne_gate hv _) hvK
      · exact exists_nbr_mem_strand hη.1 hζ.1 hζv h₀ (ne_gate hv _)
          (mem_strand_trans (mem_strand_comm.1 hi₂) hvK)
    choose κ hκ using hκ
    obtain ⟨c, hc⟩ := exists_eq_add_of_mem_strand hv' hmem h₀ hN hv hκ
    have hck : k = i + c := by
      rw [← hc]
      exact nbr_injective v (eq_of_mem_strand_gate hv' hmem h₀ hi (hκ i) (hs₂ _) (hs₂ _)
        (hne _ _) (hne _ _))
    refine ⟨hmem, h₀, fun j ↦ ?_⟩
    rw [hck, add_sub_cancel_left, ← hc]
    exact hκ j
  · obtain ⟨η, hη, h₀, harm⟩ := η
    simp only at h₀ harm ⊢
    have hmem : η + ζ ∈ contours D (pointSource N (v.nbr k)) := by
      have := add_mem_contours hη hζ
      rwa [← hsrc, add_assoc, add_self_source, add_zero] at this
    have hle : ∀ l f, η l f ≠ 0 → (η + ζ) l f ≠ 0 := fun l f hlf ↦ by
      have : ζ l f = 0 := by
        by_contra h'
        rcases hζv l f h' with rfl | rfl
        · exact hlf (h₀ l)
        · exact hlf (by rw [hη.1, h₀])
      simpa [this] using hlf
    have h₁ : v ∈ strand (η + ζ) (gate N (i + 1)) := by
      have h₂ := strand_mono hle hmem.1 _ (harm (i + 1))
      rw [show i + 1 + (k - i) = k + 1 by ring] at h₂
      have h₃ := hmem.1.nbr_mem_strand h₂ (k := k + 1) (by
        change η (k + 1) (v.nbr (k + 1)) + ζ (k + 1) (v.nbr (k + 1)) ≠ 0
        rw [hη.1, h₀, hζ.1, hζ₁]; decide)
      rwa [nbr_nbr] at h₃
    have hvi : v ∉ strand η (gate N i) := notMem_strand h₀ (ne_gate hv i)
    have hki : v.nbr k ∈ strand η (gate N i) := by
      have := harm i
      rwa [add_sub_cancel] at this
    have h₂ : strand (η + ζ) (gate N i) = strand η (gate N i) :=
      strand_congr hη.1 hmem.1 fun f hf l ↦ by
        have : ζ l f = 0 := by
          by_contra h
          have key (m : ZMod 3) (hm : m ≠ k) : v.nbr m ∉ strand η (gate N i) := fun h ↦
            hm (nbr_injective v (eq_of_mem_strand_gate hv' hη h₀ h hki (hs₂ _) (hs₂ _)
              (hne _ _) (hne _ _)))
          rcases hζf h with rfl | rfl | rfl
          exacts [hvi hf, key _ hk₁ hf, key _ hk₂ hf]
        simp [this]
    refine ⟨hmem, ?_, h₁⟩
    refine (dualJoined_of_mem_strand hmem (h₂.symm ▸ hki)).mono subset_rfl fun f hf hf' ↦ ?_
    have := mem_strand_trans hf (mem_strand_trans (mem_strand_comm.1 hf') h₁)
    exact hvi (h₂ ▸ this)

end TruthMines.Core.Probability.StatMech.TriangularLattice
