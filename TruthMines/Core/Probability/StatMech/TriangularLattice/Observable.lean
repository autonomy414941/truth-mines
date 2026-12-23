module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.ColourSwitching
public import TruthMines.Core.Probability.StatMech.TriangularLattice.EquilateralTriangle

/-!
# Smirnov's observable in the triangle

Let `h i v` be the probability that a path of the colour `0` separates the face `v` from the arc `i`
of the boundary of the triangle, for site percolation at `p = 1 / 2` (`separation`). In the formal
definition the event is `Separated N i v` for the interface. In the last three items, `v` is a face
whose three neighbours belong to the triangle.

* `sum_separation_le_one`: the sum `h 0 v + h 1 v + h 2 v` is at most `1`;
* `one_le_sum_separation`: this sum is at least `1 - ∑ c, armProbability N c v`;
* `edgeSeparation_eq`: the probability that `v` or a given neighbour of `v` is separated from the
  arc `i`, by Smirnov's identity;
* `sum_edgeObservable_eq_zero`: the sum of these probabilities with the weights `ω ^ i`, where
  `ω = exp (2 π i / 3)`, has discrete contour integral zero around `v`.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Face

variable {N : ℤ} {f g v : Face} {i k c : ZMod 3} {p : I}

/-! ## Connectedness of the dual graph -/

private theorem dualJoined_column {S : Set Face} (hS : S ⊆ triangleFaces N) {a b b' : ℤ}
    (hb : b ≤ b') (h : ∀ t, b ≤ t → t < b' → ⟨a, t, true⟩ ∈ S ∧ ⟨a, t, false⟩ ∈ S)
    (h' : ⟨a, b', true⟩ ∈ S) : DualJoined (triangleFaces N) S ⟨a, b, true⟩ ⟨a, b', true⟩ := by
  obtain ⟨n, rfl⟩ := Int.le.dest hb
  clear hb
  induction n with
  | zero => simpa using ConnectedIn.refl (by simpa using h')
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := h (b + n) (by omega) (by omega)
    refine (ih (fun t ht ht' ↦ h t ht (by omega)) h₁).trans
      ((DualJoined.of_nbr (k := 2) (.inl (hS h₁)) h₁ h₂).trans ?_)
    have h₃ : Face.nbr ⟨a, b + n, false⟩ 0 = ⟨a, b + (n + 1 : ℕ), true⟩ := by
      simp [add_assoc]
    exact h₃ ▸ DualJoined.of_nbr (k := 0) (.inl (hS h₂)) h₂ (h₃ ▸ h')

private theorem dualJoined_row {S : Set Face} (hS : S ⊆ triangleFaces N) {a a' b : ℤ}
    (ha : a ≤ a') (h : ∀ t, a < t → t ≤ a' → ⟨t, b, true⟩ ∈ S ∧ ⟨t, b, false⟩ ∈ S)
    (h' : ⟨a, b, true⟩ ∈ S) : DualJoined (triangleFaces N) S ⟨a, b, true⟩ ⟨a', b, true⟩ := by
  obtain ⟨n, rfl⟩ := Int.le.dest ha
  clear ha
  induction n with
  | zero => simpa using ConnectedIn.refl h'
  | succ n ih =>
    have h₀ := ih fun t ht ht' ↦ h t ht (by omega)
    obtain ⟨h₁, h₂⟩ := h (a + (n + 1 : ℕ)) (by omega) le_rfl
    have h₃ : Face.nbr ⟨a + n, b, true⟩ 1 = ⟨a + (n + 1 : ℕ), b, false⟩ := by simp [add_assoc]
    refine (h₀.trans (h₃ ▸ DualJoined.of_nbr (k := 1) (.inl (hS h₀.right_mem)) h₀.right_mem
      (h₃ ▸ h₂))).trans ?_
    exact DualJoined.of_nbr (k := 2) (.inl (hS h₂)) h₂ h₁

/-- Two faces of the triangle are joined in the dual graph by faces whose coordinates lie between
theirs. -/
theorem dualJoined_box (hf : f ∈ triangleFaces N) (hg : g ∈ triangleFaces N) :
    DualJoined (triangleFaces N) {w | w ∈ triangleFaces N ∧ (min f.a g.a ≤ w.a ∧
      w.a ≤ max f.a g.a) ∧ min f.b g.b ≤ w.b ∧ w.b ≤ max f.b g.b} f g := by
  wlog hab : f.a ≤ g.a generalizing f g
  · have := this hg hf (by omega)
    simpa only [min_comm, max_comm] using this.symm
  set S : Set Face := {w | w ∈ triangleFaces N ∧ (min f.a g.a ≤ w.a ∧
      w.a ≤ max f.a g.a) ∧ min f.b g.b ≤ w.b ∧ w.b ≤ max f.b g.b} with hSdef
  have hS : S ⊆ triangleFaces N := fun _ h ↦ h.1
  -- A face is joined to the upward face with the same coordinates.
  have hup {w : Face} (hw : w ∈ S) : DualJoined (triangleFaces N) S w ⟨w.a, w.b, true⟩ := by
    obtain ⟨a, b, _ | _⟩ := w
    · exact DualJoined.of_nbr (k := 2) (.inl hw.1) hw ⟨nbr_mem_of_down hw.1 2, hw.2⟩
    · exact .refl hw
  have hfS : f ∈ S := ⟨hf, by omega, by omega⟩
  have hgS : g ∈ S := ⟨hg, by omega, by omega⟩
  have hf₁ := hup hfS
  have hg₁ := hup hgS
  have hf₂ := mem_up.1 hf₁.right_mem.1
  have hg₂ := mem_up.1 hg₁.right_mem.1
  have h₁ : DualJoined (triangleFaces N) S ⟨f.a, f.b, true⟩ ⟨g.a, f.b, true⟩ :=
    dualJoined_row hS hab (fun t ht ht' ↦ ⟨⟨mem_up.2 (by omega), by simp only; omega⟩,
      ⟨mem_down.2 (by omega), by simp only; omega⟩⟩) hf₁.right_mem
  have h₂ : DualJoined (triangleFaces N) S ⟨g.a, f.b, true⟩ ⟨g.a, g.b, true⟩ := by
    rcases le_total f.b g.b with hb | hb
    · exact dualJoined_column hS hb (fun t ht ht' ↦ ⟨⟨mem_up.2 (by omega), by simp only; omega⟩,
        ⟨mem_down.2 (by omega), by simp only; omega⟩⟩) hg₁.right_mem
    · exact (dualJoined_column hS hb (fun t ht ht' ↦ ⟨⟨mem_up.2 (by omega), by simp only; omega⟩,
        ⟨mem_down.2 (by omega), by simp only; omega⟩⟩) h₁.right_mem).symm
  exact ((hf₁.trans h₁).trans h₂).trans hg₁.symm

/-! ## Probabilities -/

/-- The interface of the random colouring with the boundary colour `1` on the arc `i`. -/
noncomputable def arcInterface (N : ℤ) (i : ZMod 3) (ω : Set (ℤ × ℤ)) : ZMod 3 → Face → ZMod 2 :=
  interface (triangleFaces N) (colouring N (arcColour N i) ω)

theorem arcInterface_mem (hN : 0 < N) (i : ZMod 3) (ω : Set (ℤ × ℤ)) :
    arcInterface N i ω ∈ contours (triangleFaces N) (arcSource N i) := by
  rw [arcSource, ← source_interface_arcColour hN, ← source_interface_colouring (ω := ω)]
  exact interface_mem_contours _

/-- The probability of the event `Separated N i v` for the interface with the boundary colour `1` on
the arc `i`: the face `v` is separated from this arc by a path of the colour `0`. -/
noncomputable def separation (p : I) (N : ℤ) (i : ZMod 3) (v : Face) : ℝ :=
  setBer(Set.univ, p).real {ω | Separated N i v (arcInterface N i ω)}

/-- The probability that `v` or its neighbour `v.nbr k` is separated from the arc `i`. -/
noncomputable def edgeSeparation (p : I) (N : ℤ) (i k : ZMod 3) (v : Face) : ℝ :=
  setBer(Set.univ, p).real {ω | Separated N i v (arcInterface N i ω) ∨
    Separated N i (v.nbr k) (arcInterface N i ω)}

/-- The number of the configurations in the triangle. -/
noncomputable def configurationCount (N : ℤ) : ℝ := 2 ^ (finite_innerSites N).toFinset.card

theorem configurationCount_pos (N : ℤ) : 0 < configurationCount N := by
  unfold configurationCount; positivity

/-- The number of the contours with three arms from the neighbours of `v` to the gates in the cyclic
order given by `c`, divided by the number of the configurations. For `p = 1 / 2` it is the
probability in `measureReal_separated_sdiff`. -/
noncomputable def armProbability (N : ℤ) (c : ZMod 3) (v : Face) : ℝ :=
  Nat.card (threeArms N c v) / configurationCount N

theorem measurableSet_arcInterface (N : ℤ) (i : ZMod 3)
    (Q : (ZMod 3 → Face → ZMod 2) → Prop) : MeasurableSet {ω | Q (arcInterface N i ω)} :=
  measurableSet_of_finite (finite_innerSites N) (dependsOn_colouring Q)

theorem measureReal_arcInterface (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (i : ZMod 3)
    (Q : (ZMod 3 → Face → ZMod 2) → Prop) :
    setBer(Set.univ, p).real {ω | Q (arcInterface N i ω)} =
      Nat.card {η // η ∈ contours (triangleFaces N) (arcSource N i) ∧ Q η} /
        configurationCount N := by
  have := measureReal_interface hp (N := N) (arcColour N i) Q
  rwa [source_interface_arcColour hN] at this

theorem separation_nonneg (p : I) (N : ℤ) (i : ZMod 3) (v : Face) : 0 ≤ separation p N i v :=
  measureReal_nonneg

theorem separation_le_one (p : I) (N : ℤ) (i : ZMod 3) (v : Face) : separation p N i v ≤ 1 :=
  measureReal_le_one

/-- The number of contours with sources at the gates and at `v`. -/
theorem card_pointSource (hN : 0 < N) (hv : v ∈ triangleFaces N) :
    Nat.card (contours (triangleFaces N) (pointSource N v)) = configurationCount N := by
  have h₁ : DualJoined (triangleFaces N) Set.univ (gate N 0) v :=
    (DualJoined.of_nbr (k := 0) (.inr (nbr_gate_mem hN 0)) (Set.mem_univ _)
      (Set.mem_univ _)).trans
      ((dualJoined_box (nbr_gate_mem hN 0) hv).mono subset_rfl (Set.subset_univ _))
  obtain ⟨π, hπ, -⟩ := h₁.exists_contour
  have h₂ : Nat.card (contours (triangleFaces N) (pointSource N v)) =
      Nat.card {η // η ∈ contours (triangleFaces N) (arcSource N 0) ∧ True} := by
    refine Nat.card_congr
      { toFun := fun η ↦ ⟨η.1 + π, ?_, trivial⟩
        invFun := fun η ↦ ⟨η.1 + π, ?_⟩
        left_inv := fun η ↦ Subtype.ext (by simp only [add_assoc, add_self_contour, add_zero])
        right_inv := fun η ↦ Subtype.ext (by simp only [add_assoc, add_self_contour, add_zero]) }
    · have h : pointSource N v + (Pi.single (gate N 0) 1 + Pi.single v 1) = arcSource N 0 := by
        rw [← arcSource_add N 0, add_assoc, add_self_source, add_zero]
      exact h ▸ add_mem_contours η.2 hπ
    · exact arcSource_add N 0 v ▸ add_mem_contours η.2.1 hπ
  have h₃ := measureReal_arcInterface (p := ⟨1 / 2, by norm_num, by norm_num⟩) rfl hN 0
    fun _ ↦ True
  rw [h₂]
  simp only [Set.ofPred_true, probReal_univ] at h₃
  exact ((eq_div_iff (configurationCount_pos N).ne').1 h₃).symm.trans (one_mul _)

/-- The three separation probabilities have sum at most `1`. -/
theorem sum_separation_le_one (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (hv : v ∈ triangleFaces N) :
    ∑ i, separation p N i v ≤ 1 := by
  simp only [separation, measureReal_arcInterface hp hN]
  rw [← Finset.sum_div, div_le_one (configurationCount_pos N), ← card_pointSource hN hv]
  exact_mod_cast sum_card_separated_le hv

/-- If the neighbours of `v` belong to the triangle, the defect in the sum of the separation
probabilities is at most the sum of the three numbers `armProbability N c v`. -/
theorem one_le_sum_separation (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (hv : v ∈ triangleFaces N)
    (hv' : ∀ j, v.nbr j ∈ triangleFaces N) :
    1 ≤ ∑ i, separation p N i v + ∑ c, armProbability N c v := by
  simp only [separation, measureReal_arcInterface hp hN, armProbability]
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div, le_div_iff₀ (configurationCount_pos N),
    one_mul, ← card_pointSource hN hv]
  exact_mod_cast le_sum_card_separated hN hv hv'

/-- If a face is separated from the arc but its neighbour is not, then the neighbour lies on the
strand. -/
theorem separated_nbr_iff {η : ZMod 3 → Face → ZMod 2} (hv : v ∈ triangleFaces N) :
    Separated N i (v.nbr k) η ∧ ¬ Separated N i v η ↔
      Separated N i (v.nbr k) η ∧ v ∈ strand η (gate N (i + 1)) := by
  refine and_congr_right fun h ↦ ⟨fun h' ↦ ?_, fun h' h'' ↦ h''.right_mem h'⟩
  by_contra hvK
  refine h' (h.trans ?_)
  exact (DualJoined.of_nbr (.inl hv) hvK h.right_mem).symm

/-- **Smirnov's identity.** Let the neighbours of `v` belong to the triangle. The probability that
`v.nbr k` is separated from the arc `i` and `v` is not depends only on `k - i` and `v`. -/
theorem measureReal_separated_sdiff (hp : (p : ℝ) = 1 / 2) (hN : 0 < N)
    (hv : v ∈ triangleFaces N) (hv' : ∀ j, v.nbr j ∈ triangleFaces N) (i k : ZMod 3) :
    setBer(Set.univ, p).real {ω | Separated N i (v.nbr k) (arcInterface N i ω) ∧
      ¬ Separated N i v (arcInterface N i ω)} = armProbability N (k - i) v := by
  simp only [separated_nbr_iff hv]
  rw [measureReal_arcInterface hp hN i fun η ↦ Separated N i (v.nbr k) η ∧
    v ∈ strand η (gate N (i + 1)), card_separated_sdiff hN hv hv', armProbability]

theorem edgeSeparation_eq (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (hv : v ∈ triangleFaces N)
    (hv' : ∀ j, v.nbr j ∈ triangleFaces N) (i k : ZMod 3) :
    edgeSeparation p N i k v = separation p N i v + armProbability N (k - i) v := by
  have h := measureReal_union (μ := setBer(Set.univ, p))
    (s₁ := {ω | Separated N i v (arcInterface N i ω)})
    (s₂ := {ω | Separated N i (v.nbr k) (arcInterface N i ω) ∧
      ¬ Separated N i v (arcInterface N i ω)}) (Set.disjoint_left.2 fun ω h h' ↦ h'.2 h)
    (measurableSet_arcInterface N i fun η ↦ Separated N i (v.nbr k) η ∧ ¬ Separated N i v η)
  rw [← measureReal_separated_sdiff hp hN hv hv', edgeSeparation, separation, ← h]
  refine congrArg _ (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  tauto

theorem edgeSeparation_nbr (p : I) (N : ℤ) (i k : ZMod 3) (v : Face) :
    edgeSeparation p N i k (v.nbr k) = edgeSeparation p N i k v := by
  simp only [edgeSeparation, nbr_nbr, or_comm]

/-! ## Discrete holomorphicity -/

/-- The combination of the three separation probabilities at an edge. -/
noncomputable def edgeObservable (p : I) (N : ℤ) (k : ZMod 3) (v : Face) : ℂ :=
  ∑ i, cubeRootPow i * edgeSeparation p N i k v

theorem edgeObservable_nbr (p : I) (N : ℤ) (k : ZMod 3) (v : Face) :
    edgeObservable p N k (v.nbr k) = edgeObservable p N k v := by
  simp only [edgeObservable, edgeSeparation_nbr]

/-- The discrete contour integral of the observable around a face is zero, if the neighbours of the
face belong to the triangle. -/
theorem sum_edgeObservable_eq_zero (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) (hv : v ∈ triangleFaces N)
    (hv' : ∀ j, v.nbr j ∈ triangleFaces N) :
    ∑ k, cubeRootPow k * edgeObservable p N k v = 0 := by
  have h₁ : (0 - 1 : ZMod 3) = 2 := rfl
  have h₂ : (0 - 2 : ZMod 3) = 1 := rfl
  have h₃ : (1 - 2 : ZMod 3) = 2 := rfl
  have h₄ : (2 - 1 : ZMod 3) = 1 := rfl
  have h₅ : (0 + 1 : ZMod 3) = 1 := rfl
  have h₆ : (0 + 2 : ZMod 3) = 2 := rfl
  simp only [edgeObservable, edgeSeparation_eq hp hN hv hv', sum_zmod_three _ 0, h₅, h₆, h₁, h₂, h₃,
    h₄, sub_self, sub_zero, cubeRootPow_zero, cubeRootPow_one, cubeRootPow_two]
  push_cast
  linear_combination (separation p N 0 v + cubeRoot * separation p N 1 v +
    cubeRoot ^ 2 * separation p N 2 v + (1 - cubeRoot + cubeRoot ^ 2) * armProbability N 0 v +
    cubeRoot * armProbability N 1 v + cubeRoot * armProbability N 2 v : ℂ) * one_add_cubeRoot

/-- The discrete contour integral of the observable is zero along a parallelogram in the triangle
which does not meet the sides `b = 0` and `a = N`. -/
theorem sum_edgeObservable_parallelogram (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) {a b : ℤ} {m l : ℕ}
    (hb : 0 < b) (hba : b + l ≤ a) (ha : a + m < N) :
    ∑ i ∈ Finset.range m, edgeObservable p N 0 ⟨a + i, b, true⟩ -
        ∑ i ∈ Finset.range m, edgeObservable p N 0 ⟨a + i, b + l, true⟩ +
      cubeRoot * (∑ j ∈ Finset.range l, edgeObservable p N 1 ⟨a - 1 + m, b + j, true⟩ -
        ∑ j ∈ Finset.range l, edgeObservable p N 1 ⟨a - 1, b + j, true⟩) = 0 := by
  -- The two faces with the same coordinates.
  have key {i j : ℕ} (hi : i < m) (hj : j < l) :
      edgeObservable p N 0 ⟨a + i, b + j, true⟩ -
          edgeObservable p N 0 ⟨a + i, b + (j + 1 : ℕ), true⟩ +
        cubeRoot * (edgeObservable p N 1 ⟨a - 1 + (i + 1 : ℕ), b + j, true⟩ -
          edgeObservable p N 1 ⟨a - 1 + i, b + j, true⟩) = 0 := by
    have h₁ := sum_edgeObservable_eq_zero (v := ⟨a + i, b + j, true⟩) hp hN
      (mem_up.2 (by omega)) fun k ↦ by
        obtain rfl | rfl | rfl := zmod_three_eq k <;> simp [mem_down] <;> omega
    have h₂ := sum_edgeObservable_eq_zero (v := ⟨a + i, b + j, false⟩) hp hN
      (mem_down.2 (by omega)) fun k ↦ nbr_mem_of_down (mem_down.2 (by omega)) k
    have h₃ : (0 + 1 : ZMod 3) = 1 := rfl
    have h₄ : (0 + 2 : ZMod 3) = 2 := rfl
    rw [sum_zmod_three _ 0, h₃, h₄, cubeRootPow_zero, cubeRootPow_one, cubeRootPow_two] at h₁ h₂
    rw [← edgeObservable_nbr p N 0 ⟨a + i, b + j, false⟩,
      ← edgeObservable_nbr p N 1 ⟨a + i, b + j, false⟩,
      ← edgeObservable_nbr p N 2 ⟨a + i, b + j, false⟩, nbr_down_zero, nbr_down_one,
      nbr_down_two] at h₂
    have h₅ : b + (j + 1 : ℕ) = b + j + 1 := by push_cast; ring
    have h₆ : a - 1 + (i + 1 : ℕ) = a + i := by push_cast; ring
    have h₇ : a - 1 + (i : ℤ) = a + i - 1 := by ring
    rw [h₅, h₆, h₇]
    linear_combination h₁ - h₂
  have h := Finset.sum_eq_zero fun i (hi : i ∈ Finset.range m) ↦
    Finset.sum_eq_zero fun j (hj : j ∈ Finset.range l) ↦
      key (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)
  have h₁ (i : ℕ) := Finset.sum_range_sub' (fun j : ℕ ↦ edgeObservable p N 0 ⟨a + i, b + j, true⟩) l
  have h₂ (j : ℕ) :=
    Finset.sum_range_sub (fun i : ℕ ↦ edgeObservable p N 1 ⟨a - 1 + i, b + j, true⟩) m
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁] at h
  rw [Finset.sum_comm] at h
  simp only [h₂, Finset.sum_sub_distrib, Nat.cast_zero, add_zero] at h
  exact h

end TruthMines.Core.Probability.StatMech.TriangularLattice
