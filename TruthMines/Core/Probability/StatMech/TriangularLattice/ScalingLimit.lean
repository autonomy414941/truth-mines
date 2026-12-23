module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.ContourIntegral
public import TruthMines.Core.Probability.StatMech.TriangularLattice.Regularity

/-!
# The scaling limit of the separation probabilities

By equicontinuity, the separation probabilities in the triangle of size `N` have a continuous limit
along every ultrafilter (`exists_limit`). The discrete contour relation shows that the combination
of the three limits with the weights `cubeRoot ^ i` satisfies the parallelogram law, so it is
holomorphic, and hence the limits are the barycentric coordinates (`tendsto_separation`). This is
Smirnov's theorem.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Face Filter Topology

variable {p : I} {N : ℕ} {f g : Face} {x y x' y' C δ : ℝ} {i k : ZMod 3}

/-! ## Faces near a point -/

theorem coord_of_mem {N : ℤ} (hf : f ∈ triangleFaces N) : 0 ≤ f.b ∧ f.b ≤ f.a ∧ f.a < N := by
  obtain ⟨a, b, _ | _⟩ := f
  · have := mem_down.1 hf
    simp only
    omega
  · exact mem_up.1 hf

/-- The face of the triangle of size `N` near the point with the coordinates `N x` and `N y`. -/
noncomputable def baseFace (N : ℕ) (x y : ℝ) : Face :=
  ⟨max 0 (min ⌊N * x⌋ (N - 1)), max 0 (min ⌊N * y⌋ (max 0 (min ⌊N * x⌋ (N - 1)))), true⟩

theorem baseFace_mem (hN : 0 < N) (x y : ℝ) : baseFace N x y ∈ triangleFaces N := by
  rw [baseFace, mem_up]
  omega

theorem abs_floor_sub_floor_le {u v : ℝ} (h : |u - v| ≤ C) : |⌊u⌋ - ⌊v⌋| ≤ ⌊C + 1⌋ := by
  rw [Int.le_floor, Int.cast_abs, Int.cast_sub]
  have h₁ := Int.floor_le u
  have h₂ := Int.lt_floor_add_one u
  have h₃ := Int.floor_le v
  have h₄ := Int.lt_floor_add_one v
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem cast_abs_le {n : ℤ} (h : |n| ≤ ⌊C + 1⌋) : |(n : ℝ)| ≤ C + 1 := by
  rw [Int.le_floor, Int.cast_abs] at h
  exact h

theorem baseFace_sub_le (h₁ : |N * x - N * x'| ≤ C) (h₂ : |N * y - N * y'| ≤ C) :
    |((baseFace N x y).a - (baseFace N x' y').a : ℝ)| ≤ C + 1 ∧
      |((baseFace N x y).b - (baseFace N x' y').b : ℝ)| ≤ C + 1 := by
  have h₃ := abs_floor_sub_floor_le h₁
  have h₄ := abs_floor_sub_floor_le h₂
  rw [← Int.cast_sub, ← Int.cast_sub]
  constructor <;> refine cast_abs_le ?_ <;> rw [abs_le] at h₃ h₄ ⊢ <;> simp only [baseFace] <;>
    omega

theorem sub_baseFace_le (hf : f ∈ triangleFaces N) (h₁ : |f.a - N * x| ≤ C)
    (h₂ : |f.b - N * y| ≤ C) :
    |(f.a - (baseFace N x y).a : ℝ)| ≤ C + 1 ∧ |(f.b - (baseFace N x y).b : ℝ)| ≤ C + 1 := by
  have h₃ := abs_floor_sub_floor_le h₁
  have h₄ := abs_floor_sub_floor_le h₂
  rw [Int.floor_intCast] at h₃ h₄
  rw [← Int.cast_sub, ← Int.cast_sub]
  have h₅ := coord_of_mem hf
  constructor <;> refine cast_abs_le ?_ <;> rw [abs_le] at h₃ h₄ ⊢ <;> simp only [baseFace] <;>
    omega

/-! ## The limit along an ultrafilter -/

/-- Equicontinuity in terms of the rescaled distance. -/
theorem exists_delta (hp : (p : ℝ) = 1 / 2) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ N : ℕ in atTop,
    ∀ i, ∀ f ∈ triangleFaces N, ∀ g ∈ triangleFaces N, |(f.a - g.a : ℝ)| ≤ N * δ + 10 →
      |(f.b - g.b : ℝ)| ≤ N * δ + 10 → |separation p N i f - separation p N i g| ≤ ε := by
  obtain ⟨M, hM, h⟩ := exists_separation_sub_le hε
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine ⟨1 / (2 * M), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (22 * M).toNat] with N hN i f hf g hg ha hb
  have hN : (22 * M : ℝ) ≤ N := by
    have : 22 * M ≤ N := by omega
    exact_mod_cast this
  have hr : (N * (1 / (2 * M)) + 10 : ℝ) ≤ (⌈(N * (1 / (2 * M)) + 10 : ℝ)⌉ : ℤ) := Int.le_ceil _
  have hr' := (Int.ceil_lt_add_one (N * (1 / (2 * M)) + 10 : ℝ)).le
  set r : ℤ := ⌈(N * (1 / (2 * M)) + 10 : ℝ)⌉
  have hr₀ : 0 < r := by
    have : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this
  refine h p hp N r hr₀ ?_ i f hf g hg ?_ ?_
  · have : (M * r : ℝ) ≤ N := by
      calc (M * r : ℝ) ≤ M * (N * (1 / (2 * M)) + 10 + 1) := by gcongr
        _ = N / 2 + 11 * M := by field_simp; ring
        _ ≤ N := by linarith
    exact_mod_cast this
  · have := ha.trans hr
    exact_mod_cast this
  · have := hb.trans hr
    exact_mod_cast this

/-- Along an ultrafilter the separation probabilities have a continuous limit, and the convergence
is uniform. -/
theorem exists_limit (hp : (p : ℝ) = 1 / 2) (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ g : ZMod 3 → ℝ → ℝ → ℝ, (∀ i, Continuous (Function.uncurry (g i))) ∧
      ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, ∀ i, ∀ f ∈ triangleFaces N, ∀ x y : ℝ, |f.a - N * x| ≤ 4 →
        |f.b - N * y| ≤ 4 → |separation p N i f - g i x y| ≤ ε := by
  -- Pointwise limits exist by compactness.
  have hlim (i : ZMod 3) (x y : ℝ) :
      ∃ c, Tendsto (fun N : ℕ ↦ separation p N i (baseFace N x y)) 𝒰 (𝓝 c) := by
    have hmem : ∀ᶠ N : ℕ in 𝒰, separation p N i (baseFace N x y) ∈ Set.Icc (0 : ℝ) 1 :=
      .of_forall fun N ↦ ⟨separation_nonneg p N i _, separation_le_one p N i _⟩
    obtain ⟨c, -, hc⟩ := isCompact_Icc.ultrafilter_le_nhds
      (𝒰.map fun N : ℕ ↦ separation p N i (baseFace N x y)) (le_principal_iff.2 hmem)
    exact ⟨c, hc⟩
  choose g hg using hlim
  -- The limits are uniformly continuous.
  have hunif {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ i x y x' y', |x - x'| ≤ δ → |y - y'| ≤ δ →
      |g i x y - g i x' y'| ≤ ε := by
    obtain ⟨δ, hδ, h⟩ := exists_delta hp hε
    refine ⟨δ, hδ, fun i x y x' y' hx hy ↦ ?_⟩
    refine le_of_tendsto ((hg i x y).sub (hg i x' y')).abs ?_
    filter_upwards [h𝒰 h, h𝒰 (eventually_gt_atTop 0)] with N hN hN₀
    have hmul {u v : ℝ} (h : |u - v| ≤ δ) : |N * u - N * v| ≤ N * δ := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      gcongr
    have h₁ := baseFace_sub_le (hmul hx) (hmul hy)
    exact hN i _ (baseFace_mem hN₀ x y) _ (baseFace_mem hN₀ x' y') (h₁.1.trans (by linarith))
      (h₁.2.trans (by linarith))
  have hcont (i : ZMod 3) : Continuous (Function.uncurry (g i)) := by
    refine Metric.continuous_iff.2 fun ⟨x, y⟩ ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hunif (half_pos hε)
    refine ⟨δ, hδ, fun ⟨x', y'⟩ h' ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h'
    rw [Real.dist_eq]
    exact (h i x' y' x y h'.1.le h'.2.le).trans_lt (half_lt_self hε)
  refine ⟨g, hcont, fun ε hε ↦ ?_⟩
  -- A sequence of exceptions would have a limit point.
  by_contra hne
  have hne := Ultrafilter.eventually_not.2 hne
  push Not at hne
  have hne' : ∀ᶠ N : ℕ in 𝒰, ∃ q : ZMod 3 × Face × ℝ × ℝ, q.2.1 ∈ triangleFaces N ∧
      |q.2.1.a - N * q.2.2.1| ≤ 4 ∧ |q.2.1.b - N * q.2.2.2| ≤ 4 ∧
        ε < |separation p N q.1 q.2.1 - g q.1 q.2.2.1 q.2.2.2| :=
    hne.mono fun N ⟨i, f, hf, x, y, hx, hy, h⟩ ↦ ⟨⟨i, f, x, y⟩, hf, hx, hy, h⟩
  obtain ⟨q, hq⟩ := hne'.choice
  have hmem : ∀ᶠ N in 𝒰, (q N).2.2 ∈ Set.Icc (-4 : ℝ) 5 ×ˢ Set.Icc (-4 : ℝ) 5 := by
    filter_upwards [hq, h𝒰 (eventually_ge_atTop 1)] with N h hN
    obtain ⟨h₁, h₂, h₃, -⟩ := h
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h₄ : (0 : ℝ) ≤ (q N).2.1.b ∧ ((q N).2.1.b : ℝ) ≤ (q N).2.1.a ∧ ((q N).2.1.a : ℝ) < N := by
      exact_mod_cast coord_of_mem h₁
    rw [abs_le] at h₂ h₃
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra! h <;> nlinarith
  obtain ⟨⟨x, y⟩, -, hxy⟩ := (isCompact_Icc.prod isCompact_Icc).ultrafilter_le_nhds
    (𝒰.map fun N ↦ (q N).2.2) (le_principal_iff.2 hmem)
  have hxy : Tendsto (fun N ↦ (q N).2.2) 𝒰 (𝓝 (x, y)) := hxy
  obtain ⟨δ, hδ, hδ'⟩ := hunif (ε := ε / 3) (by positivity)
  obtain ⟨δ₁, hδ₁, hreg⟩ := exists_delta hp (ε := ε / 3) (by positivity)
  have hclose := Metric.tendsto_nhds.1 hxy (min δ δ₁) (lt_min hδ hδ₁)
  have hbase : ∀ᶠ N : ℕ in 𝒰, ∀ i, |separation p N i (baseFace N x y) - g i x y| < ε / 3 :=
    eventually_all.2 fun i ↦ by
      have := Metric.tendsto_nhds.1 (hg i x y) (ε / 3) (by positivity)
      simpa only [Real.dist_eq] using this
  obtain ⟨N, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, hN⟩ := (hq.and (hclose.and (hbase.and
    ((hreg.filter_mono h𝒰).and ((eventually_gt_atTop 0).filter_mono h𝒰))))).exists
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h₅
  have h₈ := hδ' (q N).1 _ _ x y (h₅.1.le.trans (min_le_left _ _)) (h₅.2.le.trans (min_le_left _ _))
  have hmul {u v : ℝ} (c : ℤ) (h : |u - v| < min δ δ₁) (hc : |c - N * u| ≤ 4) :
      |c - N * v| ≤ N * δ₁ + 4 := by
    have h₉ : |N * u - N * v| ≤ N * δ₁ := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      gcongr
      exact h.le.trans (min_le_right _ _)
    calc |c - N * v| = |(c - N * u) + (N * u - N * v)| := by ring_nf
      _ ≤ |c - N * u| + |N * u - N * v| := abs_add_le _ _
      _ ≤ N * δ₁ + 4 := by linarith
  have h₉ := sub_baseFace_le h₁ (hmul _ h₅.1 h₂) (hmul _ h₅.2 h₃)
  have h₁₀ := h₇ (q N).1 _ h₁ _ (baseFace_mem hN x y) (h₉.1.trans (by linarith))
    (h₉.2.trans (by linarith))
  have h₁₁ := (h₆ (q N).1).le
  rw [abs_le] at h₈ h₁₀ h₁₁
  rw [lt_abs] at h₄
  rcases h₄ with h₄ | h₄ <;> linarith

/-! ## Contour integrals -/

section Limit

variable {𝒰 : Ultrafilter ℕ} {g : ZMod 3 → ℝ → ℝ → ℝ}

/-- The observable at an edge converges to the combination of the limits. -/
theorem eventually_norm_edgeObservable_sub_le (hp : (p : ℝ) = 1 / 2) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hlim : ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, ∀ i, ∀ f ∈ triangleFaces N, ∀ x y : ℝ, |f.a - N * x| ≤ 4 →
      |f.b - N * y| ≤ 4 → |separation p N i f - g i x y| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in 𝒰, ∀ (k : ZMod 3) (a b : ℤ), 0 < b → b < a → a + 1 < N → ∀ x y : ℝ,
      |a - N * x| ≤ 4 → |b - N * y| ≤ 4 →
        ‖edgeObservable p N k ⟨a, b, true⟩ - ∑ i, cubeRootPow i * g i x y‖ ≤ ε := by
  obtain ⟨M, hM, harm⟩ := exists_armProbability_le (ε := ε / 6) (by positivity)
  filter_upwards [hlim (ε / 6) (by positivity), (eventually_ge_atTop M.toNat).filter_mono h𝒰]
    with N h hN k a b hb hba ha x y hx hy
  have hf : ⟨a, b, true⟩ ∈ triangleFaces N := mem_up.2 (by omega)
  have hf' (j : ZMod 3) : Face.nbr ⟨a, b, true⟩ j ∈ triangleFaces N := by
    obtain rfl | rfl | rfl := zmod_three_eq j <;> simp [mem_down] <;> omega
  rw [edgeObservable, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ ε / 3) fun i _ ↦ ?_).trans (le_of_eq ?_)
  · rw [← mul_sub, norm_mul, norm_cubeRootPow, one_mul, edgeSeparation_eq hp (by omega) hf hf',
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := h i _ hf x y hx hy
    have h₂ := harm N (by omega) (k - i) _ hf hf'
    have h₃ : 0 ≤ armProbability N (k - i) ⟨a, b, true⟩ :=
      div_nonneg (Nat.cast_nonneg _) (configurationCount_pos _).le
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith
  · rw [Finset.sum_const, Finset.card_univ, ZMod.card]
    simp
    ring

/-- The integral along a parallelogram with corners in the lattice is small. -/
theorem norm_lattice_contour_le (hp : (p : ℝ) = 1 / 2) {φ : ℝ → ℝ → ℂ}
    (hφx : ∀ t, Continuous fun x ↦ φ x t) (hφy : ∀ s, Continuous fun y ↦ φ s y) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ (k : ZMod 3) (a b : ℤ), 0 < b → b < a → a + 1 < N → ∀ x y : ℝ,
      |a - N * x| ≤ 4 → |b - N * y| ≤ 4 → ‖edgeObservable p N k ⟨a, b, true⟩ - φ x y‖ ≤ ε)
    {s s' t t' : ℝ} {a b : ℤ} {m l : ℕ}
    (hb : 0 < b) (hba : b + l + 1 ≤ a) (ha : a + m + 1 < N) (hs : |a - N * s| ≤ 1)
    (hs' : |(a + m - N * s' : ℝ)| ≤ 1) (ht : |b - N * t| ≤ 1) (ht' : |(b + l - N * t' : ℝ)| ≤ 1) :
    ‖(∫ x in (a / N : ℝ)..((a + m : ℝ) / N), φ x t) -
        (∫ x in (a / N : ℝ)..((a + m : ℝ) / N), φ x t') +
      cubeRoot * ((∫ y in (b / N : ℝ)..((b + l : ℝ) / N), φ s' y) -
        ∫ y in (b / N : ℝ)..((b + l : ℝ) / N), φ s y)‖ ≤ 4 * ε := by
  have hsum := sum_edgeObservable_parallelogram (N := N) (m := m) (l := l) hp (by omega) hb
    (by omega : _ ≤ a) (by omega)
  rw [abs_le] at hs hs' ht ht'
  refine norm_integral_contour_le (hφx t) (hφx t') (hφy s') (hφy s) (by omega) hε (by omega)
    (by omega) (fun i hi x hx hx' ↦ ?_) (fun i hi x hx hx' ↦ ?_) (fun i hi x hx hx' ↦ ?_)
    (fun i hi x hx hx' ↦ ?_) hsum
  · exact h 0 _ _ hb (by omega) (by omega) x t (by rw [abs_le]; push_cast; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith)
  · exact h 0 _ _ (by omega) (by omega) (by omega) x t'
      (by rw [abs_le]; push_cast; constructor <;> linarith)
      (by rw [abs_le]; push_cast; constructor <;> linarith)
  · exact h 1 _ _ (by omega) (by omega) (by omega) s' x
      (by rw [abs_le]; push_cast; constructor <;> linarith)
      (by rw [abs_le]; push_cast; constructor <;> linarith)
  · exact h 1 _ _ (by omega) (by omega) (by omega) s x
      (by rw [abs_le]; push_cast; constructor <;> linarith)
      (by rw [abs_le]; push_cast; constructor <;> linarith)

/-- A function which is a limit of the observable satisfies the parallelogram law. -/
theorem parallelogramLaw_of_eventually (hp : (p : ℝ) = 1 / 2) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    {φ : ℝ → ℝ → ℂ} (hφx : ∀ t, Continuous fun x ↦ φ x t) (hφy : ∀ s, Continuous fun y ↦ φ s y)
    (hobs : ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, ∀ (k : ZMod 3) (a b : ℤ), 0 < b → b < a → a + 1 < N → ∀ x y : ℝ,
      |a - N * x| ≤ 4 → |b - N * y| ≤ 4 → ‖edgeObservable p N k ⟨a, b, true⟩ - φ x y‖ ≤ ε) :
    ParallelogramLaw φ := by
  intro s s' t t' hs ht h₀ hts hs₁
  have hA (s : ℝ) : Tendsto (fun N : ℕ ↦ (⌊N * s⌋ / N : ℝ)) 𝒰 (𝓝 s) :=
    (tendsto_floor_div s).mono_left h𝒰
  have hJ := (((tendsto_intervalIntegral (hφx t) (hA s) (hA s')).sub
    (tendsto_intervalIntegral (hφx t') (hA s) (hA s'))).add
      (((tendsto_intervalIntegral (hφy s') (hA t) (hA t')).sub
        (tendsto_intervalIntegral (hφy s) (hA t) (hA t'))).const_mul cubeRoot)).norm
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  refine le_of_tendsto hJ ?_
  have hlarge (c : ℝ) (hc : 0 < c) : ∀ᶠ N : ℕ in 𝒰, 3 ≤ N * c :=
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hc).eventually_ge_atTop 3).filter_mono h𝒰
  filter_upwards [hobs (ε / 4) (by positivity), hlarge t h₀, hlarge (s - t') (by linarith),
    hlarge (1 - s') (by linarith)] with N hN h₁ h₂ h₃
  clear hA hJ hlarge hobs
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hfl (s : ℝ) : |⌊N * s⌋ - N * s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (N * s), Int.lt_floor_add_one (N * s)]
  have hfl' (s : ℝ) := abs_le.1 (hfl s)
  have hb : 0 < ⌊N * t⌋ := by
    have : (0 : ℝ) < ⌊N * t⌋ := by linarith [(hfl' t).1]
    exact_mod_cast this
  have hba : ⌊N * t'⌋ + 1 ≤ ⌊N * s⌋ := by
    have : (⌊N * t'⌋ + 1 : ℝ) ≤ ⌊N * s⌋ := by linarith [(hfl' t').2, (hfl' s).1]
    exact_mod_cast this
  have ha : ⌊N * s'⌋ + 1 < N := by
    have : (⌊N * s'⌋ + 1 : ℝ) < N := by linarith [(hfl' s').2]
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.le.dest (Int.floor_mono (mul_le_mul_of_nonneg_left hs hN'))
  obtain ⟨l, hl⟩ := Int.le.dest (Int.floor_mono (mul_le_mul_of_nonneg_left ht hN'))
  have hm' : (⌊N * s'⌋ : ℝ) = ⌊N * s⌋ + m := by exact_mod_cast hm.symm
  have hl' : (⌊N * t'⌋ : ℝ) = ⌊N * t⌋ + l := by exact_mod_cast hl.symm
  have h₄ := hfl s'
  have h₅ := hfl t'
  rw [hm'] at h₄ ⊢
  rw [hl'] at h₅ ⊢
  refine (norm_lattice_contour_le hp hφx hφy (ε := ε / 4) (by positivity) hN hb (by omega)
    (by omega) (hfl s) h₄ (hfl t) h₅).trans (by linarith)

/-- The three limits have sum `1`. -/
theorem sum_limit_eq_one (hp : (p : ℝ) = 1 / 2) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hlim : ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, ∀ i, ∀ f ∈ triangleFaces N, ∀ x y : ℝ, |f.a - N * x| ≤ 4 →
      |f.b - N * y| ≤ 4 → |separation p N i f - g i x y| ≤ ε) (hy : 0 ≤ y) (hxy : y ≤ x)
    (hx : x ≤ 1) : ∑ i, g i x y = 1 := by
  refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨M, hM, harm⟩ := exists_armProbability_le (ε := ε / 6) (by positivity)
  obtain ⟨N, h, hNM, hN⟩ := ((hlim (ε / 6) (by positivity)).and
    (((eventually_ge_atTop M.toNat).filter_mono h𝒰).and
      ((eventually_ge_atTop 5).filter_mono h𝒰))).exists
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hfl (s : ℝ) : |⌊N * s⌋ - N * s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (N * s), Int.lt_floor_add_one (N * s)]
  -- An interior face near the point.
  have h₁ : 0 ≤ ⌊N * y⌋ := Int.floor_nonneg.2 (mul_nonneg hN' hy)
  have h₂ : ⌊N * y⌋ ≤ ⌊N * x⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left hxy hN')
  have h₃ : ⌊N * x⌋ ≤ N := by
    have := Int.floor_mono (mul_le_mul_of_nonneg_left hx hN')
    simpa using this
  obtain ⟨a, b, hb, hba, haN, ha', hb'⟩ : ∃ a b : ℤ, 0 < b ∧ b < a ∧ a + 1 < N ∧
      |a - ⌊N * x⌋| ≤ 3 ∧ |b - ⌊N * y⌋| ≤ 3 :=
    ⟨max (max 1 (min ⌊N * y⌋ (N - 3)) + 1) (min ⌊N * x⌋ (N - 2)), max 1 (min ⌊N * y⌋ (N - 3)),
      by omega, by omega, by omega, by rw [abs_le]; omega, by rw [abs_le]; omega⟩
  have hclose {n : ℤ} {s : ℝ} (h : |n - ⌊N * s⌋| ≤ 3) : |n - N * s| ≤ 4 := by
    have h₄ : |(n - ⌊N * s⌋ : ℝ)| ≤ 3 := by exact_mod_cast h
    have h₅ := abs_le.1 (hfl s)
    rw [abs_le] at h₄ ⊢
    constructor <;> linarith
  have hf : ⟨a, b, true⟩ ∈ triangleFaces N := mem_up.2 (by omega)
  have hf' (j : ZMod 3) : Face.nbr ⟨a, b, true⟩ j ∈ triangleFaces N := by
    obtain rfl | rfl | rfl := zmod_three_eq j <;> simp [mem_down] <;> omega
  have h₄ := sum_separation_le_one hp (by omega) hf
  have h₅ := one_le_sum_separation hp (by omega) hf hf'
  have h₈ : |∑ i, g i x y - ∑ i, separation p N i ⟨a, b, true⟩| ≤ ε / 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      (abs_sub_comm _ _).trans_le (h i _ hf x y (hclose ha') (hclose hb'))).trans (le_of_eq ?_))
    simp [ZMod.card]
    ring
  have h₉ : ∑ c, armProbability N c ⟨a, b, true⟩ ≤ ε / 2 := by
    refine (Finset.sum_le_sum fun c _ ↦ harm N (by omega) c _ hf hf').trans (le_of_eq ?_)
    simp [ZMod.card]
    ring
  rw [abs_le] at h₈ ⊢
  constructor <;> linarith

/-- The limit `i` vanishes at a point which is a limit of vertices on the arc `i`. -/
theorem limit_eq_zero (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hlim : ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, ∀ i, ∀ f ∈ triangleFaces N, ∀ x y : ℝ, |f.a - N * x| ≤ 4 →
      |f.b - N * y| ≤ 4 → |separation p N i f - g i x y| ≤ ε)
    (h : ∀ N : ℕ, 0 < N → ∃ a b : ℤ, (0 ≤ b ∧ b ≤ a ∧ a < N) ∧
      (∃ k, Face.vert ⟨a, b, true⟩ k ∈ arc N i) ∧ |a - N * x| ≤ 4 ∧ |b - N * y| ≤ 4) :
    g i x y = 0 := by
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨N, hN, hN₀⟩ := ((hlim ε hε).and ((eventually_gt_atTop 0).filter_mono h𝒰)).exists
  obtain ⟨a, b, hab, ⟨k, hk⟩, ha, hb⟩ := h N hN₀
  have := hN i _ (mem_up.2 hab) x y ha hb
  rwa [separation_eq_zero (by omega) (mem_up.2 hab) hk, zero_sub, abs_neg] at this

/-- **The limits are the barycentric coordinates.** -/
theorem limit_eq_barycentric (hp : (p : ℝ) = 1 / 2) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (hg : ∀ i, Continuous (Function.uncurry (g i)))
    (hlim : ∀ ε > 0, ∀ᶠ N : ℕ in 𝒰, ∀ i, ∀ f ∈ triangleFaces N, ∀ x y : ℝ, |f.a - N * x| ≤ 4 →
      |f.b - N * y| ≤ 4 → |separation p N i f - g i x y| ≤ ε)
    (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) (i : ZMod 3) : g i x y = barycentric x y i := by
  have hfl (N : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hN : 0 < N) :
      0 ≤ min ⌊N * s⌋ (N - 1) ∧ |((min ⌊N * s⌋ (N - 1) : ℤ) - N * s : ℝ)| ≤ 4 := by
    have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h₁ : 0 ≤ ⌊N * s⌋ := Int.floor_nonneg.2 (mul_nonneg hN' hs)
    have h₃ : ⌊N * s⌋ ≤ N := by
      have := Int.floor_mono (mul_le_mul_of_nonneg_left hs' hN')
      simpa using this
    refine ⟨by omega, ?_⟩
    have h₂ : |min ⌊N * s⌋ ((N : ℤ) - 1) - ⌊N * s⌋| ≤ 1 := by rw [abs_le]; omega
    have h₄ : |((min ⌊N * s⌋ ((N : ℤ) - 1) : ℤ) - ⌊N * s⌋ : ℝ)| ≤ 1 := by exact_mod_cast h₂
    rw [abs_le] at h₄ ⊢
    constructor <;> linarith [Int.floor_le (N * s), Int.lt_floor_add_one (N * s)]
  have hgc : Continuous (Function.uncurry fun x y ↦ ∑ i, cubeRootPow i * (g i x y : ℂ)) := by
    have (i : ZMod 3) : Continuous fun q : ℝ × ℝ ↦ g i q.1 q.2 := hg i
    simp only [Function.uncurry_def]
    fun_prop
  refine eq_barycentric hg (fun x y hy hxy hx ↦ sum_limit_eq_one hp h𝒰 hlim hy hxy hx)
    (fun y hy hy' ↦ limit_eq_zero h𝒰 hlim fun N hN ↦ ?_)
    (fun x hx hx' ↦ limit_eq_zero h𝒰 hlim fun N hN ↦ ?_)
    (fun x hx hx' ↦ limit_eq_zero h𝒰 hlim fun N hN ↦ ?_) ?_ hy hxy hx i
  · obtain ⟨h₁, h₂⟩ := hfl N hy hy' hN
    exact ⟨N - 1, min ⌊N * y⌋ (N - 1), by omega,
      ⟨2, by simp [mem_arc_zero]; omega⟩, by simp, h₂⟩
  · obtain ⟨h₁, h₂⟩ := hfl N hx hx' hN
    exact ⟨min ⌊N * x⌋ (N - 1), min ⌊N * x⌋ (N - 1), by omega,
      ⟨0, by simp [mem_arc_one]⟩, h₂, h₂⟩
  · obtain ⟨h₁, h₂⟩ := hfl N hx hx' hN
    exact ⟨min ⌊N * x⌋ (N - 1), 0, by omega, ⟨1, by simp [mem_arc_two]; omega⟩, h₂, by simp⟩
  · exact differentiableOn_of_parallelogram hgc (parallelogramLaw_of_eventually hp h𝒰
      (fun t ↦ hgc.comp (by fun_prop : Continuous fun x ↦ (x, t)))
      (fun s ↦ hgc.comp (by fun_prop : Continuous fun y ↦ (s, y)))
      fun ε hε ↦ eventually_norm_edgeObservable_sub_le hp h𝒰 hlim hε)

end Limit

/-- **Smirnov's theorem.** For site percolation at `p = 1 / 2` on the triangular lattice, the
separation probabilities in the equilateral triangle converge to the barycentric coordinates, if the
rescaled faces converge to a point of the closed triangle. -/
theorem tendsto_separation (hp : (p : ℝ) = 1 / 2) {f : ℕ → Face}
    (hf : ∀ᶠ N : ℕ in atTop, f N ∈ triangleFaces N)
    (hx : Tendsto (fun N : ℕ ↦ ((f N).a / N : ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun N : ℕ ↦ ((f N).b / N : ℝ)) atTop (𝓝 y)) (i : ZMod 3) :
    Tendsto (fun N : ℕ ↦ separation p N i (f N)) atTop (𝓝 (barycentric x y i)) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < N := eventually_gt_atTop 0
  have h₀ : 0 ≤ y := ge_of_tendsto hy (hf.mono fun N hN ↦ by
    have : (0 : ℝ) ≤ (f N).b := by exact_mod_cast (coord_of_mem hN).1
    positivity)
  have h₁ : y ≤ x := le_of_tendsto_of_tendsto hy hx (hf.mono fun N hN ↦ by
    have : ((f N).b : ℝ) ≤ (f N).a := by exact_mod_cast (coord_of_mem hN).2.1
    exact div_le_div_of_nonneg_right this (Nat.cast_nonneg N))
  have h₂ : x ≤ 1 := le_of_tendsto hx (hf.mono fun N hN ↦ by
    have : ((f N).a : ℝ) ≤ N := by exact_mod_cast (coord_of_mem hN).2.2.le
    exact div_le_one_of_le₀ this (Nat.cast_nonneg N))
  rw [tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  obtain ⟨g, hg, hlim⟩ := exists_limit hp 𝒰 h𝒰
  rw [← limit_eq_barycentric hp h𝒰 hg hlim h₀ h₁ h₂ i]
  have h₃ : Tendsto (fun N : ℕ ↦ g i ((f N).a / N) ((f N).b / N)) 𝒰 (𝓝 (g i x y)) :=
    ((hg i).tendsto (x, y)).comp ((hx.prodMk_nhds hy).mono_left h𝒰)
  refine (tendsto_iff_of_dist (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)).2 h₃
  filter_upwards [hlim (ε / 2) (by positivity), hf.filter_mono h𝒰, hpos.filter_mono h𝒰]
    with N hN hfN hN₀
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hN₀.ne'
  have h₄ (a : ℤ) : |a - N * (a / N : ℝ)| ≤ 4 := by
    rw [mul_div_cancel₀ _ hN₀]; simp
  have := hN i _ hfN _ _ (h₄ _) (h₄ _)
  rw [Real.dist_eq, sub_zero, Real.dist_eq, abs_abs]
  linarith

end TruthMines.Core.Probability.StatMech.TriangularLattice
