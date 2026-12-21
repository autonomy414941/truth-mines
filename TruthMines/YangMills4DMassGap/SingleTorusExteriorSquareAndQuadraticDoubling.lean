module

public import TruthMines.YangMills4DMassGap.SingleTorusClockShiftToronAndAbelianObstruction

/-!
# Exterior-Square Wedge-Kernel Quartic Trace Inequality, Spectrum-Free Quadratic Scale-Doubling Cascade Below `(1 / 2) log 2`, and Pythagorean Rank-1 / Haar-Variance Deflation

Unconditional machine-checked theorems advancing the single-torus partition-function ratio route
`a_N(2m; β) = singleTorusPartitionDefect N (2 * m) β`:

1. **Exterior-Square Wedge Kernel `𝒲_K` & Spectrum-Free Quartic Trace Inequality
   `2 (T₄² - T₈) ≤ (T₂² - T₄)²`**:
   - `exteriorSquareKernel`, `integral_exteriorSquareKernel_sq_eq`, &
     `kernelCompose_exteriorSquareKernel_eq`: defines the antisymmetrized wedge kernel
     `𝒲_K((x, y), (u, v)) = K(x, u) K(y, v) - K(x, v) K(y, u)` on `(S × S, μ ⊗ μ)`, proves the
     Lagrange / Binet–Cauchy `L²` identity `∫∫ 𝒲_K² = 2 (T₂² - T₄)` and exact convolution closure
     `𝒲_K ⋆ 𝒲_K = 2 𝒲_{K ⋆ K}` without any spectral or finite-dimensional hypothesis;
   - `symmetricKernel_two_mul_traceFour_sq_sub_traceEight_le`: applies
     `symmetricKernel_traceFour_le_traceTwo_sq` to `𝒲_K` on `(S × S, μ ⊗ μ)` to prove
     `2 * (T₄ ^ 2 - T₈) ≤ (T₂ ^ 2 - T₄) ^ 2` unconditionally.
2. **Spectrum-Free Quadratic Scale-Doubling Contraction Below the Critical `2`-State Degeneracy
   Barrier `(1 / 2) log 2 = 0.34657359` (`34.6x` Above `0.01`)**:
   - `symmetricKernel_partitionDefect_double_quadratic_le`: proves that whenever
     `d₁ = log T₂ - (1 / 2) log T₄ < (1 / 2) log 2`, the doubled-scale defect satisfies
     `d₂ = log T₄ - (1 / 2) log T₈ ≤ -(1 / 2) log(1 - (1 / 2) (exp(2 d₁) - 1)²)`;
   - `symmetricKernel_partitionDefect_double_le_seven_halves_sq` &
     `symmetricKernel_partitionDefect_double_le_three_mul_sq`: elementary calculus-free quadratic
     contraction `d₂ ≤ (7 / 2) d₁²` for all `d₁ ≤ 1 / 4` and `d₂ ≤ 3 d₁²` for all `d₁ ≤ 1 / 5`.
3. **Concrete 4D `SU(N)` Quadratic Temporal-Doubling Cascade (`20x–71x` Threshold Amplification)**:
   - `zeroFluxTemporalDefect_double_quadratic_le`, `zeroFluxTemporalDefect_double_le_three_mul_sq`,
     and `zeroFluxTemporalDefect_pow_two_mul_le`: proves `d^{(0)}(2^r m₀) ≤ (1 / 3) (3 d^{(0)}(m₀))^{2^r}`
     for all `r : ℕ` whenever `d^{(0)}(m₀) ≤ 1 / 5` (`= 0.20`, `20x` above `0.01`), driving
     `d^{(0)}(8 m₀) ≤ 2187 / 390625 < 0.0056` in `3` doublings and `< 10⁻⁴` in `4` doublings
     (separating confined `SU(N)` from deconfined `U(1)` / Georgi–Glashow where `N³`-fold electric-flux
     quasi-degeneracy sits at `(3 / 2) log N ≥ 1.0397 > (1 / 2) log 2`);
   - `singleTorusPartitionDefect_even_lt_one_hundredth_of_centerTwist_and_coarseZeroFluxDefect`:
     closes `a_N(16 m₀; β) < 1 / 100` from a coarse base-chord defect `d^{(0)}(m₀) ≤ 1 / 5 = 0.20`
     (or base-chord `χ²(m₀) ≤ 1 / 5 = 0.20`, `34x` looser than `0.0058`).
4. **Spectrum-Free Pythagorean Rank-1 Deflation & Haar Row-Variance Upper Bound**:
   - `symmetricKernel_partitionDefect_le_log_one_add_ortho_sq_div` &
     `zeroFluxTemporalDefect_le_log_one_add_rowVariance_div`: proves exact Pythagorean Hilbert–Schmidt
     deflation against any nonnegative unit test wavefunctional `ϕ ∈ L²(μ)` (`∫ ϕ² = 1`), and at
     `ϕ ≡ 1` bounds `zeroFluxTemporalDefect` directly by the normalized Haar row variance of
     `zeroFluxReducedLoopKernel` on the simply connected closed loop manifold `(SU(N))^{2(2b)³ + 1}`.
5. **Coupled Sector-I + Sector-II Quadratic Doubling Cascade (`Z^{twist} ≥ (3 / 4) Z` and
   `d^{(0)} ≤ 1 / 5` at Coarse Sub-Chord `m₀` Implies `a_N(16 m₀; β) < 1 / 100`)**:
   - `nonZeroFluxSliceKernel`, `partitionFunction_sub_zeroFluxPartitionFunction_four_le_sq`, &
     `centerFluxRelativeExcess_double_le`: proves in pure real `L²` algebra (zero complex characters)
     that `K^⊥_m = K_m - K^{(0)}_m` forms an orthogonal symmetric convolution semigroup
     `K^⊥_{2m} = K^⊥_m ⋆ K^⊥_m`, yielding `Z_N(4m) - Z_N^{(0)}(4m) ≤ (Z_N(2m) - Z_N^{(0)}(2m))²`
     and `η(4m) ≤ exp(2 d^{(0)}(2m)) * η(2m)²` (`η := Z_N / Z_N^{(0)} - 1`);
   - `singleTorusPartitionDefect_even_lt_one_hundredth_of_coarseTwistThreeQuarters_and_zeroFluxDefect`:
     relaxes **both** sectors by `20x–83x` simultaneously, proving `a_N(16 m₀; β) < 1 / 100`
     whenever `(3 / 4) Z_N ≤ Z_N^{twist = z}` and `d^{(0)}(m₀) ≤ 1 / 5` at the `8x` thinner
     sub-chord `m₀`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix


/-! ## Section 1: Exterior-Square Wedge Kernel `𝒲_K` & Spectrum-Free Quartic Trace Inequality `2 (T₄² - T₈) ≤ (T₂² - T₄)²` -/

/-- Antisymmetrized exterior-square wedge kernel
`𝒲_K((x, y), (u, v)) = K(x, u) K(y, v) - K(x, v) K(y, u)` on `(S × S) × (S × S)`. -/
def exteriorSquareKernel {S : Type*} (K : S → S → ℝ) (p q : S × S) : ℝ :=
  K p.1 q.1 * K p.2 q.2 - K p.1 q.2 * K p.2 q.1

theorem continuous_exteriorSquareKernel
    {S : Type*} [TopologicalSpace S]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K)) :
    Continuous (Function.uncurry (exteriorSquareKernel K)) := by
  have c_x : Continuous (fun r : (S × S) × (S × S) => r.1.1) := continuous_fst.comp continuous_fst
  have c_y : Continuous (fun r : (S × S) × (S × S) => r.1.2) := continuous_snd.comp continuous_fst
  have c_u : Continuous (fun r : (S × S) × (S × S) => r.2.1) := continuous_fst.comp continuous_snd
  have c_v : Continuous (fun r : (S × S) × (S × S) => r.2.2) := continuous_snd.comp continuous_snd
  exact (((hK_c.comp (c_x.prodMk c_u)).mul (hK_c.comp (c_y.prodMk c_v))).sub
    ((hK_c.comp (c_x.prodMk c_v)).mul (hK_c.comp (c_y.prodMk c_u)))).congr fun ⟨_, _⟩ => rfl

theorem exteriorSquareKernel_symm
    {S : Type*} {K : S → S → ℝ} (hK_symm : ∀ x y, K x y = K y x) (p q : S × S) :
    exteriorSquareKernel K p q = exteriorSquareKernel K q p := by
  unfold exteriorSquareKernel
  rw [hK_symm p.1 q.1, hK_symm p.2 q.2, hK_symm p.1 q.2, hK_symm p.2 q.1,
    mul_comm (K q.2 p.1) (K q.1 p.2)]

/-- **Lagrange / Binet–Cauchy `L²` Identity for `exteriorSquareKernel`**:
`∫∫ (𝒲_K(p, q))² d(μ ⊗ μ)(p) d(μ ⊗ μ)(q) = 2 (T₂² - T₄)`. -/
theorem integral_exteriorSquareKernel_sq_eq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    (hK_symm : ∀ x y, K x y = K y x) :
    (∫ p : S × S, ∫ q : S × S, (exteriorSquareKernel K p q) ^ 2
        ∂(μ.prod μ) ∂(μ.prod μ)) =
      2 * ((∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ) ^ 2 -
        ∫ u : S, ∫ v : S, (kernelCompose μ K K u v) ^ 2 ∂μ ∂μ) := by
  let μ2 := μ.prod μ
  set T₂ : ℝ := ∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ
  set T₄ : ℝ := ∫ u : S, ∫ v : S, (kernelCompose μ K K u v) ^ 2 ∂μ ∂μ
  have hc_x : Continuous (fun r : (S × S) × (S × S) => r.1.1) := continuous_fst.comp continuous_fst
  have hc_y : Continuous (fun r : (S × S) × (S × S) => r.1.2) := continuous_snd.comp continuous_fst
  have hc_u : Continuous (fun r : (S × S) × (S × S) => r.2.1) := continuous_fst.comp continuous_snd
  have hc_v : Continuous (fun r : (S × S) × (S × S) => r.2.2) := continuous_snd.comp continuous_snd
  have hA_c : ∀ p : S × S, Continuous (fun q : S × S => (K p.1 q.1) ^ 2 * (K p.2 q.2) ^ 2) :=
    fun p => (((hK_c.comp (continuous_const.prodMk continuous_fst)).pow 2).mul
      ((hK_c.comp (continuous_const.prodMk continuous_snd)).pow 2)).congr fun _ => rfl
  have hB_c : ∀ p : S × S, Continuous (fun q : S × S => (K p.1 q.2) ^ 2 * (K p.2 q.1) ^ 2) :=
    fun p => (((hK_c.comp (continuous_const.prodMk continuous_snd)).pow 2).mul
      ((hK_c.comp (continuous_const.prodMk continuous_fst)).pow 2)).congr fun _ => rfl
  have hC_c : ∀ p : S × S,
      Continuous (fun q : S × S => (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2)) :=
    fun p => (((hK_c.comp (continuous_const.prodMk continuous_fst)).mul
        (hK_c.comp (continuous_const.prodMk continuous_snd))).mul
      ((hK_c.comp (continuous_const.prodMk continuous_fst)).mul
        (hK_c.comp (continuous_const.prodMk continuous_snd)))).congr fun _ => rfl
  let d : S → ℝ := fun x => ∫ u : S, (K x u) ^ 2 ∂μ
  have hd_int : ∫ x : S, d x ∂μ = T₂ := rfl
  have hinner : ∀ p : S × S,
      (∫ q : S × S, (exteriorSquareKernel K p q) ^ 2 ∂μ2) =
        2 * (d p.1 * d p.2) -
          2 * ∫ q : S × S, (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2) ∂μ2 := by
    intro p
    have hpt : (fun q : S × S => (exteriorSquareKernel K p q) ^ 2) =
        fun q => ((K p.1 q.1) ^ 2 * (K p.2 q.2) ^ 2 + (K p.2 q.1) ^ 2 * (K p.1 q.2) ^ 2) -
          2 * ((K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2)) := by
      funext q; unfold exteriorSquareKernel; ring
    have hint1 : Integrable (fun q : S × S => (K p.1 q.1) ^ 2 * (K p.2 q.2) ^ 2) μ2 :=
      (hA_c p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun q : S × S => (K p.2 q.1) ^ 2 * (K p.1 q.2) ^ 2) μ2 :=
      ((hB_c p).congr fun q => mul_comm _ _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint3 : Integrable
        (fun q : S × S => (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2)) μ2 :=
      (hC_c p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hpt,
      integral_sub (f := fun q : S × S =>
          (K p.1 q.1) ^ 2 * (K p.2 q.2) ^ 2 + (K p.2 q.1) ^ 2 * (K p.1 q.2) ^ 2)
        (g := fun q : S × S => 2 * ((K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2)))
        (hint1.add hint2) (hint3.const_mul 2),
      integral_add hint1 hint2, integral_const_mul]
    have hi1 : (∫ q : S × S, (K p.1 q.1) ^ 2 * (K p.2 q.2) ^ 2 ∂μ2) = d p.1 * d p.2 :=
      MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
        (fun u => (K p.1 u) ^ 2) (fun v => (K p.2 v) ^ 2)
    have hi2 : (∫ q : S × S, (K p.2 q.1) ^ 2 * (K p.1 q.2) ^ 2 ∂μ2) = d p.2 * d p.1 :=
      MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
        (fun u => (K p.2 u) ^ 2) (fun v => (K p.1 v) ^ 2)
    rw [hi1, hi2]
    ring
  change (∫ p : S × S, ∫ q : S × S, (exteriorSquareKernel K p q) ^ 2 ∂μ2 ∂μ2) = _
  simp_rw [hinner]
  have hd_c : Continuous d := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x u : S => (K x u) ^ 2) ((hK_c.pow 2).congr fun ⟨_, _⟩ => rfl)
      (s := (Set.univ : Set S)) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc
  have hdd_int : Integrable (fun p : S × S => 2 * (d p.1 * d p.2)) μ2 :=
    (continuous_const.mul ((hd_c.comp continuous_fst).mul
      (hd_c.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC_unc : Continuous (fun r : (S × S) × (S × S) =>
      (K r.1.1 r.2.1 * K r.1.1 r.2.2) * (K r.1.2 r.2.1 * K r.1.2 r.2.2)) :=
    (((hK_c.comp (hc_x.prodMk hc_u)).mul (hK_c.comp (hc_x.prodMk hc_v))).mul
      ((hK_c.comp (hc_y.prodMk hc_u)).mul (hK_c.comp (hc_y.prodMk hc_v)))).congr
      fun ⟨_, _⟩ => rfl
  have hC_p_c : Continuous (fun p : S × S =>
      ∫ q : S × S, (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2) ∂μ2) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ2)
      (f := fun (p q : S × S) => (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2))
      hC_unc (s := (Set.univ : Set (S × S))) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc
  have hCp_int : Integrable (fun p : S × S =>
      2 * ∫ q : S × S, (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2) ∂μ2) μ2 :=
    (continuous_const.mul hC_p_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hdd_int hCp_int, integral_const_mul, integral_const_mul]
  have hT₂_sq : (∫ p : S × S, d p.1 * d p.2 ∂μ2) = T₂ ^ 2 := by
    rw [MeasureTheory.integral_prod_mul (μ := μ) (ν := μ) d d, hd_int, sq]
  have hT₄_eq : (∫ p : S × S, ∫ q : S × S,
      (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2) ∂μ2 ∂μ2) = T₄ := by
    rw [MeasureTheory.integral_integral_swap
      (hC_unc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hq_eq : ∀ q : S × S,
        (∫ p : S × S, (K p.1 q.1 * K p.1 q.2) * (K p.2 q.1 * K p.2 q.2) ∂μ2) =
          (kernelCompose μ K K q.1 q.2) ^ 2 := by
      intro q
      rw [MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
        (fun x => K x q.1 * K x q.2) (fun y => K y q.1 * K y q.2)]
      have hsym : (∫ x : S, K x q.1 * K x q.2 ∂μ) = kernelCompose μ K K q.1 q.2 := by
        unfold kernelCompose
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hK_symm x q.1]
      rw [hsym, sq]
    simp_rw [hq_eq]
    have hK₂_sq_c : Continuous (fun q : S × S => (kernelCompose μ K K q.1 q.2) ^ 2) :=
      (((continuous_kernelCompose μ hK_c hK_c).pow 2).congr fun ⟨_, _⟩ => rfl)
    exact MeasureTheory.integral_prod (μ := μ) (ν := μ)
      (fun q => (kernelCompose μ K K q.1 q.2) ^ 2)
      (hK₂_sq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hT₂_sq, hT₄_eq]
  ring

/-- **Exact Convolution Closure of `exteriorSquareKernel`**:
`(𝒲_K ⋆_{μ ⊗ μ} 𝒲_K)(p, r) = 2 * 𝒲_{K ⋆_μ K}(p, r)`. -/
theorem kernelCompose_exteriorSquareKernel_eq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    (p r : S × S) :
    kernelCompose (μ.prod μ) (exteriorSquareKernel K) (exteriorSquareKernel K) p r =
      2 * exteriorSquareKernel (kernelCompose μ K K) p r := by
  let μ2 := μ.prod μ
  unfold kernelCompose
  have hf1_c : Continuous (fun q : S × S => (K p.1 q.1 * K q.1 r.1) * (K p.2 q.2 * K q.2 r.2)) :=
    (((hK_c.comp (continuous_const.prodMk continuous_fst)).mul
        (hK_c.comp (continuous_fst.prodMk continuous_const))).mul
      ((hK_c.comp (continuous_const.prodMk continuous_snd)).mul
        (hK_c.comp (continuous_snd.prodMk continuous_const)))).congr fun _ => rfl
  have hf2_c : Continuous (fun q : S × S => (K p.1 q.1 * K q.1 r.2) * (K p.2 q.2 * K q.2 r.1)) :=
    (((hK_c.comp (continuous_const.prodMk continuous_fst)).mul
        (hK_c.comp (continuous_fst.prodMk continuous_const))).mul
      ((hK_c.comp (continuous_const.prodMk continuous_snd)).mul
        (hK_c.comp (continuous_snd.prodMk continuous_const)))).congr fun _ => rfl
  have hf3_c : Continuous (fun q : S × S => (K p.2 q.1 * K q.1 r.1) * (K p.1 q.2 * K q.2 r.2)) :=
    (((hK_c.comp (continuous_const.prodMk continuous_fst)).mul
        (hK_c.comp (continuous_fst.prodMk continuous_const))).mul
      ((hK_c.comp (continuous_const.prodMk continuous_snd)).mul
        (hK_c.comp (continuous_snd.prodMk continuous_const)))).congr fun _ => rfl
  have hf4_c : Continuous (fun q : S × S => (K p.2 q.1 * K q.1 r.2) * (K p.1 q.2 * K q.2 r.1)) :=
    (((hK_c.comp (continuous_const.prodMk continuous_fst)).mul
        (hK_c.comp (continuous_fst.prodMk continuous_const))).mul
      ((hK_c.comp (continuous_const.prodMk continuous_snd)).mul
        (hK_c.comp (continuous_snd.prodMk continuous_const)))).congr fun _ => rfl
  have hi1 : Integrable _ μ2 :=
    hf1_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable _ μ2 :=
    hf2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable _ μ2 :=
    hf3_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable _ μ2 :=
    hf4_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let f1 : S × S → ℝ := fun q => (K p.1 q.1 * K q.1 r.1) * (K p.2 q.2 * K q.2 r.2)
  let f2 : S × S → ℝ := fun q => (K p.1 q.1 * K q.1 r.2) * (K p.2 q.2 * K q.2 r.1)
  let f3 : S × S → ℝ := fun q => (K p.2 q.1 * K q.1 r.1) * (K p.1 q.2 * K q.2 r.2)
  let f4 : S × S → ℝ := fun q => (K p.2 q.1 * K q.1 r.2) * (K p.1 q.2 * K q.2 r.1)
  have hpt : (fun q : S × S => exteriorSquareKernel K p q * exteriorSquareKernel K q r) =
      fun q => ((f1 q - f2 q) - f3 q) + f4 q := by
    funext q; dsimp only [f1, f2, f3, f4]; unfold exteriorSquareKernel; ring
  change (∫ q : S × S, exteriorSquareKernel K p q * exteriorSquareKernel K q r ∂μ2) = _
  rw [hpt,
    integral_add (f := fun q => (f1 q - f2 q) - f3 q) (g := f4) ((hi1.sub hi2).sub hi3) hi4,
    integral_sub (f := fun q => f1 q - f2 q) (g := f3) (hi1.sub hi2) hi3,
    integral_sub (f := f1) (g := f2) hi1 hi2]
  dsimp only [f1, f2, f3, f4]
  rw [
    MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun u => K p.1 u * K u r.1) (fun v => K p.2 v * K v r.2),
    MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun u => K p.1 u * K u r.2) (fun v => K p.2 v * K v r.1),
    MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun u => K p.2 u * K u r.1) (fun v => K p.1 v * K v r.2),
    MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun u => K p.2 u * K u r.2) (fun v => K p.1 v * K v r.1)]
  unfold exteriorSquareKernel
  ring

/-- **Spectrum-Free Exterior-Square Quartic Trace Inequality**:
For any continuous symmetric kernel `K : S → S → ℝ` on a compact finite-measure space `(S, μ)`,
`2 * (T₄ ^ 2 - T₈) ≤ (T₂ ^ 2 - T₄) ^ 2`. -/
theorem symmetricKernel_two_mul_traceFour_sq_sub_traceEight_le
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_symm : ∀ x y, K x y = K y x) :
    let K₂ := kernelCompose μ K K
    let K₄ := kernelCompose μ K₂ K₂
    let T₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x, ∫ z, (K₂ x z) ^ 2 ∂μ ∂μ
    let T₈ := ∫ x, ∫ w, (K₄ x w) ^ 2 ∂μ ∂μ
    2 * (T₄ ^ 2 - T₈) ≤ (T₂ ^ 2 - T₄) ^ 2 := by
  intro K₂ K₄ T₂ T₄ T₈
  let μ2 := μ.prod μ
  have hK₂_c : Continuous (Function.uncurry K₂) := continuous_kernelCompose μ hK_c hK_c
  have hK₂_symm : ∀ x y, K₂ x y = K₂ y x := kernelCompose_symm μ hK_symm
  have hW_le := symmetricKernel_traceFour_le_traceTwo_sq μ2 (exteriorSquareKernel K)
    (continuous_exteriorSquareKernel hK_c) (exteriorSquareKernel_symm hK_symm)
  have hrhs : (∫ p : S × S, ∫ q : S × S, (exteriorSquareKernel K p q) ^ 2 ∂μ2 ∂μ2) =
      2 * (T₂ ^ 2 - T₄) :=
    integral_exteriorSquareKernel_sq_eq μ hK_c hK_symm
  have hlhs_conv : (∫ p : S × S, ∫ r : S × S,
      (kernelCompose μ2 (exteriorSquareKernel K) (exteriorSquareKernel K) p r) ^ 2 ∂μ2 ∂μ2) =
      4 * ∫ p : S × S, ∫ r : S × S, (exteriorSquareKernel K₂ p r) ^ 2 ∂μ2 ∂μ2 := by
    have hpt : ∀ p r : S × S,
        (kernelCompose μ2 (exteriorSquareKernel K) (exteriorSquareKernel K) p r) ^ 2 =
          4 * (exteriorSquareKernel K₂ p r) ^ 2 := fun p r => by
      rw [kernelCompose_exteriorSquareKernel_eq μ hK_c p r]
      ring
    simp_rw [hpt, integral_const_mul]
  have hlhs_K₂ : (∫ p : S × S, ∫ r : S × S, (exteriorSquareKernel K₂ p r) ^ 2 ∂μ2 ∂μ2) =
      2 * (T₄ ^ 2 - T₈) :=
    integral_exteriorSquareKernel_sq_eq μ hK₂_c hK₂_symm
  rw [hlhs_conv, hlhs_K₂, hrhs] at hW_le
  linarith


/-! ## Section 2: Spectrum-Free Quadratic Scale-Doubling Contraction Below `(1 / 2) log 2` -/

/-- **Exact Spectrum-Free Quadratic Scale-Doubling Contraction Below `(1 / 2) log 2`**:
Whenever `d₁ = log T₂ - (1 / 2) log T₄ < (1 / 2) log 2` (the sharp `2`-state degeneracy threshold
`0.34657359`), `d₂ = log T₄ - (1 / 2) log T₈ ≤ -(1 / 2) log(1 - (1 / 2) (exp(2 d₁) - 1)²)`. -/
theorem symmetricKernel_partitionDefect_double_quadratic_le
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x)
    (hd₁ : Real.log (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) -
      (1 / 2 : ℝ) * Real.log (∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ) <
        (1 / 2 : ℝ) * Real.log 2) :
    let K₂ := kernelCompose μ K K
    let K₄ := kernelCompose μ K₂ K₂
    let T₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x, ∫ z, (K₂ x z) ^ 2 ∂μ ∂μ
    let T₈ := ∫ x, ∫ w, (K₄ x w) ^ 2 ∂μ ∂μ
    let d₁ := Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄
    Real.log T₄ - (1 / 2 : ℝ) * Real.log T₈ ≤
      -(1 / 2 : ℝ) * Real.log (1 - (1 / 2 : ℝ) * (Real.exp (2 * d₁) - 1) ^ 2) := by
  intro K₂ K₄ T₂ T₄ T₈ d₁
  have hK₂_c : Continuous (Function.uncurry K₂) := continuous_kernelCompose μ hK_c hK_c
  have hK₂_pos : ∀ x y, 0 < K₂ x y := kernelCompose_pos μ hK_c hK_c hK_pos hK_pos
  have hK₄_c : Continuous (Function.uncurry K₄) := continuous_kernelCompose μ hK₂_c hK₂_c
  have hK₄_pos : ∀ x y, 0 < K₄ x y := kernelCompose_pos μ hK₂_c hK₂_c hK₂_pos hK₂_pos
  have hpos_int : ∀ {F : S → S → ℝ}, Continuous (Function.uncurry F) →
      (∀ x y, 0 < F x y) → 0 < ∫ x, ∫ y, (F x y) ^ 2 ∂μ ∂μ := by
    intro F hFc hFp
    let dF := squaredKernelDegree μ F
    have hdF_c : Continuous dF := continuous_squaredKernelDegree μ hFc
    have hdF_pos : ∀ x, 0 < dF x := squaredKernelDegree_pos μ hFc hFp
    obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hdF_c.continuousOn
    have hle : (∫ _x : S, dF xm ∂μ) ≤ ∫ x, dF x ∂μ :=
      integral_mono (integrable_const _)
        (hdF_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun x => hxm (Set.mem_univ x))
    have hc : (∫ _x : S, dF xm ∂μ) = dF xm := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (hdF_pos xm) (hc ▸ hle)
  have hT₂_pos : 0 < T₂ := hpos_int hK_c hK_pos
  have hT₄_pos : 0 < T₄ := hpos_int hK₂_c hK₂_pos
  have hT₈_pos : 0 < T₈ := hpos_int hK₄_c hK₄_pos
  have hd₁_nn : 0 ≤ d₁ :=
    symmetricKernel_partitionDefect_nonneg μ K hK_c hK_pos hK_symm
  have hexp_2d : Real.exp (2 * d₁) = T₂ ^ 2 / T₄ := by
    have hrew : 2 * d₁ = 2 * Real.log T₂ - Real.log T₄ := by dsimp only [d₁]; ring
    rw [hrew, Real.exp_sub, Real.exp_log hT₄_pos,
      show (2 : ℝ) * Real.log T₂ = Real.log (T₂ ^ 2) by
        rw [Real.log_pow, Nat.cast_ofNat],
      Real.exp_log (sq_pos_of_pos hT₂_pos)]
  have hexp_lt_two : Real.exp (2 * d₁) < 2 := by
    have h2 : 2 * d₁ < Real.log 2 := by dsimp only [d₁]; linarith
    calc Real.exp (2 * d₁) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr h2
      _ = 2 := Real.exp_log (by norm_num)
  have hexp_ge_one : 1 ≤ Real.exp (2 * d₁) := by
    rw [Real.one_le_exp_iff]; linarith
  have harg_pos : 0 < 1 - (1 / 2 : ℝ) * (Real.exp (2 * d₁) - 1) ^ 2 := by
    nlinarith
  have hquartic := symmetricKernel_two_mul_traceFour_sq_sub_traceEight_le μ K hK_c hK_symm
  dsimp only at hquartic
  have hratio : 1 - (1 / 2 : ℝ) * (Real.exp (2 * d₁) - 1) ^ 2 ≤ T₈ / T₄ ^ 2 := by
    rw [hexp_2d]
    have hT₄_ne : T₄ ≠ 0 := ne_of_gt hT₄_pos
    have hT₄2_pos : 0 < 2 * T₄ ^ 2 := by positivity
    rw [le_div_iff₀ (sq_pos_of_pos hT₄_pos)]
    have hsub : (1 - (1 / 2 : ℝ) * (T₂ ^ 2 / T₄ - 1) ^ 2) * T₄ ^ 2 =
        T₄ ^ 2 - (1 / 2 : ℝ) * (T₂ ^ 2 - T₄) ^ 2 := by
      field_simp [hT₄_ne]
    rw [hsub]
    linarith
  have hlog := Real.log_le_log harg_pos hratio
  rw [Real.log_div (ne_of_gt hT₈_pos) (ne_of_gt (sq_pos_of_pos hT₄_pos)),
    Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

private lemma neg_half_log_quad_le_three_mul_sq {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 5) :
    -(1 / 2 : ℝ) * Real.log (1 - (1 / 2 : ℝ) * (Real.exp (2 * d) - 1) ^ 2) ≤ 3 * d ^ 2 := by
  have h1md_pos : 0 < 1 - d := by linarith
  have h_exp_neg : 1 - d ≤ Real.exp (-d) := by
    have h := Real.add_one_le_exp (-d); linarith
  have h_sq_le : (1 - d) ^ 2 ≤ Real.exp (-2 * d) := by
    calc (1 - d) ^ 2 ≤ (Real.exp (-d)) ^ 2 := pow_le_pow_left₀ (le_of_lt h1md_pos) h_exp_neg 2
      _ = Real.exp (-d) * Real.exp (-d) := sq _
      _ = Real.exp (-2 * d) := by rw [← Real.exp_add]; congr 1; ring
  have h_exp_2d : Real.exp (2 * d) ≤ 1 / (1 - d) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1md_pos)]
    calc Real.exp (2 * d) * (1 - d) ^ 2
        ≤ Real.exp (2 * d) * Real.exp (-2 * d) :=
          mul_le_mul_of_nonneg_left h_sq_le (Real.exp_nonneg _)
      _ = Real.exp (2 * d + (-2 * d)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hexp_ge1 : 1 ≤ Real.exp (2 * d) := by rw [Real.one_le_exp_iff]; linarith
  have hdiff_le : Real.exp (2 * d) - 1 ≤ d * (2 - d) / (1 - d) ^ 2 := by
    have hrew : 1 / (1 - d) ^ 2 - 1 = d * (2 - d) / (1 - d) ^ 2 := by
      have hne : (1 - d) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos h1md_pos)
      field_simp [hne]; ring
    linarith
  have hsq_diff : (Real.exp (2 * d) - 1) ^ 2 ≤ (d * (2 - d)) ^ 2 / (1 - d) ^ 4 := by
    have h1 := pow_le_pow_left₀ (by linarith) hdiff_le 2
    rw [div_pow, ← pow_mul] at h1
    exact h1
  have hpoly_nn : 0 ≤ 6 * d ^ 4 - 24 * d ^ 3 + 47 * d ^ 2 - 44 * d + 8 := by
    have hfac : 6 * d ^ 4 - 24 * d ^ 3 + 47 * d ^ 2 - 44 * d + 8 =
        (1 - 5 * d) * (8 - 4 * d) + d ^ 2 * (27 - 24 * d) + 6 * d ^ 4 := by ring
    rw [hfac]
    have t1 : 0 ≤ (1 - 5 * d) * (8 - 4 * d) := mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ d ^ 2 * (27 - 24 * d) := mul_nonneg (sq_nonneg d) (by linarith)
    have t3 : 0 ≤ 6 * d ^ 4 := by positivity
    linarith
  have hrat_ge : 1 / (1 + 6 * d ^ 2) ≤ 1 - (1 / 2 : ℝ) * ((d * (2 - d)) ^ 2 / (1 - d) ^ 4) := by
    have hden1 : 0 < 1 + 6 * d ^ 2 := by positivity
    have hden2 : 0 < 2 * (1 - d) ^ 4 := by positivity
    have hrew : 1 - (1 / 2 : ℝ) * ((d * (2 - d)) ^ 2 / (1 - d) ^ 4) =
        (2 * (1 - d) ^ 4 - (d * (2 - d)) ^ 2) / (2 * (1 - d) ^ 4) := by
      have hne : (1 - d) ^ 4 ≠ 0 := ne_of_gt (pow_pos h1md_pos 4)
      field_simp [hne]
    rw [hrew, div_le_div_iff₀ hden1 hden2]
    have hp_id : (2 * (1 - d) ^ 4 - (d * (2 - d)) ^ 2) * (1 + 6 * d ^ 2) -
        1 * (2 * (1 - d) ^ 4) =
        d ^ 2 * (6 * d ^ 4 - 24 * d ^ 3 + 47 * d ^ 2 - 44 * d + 8) := by ring
    have hprod_nn : 0 ≤ d ^ 2 * (6 * d ^ 4 - 24 * d ^ 3 + 47 * d ^ 2 - 44 * d + 8) :=
      mul_nonneg (sq_nonneg d) hpoly_nn
    linarith
  have hexp_neg6 : Real.exp (-6 * d ^ 2) ≤ 1 / (1 + 6 * d ^ 2) := by
    have hpos : 0 < 1 + 6 * d ^ 2 := by positivity
    rw [le_div_iff₀ hpos]
    have h1 : 1 + 6 * d ^ 2 ≤ Real.exp (6 * d ^ 2) := by
      have h := Real.add_one_le_exp (6 * d ^ 2); linarith
    calc Real.exp (-6 * d ^ 2) * (1 + 6 * d ^ 2)
        ≤ Real.exp (-6 * d ^ 2) * Real.exp (6 * d ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Real.exp (-6 * d ^ 2 + 6 * d ^ 2) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  have hall : Real.exp (-6 * d ^ 2) ≤ 1 - (1 / 2 : ℝ) * (Real.exp (2 * d) - 1) ^ 2 :=
    le_trans hexp_neg6 (le_trans hrat_ge (by linarith))
  have hlog := Real.log_le_log (Real.exp_pos _) hall
  rw [Real.log_exp] at hlog
  linarith

/-- **Elementary Calculus-Free Quadratic Doubling Bound `d₂ ≤ 3 d₁²` for `d₁ ≤ 1 / 5`**:
For any continuous symmetric strictly positive kernel `K` with `d₁ ≤ 1 / 5` (`20x` above `0.01`),
`d₂ ≤ 3 * d₁ ^ 2`. -/
theorem symmetricKernel_partitionDefect_double_le_three_mul_sq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x)
    (hd₁ : Real.log (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) -
      (1 / 2 : ℝ) * Real.log (∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ) ≤ 1 / 5) :
    let K₂ := kernelCompose μ K K
    let K₄ := kernelCompose μ K₂ K₂
    let T₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x, ∫ z, (K₂ x z) ^ 2 ∂μ ∂μ
    let T₈ := ∫ x, ∫ w, (K₄ x w) ^ 2 ∂μ ∂μ
    let d₁ := Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄
    Real.log T₄ - (1 / 2 : ℝ) * Real.log T₈ ≤ 3 * d₁ ^ 2 := by
  intro K₂ K₄ T₂ T₄ T₈ d₁
  have hlog2_gt : (2 / 5 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (2 / 5 : ℝ) < 2 := by
      have h := Real.add_one_le_exp (-2 / 5 : ℝ)
      have hp : 0 < Real.exp (2 / 5 : ℝ) := Real.exp_pos _
      have hm := mul_le_mul_of_nonneg_left h (le_of_lt hp)
      rw [← Real.exp_add] at hm
      norm_num at hm
      linarith
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hd₁_lt : d₁ < (1 / 2 : ℝ) * Real.log 2 := by dsimp only [d₁]; linarith
  have hd₁_nn : 0 ≤ d₁ := symmetricKernel_partitionDefect_nonneg μ K hK_c hK_pos hK_symm
  exact le_trans
    (symmetricKernel_partitionDefect_double_quadratic_le μ K hK_c hK_pos hK_symm hd₁_lt)
    (neg_half_log_quad_le_three_mul_sq hd₁_nn hd₁)


/-! ## Section 3: Concrete 4D `SU(N)` Quadratic Temporal-Doubling Cascade (`20x` Defect Amplification) -/

/-- **Quadratic Temporal-Doubling Contraction in the 4D `SU(N)` Zero-Flux Glueball Sector**:
Whenever `zeroFluxTemporalDefect N b m β ≤ 1 / 5` (`= 0.20`),
`zeroFluxTemporalDefect N b (2 * m) β ≤ 3 * (zeroFluxTemporalDefect N b m β) ^ 2`. -/
theorem zeroFluxTemporalDefect_double_le_three_mul_sq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (hd : zeroFluxTemporalDefect N b m β ≤ 1 / 5) :
    zeroFluxTemporalDefect N b (2 * m) β ≤ 3 * (zeroFluxTemporalDefect N b m β) ^ 2 := by
  have hT₂ : (∫ w₀, ∫ w₁, (zeroFluxReducedLoopKernel N b m β w₀ w₁) ^ 2
      ∂(combLoopHaar N b) ∂(combLoopHaar N b)) = zeroFluxPartitionFunction N b m β :=
    (zeroFluxPartitionFunction_eq_integral_reducedLoopKernel_sq N b m β).symm
  have hT₄ : (∫ w₀, ∫ w₂,
      (kernelCompose (combLoopHaar N b)
        (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) w₀ w₂) ^ 2
      ∂(combLoopHaar N b) ∂(combLoopHaar N b)) = zeroFluxPartitionFunction N b (2 * m) β :=
    (zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq N b m β).symm
  have hT₈ : (∫ w₀, ∫ w₄,
      (kernelCompose (combLoopHaar N b)
        (kernelCompose (combLoopHaar N b)
          (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β))
        (kernelCompose (combLoopHaar N b)
          (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β)) w₀ w₄) ^ 2
      ∂(combLoopHaar N b) ∂(combLoopHaar N b)) =
      zeroFluxPartitionFunction N b (2 * (2 * m)) β := by
    rw [zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq N b (2 * m) β]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w₀ => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun w₄ => ?_)
    dsimp only
    have hker2 : zeroFluxReducedLoopKernel N b (2 * m) β =
        kernelCompose (combLoopHaar N b)
          (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) := by
      funext x y
      rw [Nat.two_mul m]
      exact zeroFluxReducedLoopKernel_add N b m m β x y
    rw [hker2]
  have hd_in : Real.log (∫ w₀, ∫ w₁, (zeroFluxReducedLoopKernel N b m β w₀ w₁) ^ 2
      ∂(combLoopHaar N b) ∂(combLoopHaar N b)) -
      (1 / 2 : ℝ) * Real.log (∫ w₀, ∫ w₂,
        (kernelCompose (combLoopHaar N b)
          (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) w₀ w₂) ^ 2
        ∂(combLoopHaar N b) ∂(combLoopHaar N b)) ≤ 1 / 5 := by
    rw [hT₂, hT₄]; exact hd
  have hquad := symmetricKernel_partitionDefect_double_le_three_mul_sq
    (combLoopHaar N b) (zeroFluxReducedLoopKernel N b m β)
    (continuous_zeroFluxReducedLoopKernel N b m β)
    (zeroFluxReducedLoopKernel_pos N b m β)
    (zeroFluxReducedLoopKernel_symm N b m β) hd_in
  dsimp only at hquad
  unfold zeroFluxTemporalDefect
  simpa only [hT₂, hT₄, hT₈] using hquad

/-- **Iterated `r`-Doubling Super-Exponential Cascade in the 4D `SU(N)` Zero-Flux Sector**:
Whenever `zeroFluxTemporalDefect N b m₀ β ≤ 1 / 5` (`= 0.20`), for every `r : ℕ`,
`zeroFluxTemporalDefect N b (2 ^ r * m₀) β ≤ (1 / 3) * (3 * zeroFluxTemporalDefect N b m₀ β) ^ (2 ^ r)`. -/
theorem zeroFluxTemporalDefect_pow_two_mul_le
    (N b m₀ : ℕ) [NeZero N] [NeZero b] [NeZero m₀] (β : ℝ)
    (hd₀ : zeroFluxTemporalDefect N b m₀ β ≤ 1 / 5) (r : ℕ) :
    zeroFluxTemporalDefect N b (2 ^ r * m₀) β ≤
      (1 / 3 : ℝ) * (3 * zeroFluxTemporalDefect N b m₀ β) ^ (2 ^ r) := by
  induction r with
  | zero =>
      simp only [pow_zero, one_mul, pow_one]
      linarith
  | succ r ih =>
      have hne_r : NeZero (2 ^ r * m₀) :=
        ⟨by have := NeZero.pos m₀; positivity⟩
      have hd₀_nn : 0 ≤ zeroFluxTemporalDefect N b m₀ β :=
        zeroFluxTemporalDefect_nonneg N b m₀ β
      have h3d_le : 3 * zeroFluxTemporalDefect N b m₀ β ≤ 3 / 5 := by linarith
      have hpow_le : (3 * zeroFluxTemporalDefect N b m₀ β) ^ (2 ^ r) ≤ (3 / 5 : ℝ) ^ (2 ^ r) :=
        pow_le_pow_left₀ (by linarith) h3d_le (2 ^ r)
      have h35_le : (3 / 5 : ℝ) ^ (2 ^ r) ≤ 3 / 5 := by
        have hpos_r : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        calc (3 / 5 : ℝ) ^ (2 ^ r) ≤ (3 / 5 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hpos_r
          _ = 3 / 5 := pow_one _
      have hdr_le : zeroFluxTemporalDefect N b (2 ^ r * m₀) β ≤ 1 / 5 := by
        calc zeroFluxTemporalDefect N b (2 ^ r * m₀) β
            ≤ (1 / 3 : ℝ) * (3 * zeroFluxTemporalDefect N b m₀ β) ^ (2 ^ r) := ih
          _ ≤ (1 / 3 : ℝ) * (3 / 5 : ℝ) := by linarith
          _ = 1 / 5 := by norm_num
      have hdr_nn : 0 ≤ zeroFluxTemporalDefect N b (2 ^ r * m₀) β :=
        @zeroFluxTemporalDefect_nonneg N b (2 ^ r * m₀) _ _ hne_r β
      have hstep := @zeroFluxTemporalDefect_double_le_three_mul_sq N b (2 ^ r * m₀) _ _ hne_r β hdr_le
      have hmul_eq : 2 ^ (r + 1) * m₀ = 2 * (2 ^ r * m₀) := by
        rw [pow_succ', Nat.mul_assoc]
      rw [hmul_eq]
      calc zeroFluxTemporalDefect N b (2 * (2 ^ r * m₀)) β
          ≤ 3 * (zeroFluxTemporalDefect N b (2 ^ r * m₀) β) ^ 2 := hstep
        _ ≤ 3 * ((1 / 3 : ℝ) * (3 * zeroFluxTemporalDefect N b m₀ β) ^ (2 ^ r)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdr_nn ih 2) (by norm_num)
        _ = (1 / 3 : ℝ) * (3 * zeroFluxTemporalDefect N b m₀ β) ^ (2 ^ (r + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_succ]
            ring

/-- **Amplified Coarse-to-Fine Master Criterion for `a_N(16 m₀; β) < 1 / 100` (`20x` Looser
Zero-Flux Threshold `0.20` Instead of `0.0058`)**:
If at `m = 8 m₀` (`L = 16 m₀`, spatial side `2b = 32 m₀`):
1. `'t Hooft` center-twisted partition functions satisfy `(249 / 250) Z_N ≤ Z_N^{twist = z}`, and
2. at the `8x` thinner coarse temporal sub-chord `m₀`, the zero-flux defect satisfies
   `zeroFluxTemporalDefect N (16 * m₀) m₀ β ≤ 1 / 5` (`= 0.20`, e.g. from `χ²(m₀) ≤ 1 / 5`),
then `3` quadratic doublings (`m₀ → 2 m₀ → 4 m₀ → 8 m₀`) drive `d^{(0)}(8 m₀) ≤ 2187 / 390625 < 0.0056`,
closing `singleTorusPartitionDefect N (16 * m₀) β < 1 / 100`. -/
theorem singleTorusPartitionDefect_even_lt_one_hundredth_of_centerTwist_and_coarseZeroFluxDefect
    (N m₀ : ℕ) [NeZero N] [NeZero m₀] (β : ℝ)
    (htwist : ∀ z : (Fin 3 → ZMod N),
      (249 / 250 : ℝ) * partitionFunction N (halfTorusDim (16 * m₀)) β ≤
        twistedKChordTwoPartitionFunction N (16 * m₀) (8 * m₀) β z)
    (hcoarse : zeroFluxTemporalDefect N (16 * m₀) m₀ β ≤ 1 / 5) :
    singleTorusPartitionDefect N (16 * m₀) β < 1 / 100 := by
  have h8 : NeZero (8 * m₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m₀)⟩
  have h16 : NeZero (16 * m₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m₀)⟩
  have hcasc := @zeroFluxTemporalDefect_pow_two_mul_le N (16 * m₀) m₀ _ h16 _ β hcoarse 3
  have hpow3 : 2 ^ 3 * m₀ = 8 * m₀ := by norm_num
  rw [hpow3] at hcasc
  have hd₀_nn : 0 ≤ zeroFluxTemporalDefect N (16 * m₀) m₀ β :=
    @zeroFluxTemporalDefect_nonneg N (16 * m₀) m₀ _ h16 _ β
  have hd8_le : zeroFluxTemporalDefect N (16 * m₀) (8 * m₀) β ≤ 2187 / 390625 := by
    have hp : (3 * zeroFluxTemporalDefect N (16 * m₀) m₀ β) ^ (2 ^ 3) ≤ (3 / 5 : ℝ) ^ 8 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 8
    calc zeroFluxTemporalDefect N (16 * m₀) (8 * m₀) β
        ≤ (1 / 3 : ℝ) * (3 * zeroFluxTemporalDefect N (16 * m₀) m₀ β) ^ (2 ^ 3) := hcasc
      _ ≤ (1 / 3 : ℝ) * (3 / 5 : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = 2187 / 390625 := by norm_num
  have h16_eq : 16 * m₀ = 2 * (8 * m₀) := by omega
  set Z₂ := partitionFunction N (halfTorusDim (16 * m₀)) β
  set W₂ := zeroFluxPartitionFunction N (16 * m₀) (8 * m₀) β
  have hZ₂_pos : 0 < Z₂ := partitionFunction_pos N (halfTorusDim (16 * m₀)) β
  have hW₂_pos : 0 < @zeroFluxPartitionFunction N (16 * m₀) (8 * m₀) _ h16 β :=
    @zeroFluxPartitionFunction_pos N (16 * m₀) (8 * m₀) _ h16 β
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hW₂_ge : (249 / 250 : ℝ) * Z₂ ≤ W₂ := by
    dsimp only [W₂, zeroFluxPartitionFunction]
    have hsum : (N : ℝ) ^ 3 * ((249 / 250 : ℝ) * Z₂) ≤
        ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (16 * m₀) (8 * m₀) β z := by
      calc (N : ℝ) ^ 3 * ((249 / 250 : ℝ) * Z₂)
          = ∑ _z : (Fin 3 → ZMod N), (249 / 250 : ℝ) * Z₂ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        _ ≤ ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (16 * m₀) (8 * m₀) β z :=
              Finset.sum_le_sum fun z _ => htwist z
    calc (249 / 250 : ℝ) * Z₂
        = ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) ^ 3 * ((249 / 250 : ℝ) * Z₂)) :=
          (inv_mul_cancel_left₀ (ne_of_gt hN_pos) _).symm
      _ ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ z, twistedKChordTwoPartitionFunction N (16 * m₀) (8 * m₀) β z :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hN_pos))
  have hratio_le : Z₂ / W₂ ≤ 250 / 249 := by
    rw [div_le_div_iff₀ hW₂_pos (by norm_num : (0 : ℝ) < 249)]
    linarith
  have hlog1 : Real.log (Z₂ / W₂) ≤ Real.log (250 / 249) :=
    Real.log_le_log (div_pos hZ₂_pos hW₂_pos) hratio_le
  have hlog1_rat : Real.log (250 / 249) ≤ 1 / 249 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 250 / 249)
    linarith
  have hdecomp : singleTorusPartitionDefect N (16 * m₀) β ≤
      Real.log (Z₂ / W₂) + zeroFluxTemporalDefect N (16 * m₀) (8 * m₀) β := by
    have hd := @singleTorusPartitionDefect_even_le_centerTwist_add_zeroFluxTemporalDefect
      N (8 * m₀) _ h8 β
    simpa only [← h16_eq] using hd
  have hnum : (1 / 249 : ℝ) + 2187 / 390625 < 1 / 100 := by norm_num
  linarith


/-! ## Section 4: Spectrum-Free Pythagorean Rank-1 Deflation & Haar Row-Variance Upper Bound -/

/-- Integral kernel application `(K ϕ)(x) = ∫ K(x, y) * ϕ(y) dμ(y)`. -/
noncomputable def kernelApply
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (K : S → S → ℝ) (ϕ : S → ℝ) (x : S) : ℝ :=
  ∫ y : S, K x y * ϕ y ∂μ

theorem continuous_kernelApply
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    {ϕ : S → ℝ} (hϕ_c : Continuous ϕ) :
    Continuous (kernelApply μ K ϕ) := by
  have hc := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun x y : S => K x y * ϕ y)
    (hK_c.mul (hϕ_c.comp continuous_snd))
    (s := (Set.univ : Set S)) isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc

/-- **Exact Pythagorean Hilbert–Schmidt Rank-1 Deflation Identity**:
For any continuous `K` and unit `L²(μ)` test wavefunctional `ϕ` (`∫ ϕ² = 1`),
`∫∫ K(x, y)² = ∫ ((K ϕ)(x))² + ∫∫ (K(x, y) - (K ϕ)(x) ϕ(y))²`. -/
theorem integral_kernel_sq_eq_add_ortho_sq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    {ϕ : S → ℝ} (hϕ_c : Continuous ϕ) (hϕ_norm : (∫ y : S, (ϕ y) ^ 2 ∂μ) = 1) :
    (∫ x : S, ∫ y : S, (K x y) ^ 2 ∂μ ∂μ) =
      (∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ) +
        ∫ x : S, ∫ y : S, (K x y - kernelApply μ K ϕ x * ϕ y) ^ 2 ∂μ ∂μ := by
  have hkϕ_c : Continuous (kernelApply μ K ϕ) := continuous_kernelApply μ hK_c hϕ_c
  have hinner : ∀ x : S,
      (∫ y : S, (K x y - kernelApply μ K ϕ x * ϕ y) ^ 2 ∂μ) =
        (∫ y : S, (K x y) ^ 2 ∂μ) - (kernelApply μ K ϕ x) ^ 2 := by
    intro x
    have hKx_c : Continuous (fun y : S => K x y) :=
      (hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
    have hi1 : Integrable (fun y : S => (K x y) ^ 2) μ :=
      (hKx_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y : S => 2 * kernelApply μ K ϕ x * (K x y * ϕ y)) μ :=
      (continuous_const.mul (hKx_c.mul hϕ_c)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun y : S => (kernelApply μ K ϕ x) ^ 2 * (ϕ y) ^ 2) μ :=
      (continuous_const.mul (hϕ_c.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun y : S => (K x y - kernelApply μ K ϕ x * ϕ y) ^ 2) =
        fun y => ((K x y) ^ 2 - 2 * kernelApply μ K ϕ x * (K x y * ϕ y)) +
          (kernelApply μ K ϕ x) ^ 2 * (ϕ y) ^ 2 := by
      funext y; ring
    rw [hpt,
      integral_add (f := fun y => (K x y) ^ 2 - 2 * kernelApply μ K ϕ x * (K x y * ϕ y))
        (g := fun y => (kernelApply μ K ϕ x) ^ 2 * (ϕ y) ^ 2)
        (hi1.sub hi2) hi3,
      integral_sub (f := fun y => (K x y) ^ 2)
        (g := fun y => 2 * kernelApply μ K ϕ x * (K x y * ϕ y)) hi1 hi2,
      integral_const_mul, integral_const_mul, hϕ_norm]
    change (∫ y : S, (K x y) ^ 2 ∂μ) -
      2 * kernelApply μ K ϕ x * kernelApply μ K ϕ x +
      (kernelApply μ K ϕ x) ^ 2 * 1 = _
    ring
  simp_rw [hinner]
  have hd_c : Continuous (squaredKernelDegree μ K) := continuous_squaredKernelDegree μ hK_c
  have hi_d : Integrable (squaredKernelDegree μ K) μ :=
    hd_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_kϕ : Integrable (fun x : S => (kernelApply μ K ϕ x) ^ 2) μ :=
    (hkϕ_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x : S, squaredKernelDegree μ K x ∂μ) =
    (∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ) +
      ∫ x : S, (squaredKernelDegree μ K x - (kernelApply μ K ϕ x) ^ 2) ∂μ
  rw [integral_sub hi_d hi_kϕ]
  ring

/-- **Spectrum-Free Variational Rank-1 Deflation Bound on `log T₂ - (1 / 2) log T₄`**:
For any continuous symmetric positive kernel `K` and any nonnegative unit `L²(μ)` test function `ϕ`
(`∀ x, 0 ≤ ϕ x`, `∫ ϕ² = 1`),
`log T₂ - (1 / 2) log T₄ ≤ log(1 + ∫∫ (K(x, y) - (K ϕ)(x) ϕ(y))² / ∫ ((K ϕ)(x))²)`. -/
theorem symmetricKernel_partitionDefect_le_log_one_add_ortho_sq_div
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x)
    {ϕ : S → ℝ} (hϕ_c : Continuous ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x)
    (hϕ_norm : (∫ x : S, (ϕ x) ^ 2 ∂μ) = 1) :
    let T₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ
    Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄ ≤
      Real.log (1 +
        (∫ x, ∫ y, (K x y - kernelApply μ K ϕ x * ϕ y) ^ 2 ∂μ ∂μ) /
          (∫ x, (kernelApply μ K ϕ x) ^ 2 ∂μ)) := by
  intro T₂ T₄
  let K₂ := kernelCompose μ K K
  have hK₂_c : Continuous (Function.uncurry K₂) := continuous_kernelCompose μ hK_c hK_c
  have hkϕ_c : Continuous (kernelApply μ K ϕ) := continuous_kernelApply μ hK_c hϕ_c
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hϕ_c.continuousOn
  have hϕ_int_pos : 0 < ∫ y : S, ϕ y ∂μ := by
    have hmax_pos : 0 < ϕ x_max := by
      by_contra hnot
      have hle0 : ϕ x_max ≤ 0 := le_of_not_gt hnot
      have hzero : ∀ y : S, (ϕ y) ^ 2 = 0 := fun y => by
        have hy_le : ϕ y ≤ ϕ x_max := hx_max (Set.mem_univ y)
        have hy_eq : ϕ y = 0 := le_antisymm (le_trans hy_le hle0) (hϕ_nn y)
        rw [hy_eq]; norm_num
      have hint0 : (∫ y : S, (ϕ y) ^ 2 ∂μ) = 0 := by simp [hzero]
      linarith
    have hpt_le : ∀ y : S, (ϕ y) ^ 2 ≤ ϕ x_max * ϕ y := fun y => by
      have hy_le : ϕ y ≤ ϕ x_max := hx_max (Set.mem_univ y)
      calc (ϕ y) ^ 2 = ϕ y * ϕ y := sq _
        _ ≤ ϕ x_max * ϕ y := mul_le_mul_of_nonneg_right hy_le (hϕ_nn y)
    have hint_le : (∫ y : S, (ϕ y) ^ 2 ∂μ) ≤ ∫ y : S, ϕ x_max * ϕ y ∂μ :=
      integral_mono
        ((hϕ_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul hϕ_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        hpt_le
    rw [hϕ_norm, integral_const_mul] at hint_le
    by_contra hnot
    have hnp : ∫ y : S, ϕ y ∂μ ≤ 0 := le_of_not_gt hnot
    have hnp_mul : ϕ x_max * ∫ y : S, ϕ y ∂μ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmax_pos) hnp
    linarith
  have hkϕ_pos : ∀ x : S, 0 < kernelApply μ K ϕ x := by
    intro x
    have hKx_c : Continuous (fun y : S => K x y) :=
      (hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
    obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hKx_c.continuousOn
    have hle : (∫ y : S, K x ym * ϕ y ∂μ) ≤ kernelApply μ K ϕ x :=
      integral_mono
        ((continuous_const.mul hϕ_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hKx_c.mul hϕ_c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun y => mul_le_mul_of_nonneg_right (hym (Set.mem_univ y)) (hϕ_nn y))
    rw [integral_const_mul] at hle
    exact lt_of_lt_of_le (mul_pos (hK_pos x ym) hϕ_int_pos) hle
  set Nϕ : ℝ := ∫ x : S, (kernelApply μ K ϕ x) ^ 2 ∂μ
  have hNϕ_pos : 0 < Nϕ := by
    obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) (hkϕ_c.pow 2).continuousOn
    have hle : (∫ _x : S, (kernelApply μ K ϕ xm) ^ 2 ∂μ) ≤ Nϕ :=
      integral_mono (integrable_const _)
        ((hkϕ_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun x => hxm (Set.mem_univ x))
    have hc : (∫ _x : S, (kernelApply μ K ϕ xm) ^ 2 ∂μ) = (kernelApply μ K ϕ xm) ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (sq_pos_of_pos (hkϕ_pos xm)) (hc ▸ hle)
  have hNϕ_eq : Nϕ = ∫ p : S × S, K₂ p.1 p.2 * (ϕ p.1 * ϕ p.2) ∂(μ.prod μ) := by
    have hunc : Continuous (fun r : S × (S × S) =>
        (K r.1 r.2.1 * K r.1 r.2.2) * (ϕ r.2.1 * ϕ r.2.2)) := by
      have c1 : Continuous (fun r : S × (S × S) => r.1) := continuous_fst
      have c2 : Continuous (fun r : S × (S × S) => r.2.1) := continuous_fst.comp continuous_snd
      have c3 : Continuous (fun r : S × (S × S) => r.2.2) := continuous_snd.comp continuous_snd
      exact (((hK_c.comp (c1.prodMk c2)).mul (hK_c.comp (c1.prodMk c3))).mul
        ((hϕ_c.comp c2).mul (hϕ_c.comp c3))).congr fun _ => rfl
    have hstep1 : Nϕ = ∫ x : S,
        (∫ p : S × S, (K x p.1 * K x p.2) * (ϕ p.1 * ϕ p.2) ∂(μ.prod μ)) ∂μ := by
      dsimp only [Nϕ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have hprod := MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
        (fun y => K x y * ϕ y) (fun z => K x z * ϕ z)
      unfold kernelApply
      rw [sq, ← hprod]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only; ring
    rw [hstep1, MeasureTheory.integral_integral_swap
      (hunc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [integral_mul_const]
    have hsym : (∫ x : S, K x p.1 * K x p.2 ∂μ) = K₂ p.1 p.2 := by
      unfold K₂ kernelCompose
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [hK_symm x p.1]
    rw [hsym]
  have hcs := sq_integral_mul_le_integral_sq_mul (μ.prod μ)
    (f := fun p : S × S => K₂ p.1 p.2)
    (g := fun p : S × S => ϕ p.1 * ϕ p.2)
    (hK₂_c.congr fun ⟨_, _⟩ => rfl)
    (((hϕ_c.comp continuous_fst).mul (hϕ_c.comp continuous_snd)).congr fun _ => rfl)
  have hT₄_prod : (∫ p : S × S, (K₂ p.1 p.2) ^ 2 ∂(μ.prod μ)) = T₄ :=
    MeasureTheory.integral_prod (μ := μ) (ν := μ) (fun p => (K₂ p.1 p.2) ^ 2)
      (((hK₂_c.pow 2).congr fun ⟨_, _⟩ => rfl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hϕ_prod : (∫ p : S × S, (ϕ p.1 * ϕ p.2) ^ 2 ∂(μ.prod μ)) = 1 := by
    have hrew : (fun p : S × S => (ϕ p.1 * ϕ p.2) ^ 2) = fun p => (ϕ p.1) ^ 2 * (ϕ p.2) ^ 2 := by
      funext p; ring
    rw [hrew, MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun x => (ϕ x) ^ 2) (fun z => (ϕ z) ^ 2), hϕ_norm, mul_one]
  rw [← hNϕ_eq, hT₄_prod, hϕ_prod, mul_one] at hcs
  have hT₄_pos : 0 < T₄ := lt_of_lt_of_le (sq_pos_of_pos hNϕ_pos) hcs
  have hpyth := integral_kernel_sq_eq_add_ortho_sq μ hK_c hϕ_c hϕ_norm
  set Eϕ : ℝ := ∫ x : S, ∫ y : S, (K x y - kernelApply μ K ϕ x * ϕ y) ^ 2 ∂μ ∂μ
  have hEϕ_nn : 0 ≤ Eϕ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hT₂_eq : T₂ = Nϕ + Eϕ := hpyth
  have hT₂_pos : 0 < T₂ := by linarith
  have hlog_T₄ := Real.log_le_log (sq_pos_of_pos hNϕ_pos) hcs
  rw [Real.log_pow, Nat.cast_ofNat] at hlog_T₄
  have hT₂_div : T₂ / Nϕ = 1 + Eϕ / Nϕ := by
    rw [hT₂_eq, add_div, div_self (ne_of_gt hNϕ_pos)]
  have hlog_div : Real.log T₂ - Real.log Nϕ = Real.log (1 + Eϕ / Nϕ) := by
    rw [← Real.log_div (ne_of_gt hT₂_pos) (ne_of_gt hNϕ_pos), hT₂_div]
  linarith

/-- **Haar Row-Variance Upper Bound on `zeroFluxTemporalDefect` (`ϕ ≡ 1`)**:
Bounds `d^{(0)}_{N, b}(2m; β)` directly by the normalized Haar row variance of
`zeroFluxReducedLoopKernel` on the closed simply connected loop manifold `(SU(N))^{2(2b)³ + 1}`. -/
theorem zeroFluxTemporalDefect_le_log_one_add_rowVariance_div
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    let μL := combLoopHaar N b
    let K_red := zeroFluxReducedLoopKernel N b m β
    let K_bar : CombLoop3DConfig N b → ℝ := fun w₀ => ∫ w₁, K_red w₀ w₁ ∂μL
    zeroFluxTemporalDefect N b m β ≤
      Real.log (1 +
        (∫ w₀, ∫ w₁, (K_red w₀ w₁ - K_bar w₀) ^ 2 ∂μL ∂μL) /
          (∫ w₀, (K_bar w₀) ^ 2 ∂μL)) := by
  intro μL K_red K_bar
  have hnorm1 : (∫ _w : CombLoop3DConfig N b, ((1 : ℝ)) ^ 2 ∂μL) = 1 := by
    simp [Measure.real, measure_univ]
  have hdef := symmetricKernel_partitionDefect_le_log_one_add_ortho_sq_div μL K_red
    (continuous_zeroFluxReducedLoopKernel N b m β)
    (zeroFluxReducedLoopKernel_pos N b m β)
    (zeroFluxReducedLoopKernel_symm N b m β)
    (ϕ := fun _ => (1 : ℝ)) continuous_const (fun _ => zero_le_one) hnorm1
  dsimp only at hdef
  have hk1 : ∀ w₀ : CombLoop3DConfig N b, kernelApply μL K_red (fun _ => (1 : ℝ)) w₀ = K_bar w₀ := by
    intro w₀; unfold kernelApply; simp [K_bar]
  simp_rw [hk1, mul_one] at hdef
  unfold zeroFluxTemporalDefect
  rw [zeroFluxPartitionFunction_eq_integral_reducedLoopKernel_sq N b m β,
    zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq N b m β]
  exact hdef


/-! ## Section 5: Real Orthogonal Nonzero-Flux Semigroup `K^⊥ = K - K^{(0)}` & Coupled Sector-I + Sector-II Quadratic Doubling Cascade (`20x–83x` Joint Threshold Relaxation) -/

/-- Real nonzero-electric-flux transfer kernel `K^⊥_{N, b, m, β}(u₀, u₁) = K_m(u₀, u₁) - K^{(0)}_m(u₀, u₁)`. -/
noncomputable def nonZeroFluxSliceKernel
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ)
    (u₀ u₁ : SpatialSlice3DConfig N b) : ℝ :=
  halfTorusSliceKernel N b m β u₀ u₁ - zeroFluxSliceKernel N b m β u₀ u₁

theorem continuous_nonZeroFluxSliceKernel
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) :
    Continuous (Function.uncurry (nonZeroFluxSliceKernel N b m β)) :=
  ((continuous_halfTorusSliceKernel N b m β).sub
    (continuous_zeroFluxSliceKernel N b m β)).congr fun ⟨_, _⟩ => rfl

theorem nonZeroFluxSliceKernel_symm
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (u₀ u₁ : SpatialSlice3DConfig N b) :
    nonZeroFluxSliceKernel N b m β u₀ u₁ = nonZeroFluxSliceKernel N b m β u₁ u₀ := by
  unfold nonZeroFluxSliceKernel
  rw [halfTorusSliceKernel_symm N b m β u₀ u₁, zeroFluxSliceKernel_symm N b m β u₀ u₁]

/-- Abstract iterated `L²` expansion of `(K - K₀)²` on any compact probability/finite space `Ω`. -/
theorem integral_kernel_sub_sq_eq {Ω : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [FirstCountableTopology Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (K K₀ : Ω → Ω → ℝ)
    (hK : Continuous (Function.uncurry K))
    (hK₀ : Continuous (Function.uncurry K₀)) :
    (∫ x : Ω, ∫ y : Ω, (K x y - K₀ x y) ^ 2 ∂μ ∂μ) =
      (∫ x : Ω, ∫ y : Ω, (K x y) ^ 2 ∂μ ∂μ) -
        2 * (∫ x : Ω, ∫ y : Ω, K x y * K₀ x y ∂μ ∂μ) +
        (∫ x : Ω, ∫ y : Ω, (K₀ x y) ^ 2 ∂μ ∂μ) := by
  have hc_row : ∀ (x : Ω) {F : Ω → Ω → ℝ}, Continuous (Function.uncurry F) →
      Continuous (fun y => F x y) :=
    fun x {_} hF => (hF.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
  have hint_iter : ∀ {F : Ω → Ω → ℝ}, Continuous (Function.uncurry F) →
      Integrable (fun x : Ω => ∫ y : Ω, F x y ∂μ) μ := by
    intro F hF
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := F) hF (s := (Set.univ : Set Ω)) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinner : ∀ x : Ω,
      (∫ y : Ω, (K x y - K₀ x y) ^ 2 ∂μ) =
        ((∫ y : Ω, (K x y) ^ 2 ∂μ) - 2 * (∫ y : Ω, K x y * K₀ x y ∂μ)) +
          (∫ y : Ω, (K₀ x y) ^ 2 ∂μ) := by
    intro x
    have hi1 : Integrable (fun y => (K x y) ^ 2) μ :=
      ((hc_row x hK).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2_raw : Integrable (fun y => K x y * K₀ x y) μ :=
      ((hc_row x hK).mul (hc_row x hK₀)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y => 2 * (K x y * K₀ x y)) μ := hi2_raw.const_mul 2
    have hi3 : Integrable (fun y => (K₀ x y) ^ 2) μ :=
      ((hc_row x hK₀).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : (fun y : Ω => (K x y - K₀ x y) ^ 2) =
        fun y => ((K x y) ^ 2 - 2 * (K x y * K₀ x y)) + (K₀ x y) ^ 2 := by
      funext y; ring
    rw [hpt,
      integral_add (f := fun y => (K x y) ^ 2 - 2 * (K x y * K₀ x y))
        (g := fun y => (K₀ x y) ^ 2) (hi1.sub hi2) hi3,
      integral_sub (f := fun y => (K x y) ^ 2)
        (g := fun y => 2 * (K x y * K₀ x y)) hi1 hi2,
      integral_const_mul]
  simp_rw [hinner]
  have hI1 : Integrable (fun x : Ω => ∫ y : Ω, (K x y) ^ 2 ∂μ) μ :=
    hint_iter ((hK.pow 2).congr fun ⟨_, _⟩ => rfl)
  have hI2_raw : Integrable (fun x : Ω => ∫ y : Ω, K x y * K₀ x y ∂μ) μ :=
    hint_iter ((hK.mul hK₀).congr fun ⟨_, _⟩ => rfl)
  have hI2 : Integrable (fun x : Ω => 2 * ∫ y : Ω, K x y * K₀ x y ∂μ) μ :=
    hI2_raw.const_mul 2
  have hI3 : Integrable (fun x : Ω => ∫ y : Ω, (K₀ x y) ^ 2 ∂μ) μ :=
    hint_iter ((hK₀.pow 2).congr fun ⟨_, _⟩ => rfl)
  rw [integral_add
      (f := fun x : Ω => (∫ y : Ω, (K x y) ^ 2 ∂μ) - 2 * (∫ y : Ω, K x y * K₀ x y ∂μ))
      (g := fun x : Ω => ∫ y : Ω, (K₀ x y) ^ 2 ∂μ) (hI1.sub hI2) hI3,
    integral_sub (f := fun x : Ω => ∫ y : Ω, (K x y) ^ 2 ∂μ)
      (g := fun x : Ω => 2 * ∫ y : Ω, K x y * K₀ x y ∂μ) hI1 hI2,
    integral_const_mul]

/-- Exact projection cross-term `∫∫ K_m * K^{(0)}_m = Z_N^{(0)}(2m, (2b)³; β)`. -/
theorem integral_halfTorusSliceKernel_mul_zeroFluxSliceKernel_eq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₁ : SpatialSlice3DConfig N b,
        halfTorusSliceKernel N b m β u₀ u₁ * zeroFluxSliceKernel N b m β u₀ u₁
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      zeroFluxPartitionFunction N b m β := by
  let μ := slice3DHaar N b
  let K := halfTorusSliceKernel N b m β
  let K₀ := zeroFluxSliceKernel N b m β
  have hK_c := continuous_halfTorusSliceKernel N b m β
  have hinner : ∀ u₀ : SpatialSlice3DConfig N b,
      (∫ u₁ : SpatialSlice3DConfig N b, K u₀ u₁ * K₀ u₀ u₁ ∂μ) =
        ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N),
          ∫ u₁ : SpatialSlice3DConfig N b, K u₀ u₁ * K u₀ (spatialCenterTwist z u₁) ∂μ := by
    intro u₀
    let g : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
      fun z u₁ => K u₀ u₁ * K u₀ (spatialCenterTwist z u₁)
    have hg_int : ∀ z, Integrable (g z) μ := fun z =>
      ((((hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
        ((hK_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z))).congr
          fun _ => rfl)).congr fun _ => rfl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun u₁ : SpatialSlice3DConfig N b => K u₀ u₁ * K₀ u₀ u₁) =
        fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), g z u₁ := by
      funext u₁
      dsimp only [K, K₀, g]
      unfold zeroFluxSliceKernel
      rw [← mul_assoc, mul_comm (halfTorusSliceKernel N b m β u₀ u₁), mul_assoc, Finset.mul_sum]
    rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (f := g) fun z _ => hg_int z]
  change (∫ u₀ : SpatialSlice3DConfig N b, ∫ u₁ : SpatialSlice3DConfig N b, K u₀ u₁ * K₀ u₀ u₁ ∂μ ∂μ) = _
  simp_rw [hinner]
  let R : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
    fun z u₀ => ∫ u₁ : SpatialSlice3DConfig N b, K u₀ u₁ * K u₀ (spatialCenterTwist z u₁) ∂μ
  have hR_int : ∀ z, Integrable (R z) μ := fun z => by
    have hunc : Continuous (fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
        K p.1 p.2 * K p.1 (spatialCenterTwist z p.2)) :=
      (hK_c.mul (hK_c.comp (continuous_fst.prodMk
        ((continuous_spatialCenterTwist z).comp continuous_snd)))).congr fun ⟨_, _⟩ => rfl
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun u₀ u₁ : SpatialSlice3DConfig N b => K u₀ u₁ * K u₀ (spatialCenterTwist z u₁))
      hunc (s := (Set.univ : Set (SpatialSlice3DConfig N b))) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ u₀ : SpatialSlice3DConfig N b, ((N : ℝ) ^ 3)⁻¹ * ∑ z, R z u₀ ∂μ) = _
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := R) fun z _ => hR_int z]
  rfl

/-- Exact `L²` Pythagorean decomposition `∫∫ (K^⊥_m)² = Z_N(2m, (2b)³; β) - Z_N^{(0)}(2m, (2b)³; β)`. -/
theorem integral_nonZeroFluxSliceKernel_sq_eq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    (∫ u₀ : SpatialSlice3DConfig N b,
      ∫ u₁ : SpatialSlice3DConfig N b,
        (nonZeroFluxSliceKernel N b m β u₀ u₁) ^ 2
        ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      partitionFunction N (kChordTorusDim 2 m b) β -
        zeroFluxPartitionFunction N b m β := by
  unfold nonZeroFluxSliceKernel
  rw [integral_kernel_sub_sq_eq (slice3DHaar N b)
    (halfTorusSliceKernel N b m β) (zeroFluxSliceKernel N b m β)
    (continuous_halfTorusSliceKernel N b m β) (continuous_zeroFluxSliceKernel N b m β),
    ← partitionFunction_kChordTorus_two_eq_integral_sliceKernel_sq N b m β,
    integral_halfTorusSliceKernel_mul_zeroFluxSliceKernel_eq N b m β,
    integral_zeroFluxSliceKernel_sq_eq N b m β]
  unfold zeroFluxPartitionFunction
  rw [← inv_pow]
  ring

/-- **Exact Orthogonal Semigroup Closure of `nonZeroFluxSliceKernel`**:
`K^⊥_{2m}(u₀, u₂) = (K^⊥_m ⋆ K^⊥_m)(u₀, u₂)`. -/
theorem nonZeroFluxSliceKernel_two_mul_eq_compose
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (u₀ u₂ : SpatialSlice3DConfig N b) :
    nonZeroFluxSliceKernel N b (2 * m) β u₀ u₂ =
      kernelCompose (slice3DHaar N b)
        (nonZeroFluxSliceKernel N b m β) (nonZeroFluxSliceKernel N b m β) u₀ u₂ := by
  let μ := slice3DHaar N b
  let K := halfTorusSliceKernel N b m β
  let K₀ := zeroFluxSliceKernel N b m β
  have hK_c := continuous_halfTorusSliceKernel N b m β
  have hK₀_c := continuous_zeroFluxSliceKernel N b m β
  have hKK0 : (∫ u₁ : SpatialSlice3DConfig N b, K u₀ u₁ * K₀ u₁ u₂ ∂μ) =
      zeroFluxSliceKernel N b (2 * m) β u₀ u₂ := by
    let g : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
      fun z u₁ => K u₀ u₁ * K u₁ (spatialCenterTwist z u₂)
    have hg_int : ∀ z, Integrable (g z) μ := fun z =>
      ((((hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
        ((hK_c.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl)).congr
          fun _ => rfl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun u₁ : SpatialSlice3DConfig N b => K u₀ u₁ * K₀ u₁ u₂) =
        fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), g z u₁ := by
      funext u₁
      dsimp only [K, K₀, g]
      unfold zeroFluxSliceKernel
      rw [← mul_assoc, mul_comm (halfTorusSliceKernel N b m β u₀ u₁), mul_assoc, Finset.mul_sum]
    rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (f := g) fun z _ => hg_int z]
    have h2m : 2 * m = m + m := Nat.two_mul m
    rw [h2m]
    unfold zeroFluxSliceKernel
    refine congrArg (((N : ℝ) ^ 3)⁻¹ * ·) (Finset.sum_congr rfl fun z _ => ?_)
    exact (halfTorusSliceKernel_add N b m m β u₀ (spatialCenterTwist z u₂)).symm
  have hK0K : (∫ u₁ : SpatialSlice3DConfig N b, K₀ u₀ u₁ * K u₁ u₂ ∂μ) =
      zeroFluxSliceKernel N b (2 * m) β u₀ u₂ := by
    have hsym : (∫ u₁ : SpatialSlice3DConfig N b, K₀ u₀ u₁ * K u₁ u₂ ∂μ) =
        ∫ u₁ : SpatialSlice3DConfig N b, K u₂ u₁ * K₀ u₁ u₀ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
      dsimp only [K, K₀]
      rw [halfTorusSliceKernel_symm N b m β u₁ u₂,
        zeroFluxSliceKernel_symm N b m β u₀ u₁, mul_comm]
    -- Apply hKK0 with u₀ and u₂ swapped via symmetry of zeroFluxSliceKernel (2 * m)
    have hswap : (∫ u₁ : SpatialSlice3DConfig N b, K u₂ u₁ * K₀ u₁ u₀ ∂μ) =
        zeroFluxSliceKernel N b (2 * m) β u₂ u₀ := by
      let g : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
        fun z u₁ => K u₂ u₁ * K u₁ (spatialCenterTwist z u₀)
      have hg_int : ∀ z, Integrable (g z) μ := fun z =>
        ((((hK_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
          ((hK_c.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl)).congr
            fun _ => rfl).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn : (fun u₁ : SpatialSlice3DConfig N b => K u₂ u₁ * K₀ u₁ u₀) =
          fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), g z u₁ := by
        funext u₁
        dsimp only [K, K₀, g]
        unfold zeroFluxSliceKernel
        rw [← mul_assoc, mul_comm (halfTorusSliceKernel N b m β u₂ u₁), mul_assoc, Finset.mul_sum]
      rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (f := g) fun z _ => hg_int z,
        Nat.two_mul m]
      unfold zeroFluxSliceKernel
      refine congrArg (((N : ℝ) ^ 3)⁻¹ * ·) (Finset.sum_congr rfl fun z _ => ?_)
      exact (halfTorusSliceKernel_add N b m m β u₂ (spatialCenterTwist z u₀)).symm
    have hne_2m : NeZero (2 * m) := inferInstance
    rw [hsym, hswap, @zeroFluxSliceKernel_symm N b (2 * m) _ _ hne_2m β u₂ u₀]
  have hK0K0 : (∫ u₁ : SpatialSlice3DConfig N b, K₀ u₀ u₁ * K₀ u₁ u₂ ∂μ) =
      zeroFluxSliceKernel N b (2 * m) β u₀ u₂ := by
    rw [Nat.two_mul m]
    exact (zeroFluxSliceKernel_add N b m m β u₀ u₂).symm
  have hKK : (∫ u₁ : SpatialSlice3DConfig N b, K u₀ u₁ * K u₁ u₂ ∂μ) =
      halfTorusSliceKernel N b (2 * m) β u₀ u₂ := by
    rw [Nat.two_mul m]
    exact (halfTorusSliceKernel_add N b m m β u₀ u₂).symm
  let f1 : SpatialSlice3DConfig N b → ℝ := fun u₁ => K u₀ u₁ * K u₁ u₂
  let f2 : SpatialSlice3DConfig N b → ℝ := fun u₁ => K u₀ u₁ * K₀ u₁ u₂
  let f3 : SpatialSlice3DConfig N b → ℝ := fun u₁ => K₀ u₀ u₁ * K u₁ u₂
  let f4 : SpatialSlice3DConfig N b → ℝ := fun u₁ => K₀ u₀ u₁ * K₀ u₁ u₂
  have hc_l : ∀ {F : SpatialSlice3DConfig N b → SpatialSlice3DConfig N b → ℝ},
      Continuous (Function.uncurry F) → Continuous (fun u₁ => F u₀ u₁) :=
    fun hF => (hF.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl
  have hc_r : ∀ {F : SpatialSlice3DConfig N b → SpatialSlice3DConfig N b → ℝ},
      Continuous (Function.uncurry F) → Continuous (fun u₁ => F u₁ u₂) :=
    fun hF => (hF.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl
  have hi1 : Integrable f1 μ :=
    ((hc_l hK_c).mul (hc_r hK_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable f2 μ :=
    ((hc_l hK_c).mul (hc_r hK₀_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi3 : Integrable f3 μ :=
    ((hc_l hK₀_c).mul (hc_r hK_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable f4 μ :=
    ((hc_l hK₀_c).mul (hc_r hK₀_c)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold kernelCompose
  have hpt : (fun u₁ : SpatialSlice3DConfig N b =>
      nonZeroFluxSliceKernel N b m β u₀ u₁ * nonZeroFluxSliceKernel N b m β u₁ u₂) =
      fun u₁ => ((f1 u₁ - f2 u₁) - f3 u₁) + f4 u₁ := by
    funext u₁; dsimp only [f1, f2, f3, f4]; unfold nonZeroFluxSliceKernel; ring
  change _ = ∫ u₁ : SpatialSlice3DConfig N b,
    nonZeroFluxSliceKernel N b m β u₀ u₁ * nonZeroFluxSliceKernel N b m β u₁ u₂ ∂μ
  rw [hpt,
    integral_add (f := fun u₁ => (f1 u₁ - f2 u₁) - f3 u₁) (g := f4)
      ((hi1.sub hi2).sub hi3) hi4,
    integral_sub (f := fun u₁ => f1 u₁ - f2 u₁) (g := f3) (hi1.sub hi2) hi3,
    integral_sub (f := f1) (g := f2) hi1 hi2]
  dsimp only [f1, f2, f3, f4]
  rw [hKK, hKK0, hK0K, hK0K0]
  unfold nonZeroFluxSliceKernel
  ring

/-- **Quadratic Sector-I Nonzero-Flux Partition Inequality Under Temporal Doubling**:
`Z_N(4m, (2b)³; β) - Z_N^{(0)}(4m, (2b)³; β) ≤ (Z_N(2m, (2b)³; β) - Z_N^{(0)}(2m, (2b)³; β))²`. -/
theorem partitionFunction_sub_zeroFluxPartitionFunction_double_le_sq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    partitionFunction N (kChordTorusDim 2 (2 * m) b) β -
        zeroFluxPartitionFunction N b (2 * m) β ≤
      (partitionFunction N (kChordTorusDim 2 m b) β -
        zeroFluxPartitionFunction N b m β) ^ 2 := by
  have hle := symmetricKernel_traceFour_le_traceTwo_sq (slice3DHaar N b)
    (nonZeroFluxSliceKernel N b m β)
    (continuous_nonZeroFluxSliceKernel N b m β)
    (nonZeroFluxSliceKernel_symm N b m β)
  have hrhs := integral_nonZeroFluxSliceKernel_sq_eq N b m β
  have hlhs : (∫ u₀ : SpatialSlice3DConfig N b, ∫ u₂ : SpatialSlice3DConfig N b,
      (kernelCompose (slice3DHaar N b)
        (nonZeroFluxSliceKernel N b m β) (nonZeroFluxSliceKernel N b m β) u₀ u₂) ^ 2
      ∂(slice3DHaar N b) ∂(slice3DHaar N b)) =
      partitionFunction N (kChordTorusDim 2 (2 * m) b) β -
        zeroFluxPartitionFunction N b (2 * m) β := by
    rw [← integral_nonZeroFluxSliceKernel_sq_eq N b (2 * m) β]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
    dsimp only
    rw [nonZeroFluxSliceKernel_two_mul_eq_compose N b m β u₀ u₂]
  rwa [hlhs, hrhs] at hle

/-- Relative electric-flux excess `η_{N, b}(2m; β) = Z_N(2m, (2b)³; β) / Z_N^{(0)}(2m, (2b)³; β) - 1 ≥ 0`. -/
noncomputable def centerFluxRelativeExcess
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) : ℝ :=
  partitionFunction N (kChordTorusDim 2 m b) β / zeroFluxPartitionFunction N b m β - 1

theorem centerFluxRelativeExcess_nonneg
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    0 ≤ centerFluxRelativeExcess N b m β := by
  unfold centerFluxRelativeExcess
  have hW_pos := zeroFluxPartitionFunction_pos N b m β
  have hle := zeroFluxPartitionFunction_le_untwisted N b m β
  have hdiv : 1 ≤ partitionFunction N (kChordTorusDim 2 m b) β / zeroFluxPartitionFunction N b m β :=
    (one_le_div hW_pos).mpr hle
  linarith

/-- **Coupled Quadratic Doubling Law for Relative Electric-Flux Excess `η`**:
`η_{N, b}(4m; β) ≤ exp(2 * d^{(0)}_{N, b}(2m; β)) * (η_{N, b}(2m; β)) ^ 2`. -/
theorem centerFluxRelativeExcess_double_le
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    centerFluxRelativeExcess N b (2 * m) β ≤
      Real.exp (2 * zeroFluxTemporalDefect N b m β) *
        (centerFluxRelativeExcess N b m β) ^ 2 := by
  set Z₂ := partitionFunction N (kChordTorusDim 2 m b) β
  set W₂ := zeroFluxPartitionFunction N b m β
  set Z₄ := partitionFunction N (kChordTorusDim 2 (2 * m) b) β
  set W₄ := zeroFluxPartitionFunction N b (2 * m) β
  have hW₂_pos : 0 < W₂ := zeroFluxPartitionFunction_pos N b m β
  have hW₄_pos : 0 < W₄ := zeroFluxPartitionFunction_pos N b (2 * m) β
  have hexp_eq : Real.exp (2 * zeroFluxTemporalDefect N b m β) = W₂ ^ 2 / W₄ := by
    have hrew : 2 * zeroFluxTemporalDefect N b m β = 2 * Real.log W₂ - Real.log W₄ := by
      unfold zeroFluxTemporalDefect
      change 2 * (Real.log W₂ - (1 / 2 : ℝ) * Real.log W₄) = _
      ring
    rw [hrew, Real.exp_sub, Real.exp_log hW₄_pos,
      show (2 : ℝ) * Real.log W₂ = Real.log (W₂ ^ 2) by rw [Real.log_pow, Nat.cast_ofNat],
      Real.exp_log (sq_pos_of_pos hW₂_pos)]
  have hsq_le := partitionFunction_sub_zeroFluxPartitionFunction_double_le_sq N b m β
  change Z₄ - W₄ ≤ (Z₂ - W₂) ^ 2 at hsq_le
  unfold centerFluxRelativeExcess
  change Z₄ / W₄ - 1 ≤ Real.exp (2 * zeroFluxTemporalDefect N b m β) * (Z₂ / W₂ - 1) ^ 2
  rw [hexp_eq]
  have hW₂_ne : W₂ ≠ 0 := ne_of_gt hW₂_pos
  have hW₄_ne : W₄ ≠ 0 := ne_of_gt hW₄_pos
  have hLHS : Z₄ / W₄ - 1 = (Z₄ - W₄) / W₄ := by field_simp [hW₄_ne]
  have hRHS : (W₂ ^ 2 / W₄) * (Z₂ / W₂ - 1) ^ 2 = (Z₂ - W₂) ^ 2 / W₄ := by
    field_simp [hW₂_ne, hW₄_ne]
  rw [hLHS, hRHS]
  exact div_le_div_of_nonneg_right hsq_le (le_of_lt hW₄_pos)

/-- **Joint `20x–83x`-Relaxed Coarse-to-Fine Master Criterion for `a_N(16 m₀; β) < 1 / 100`**:
If on spatial side `2b = 32 m₀` at the **`8x` thinner coarse temporal sub-chord `m₀`**:
1. `(3 / 4) Z_N(2 m₀, (32 m₀)³; β) ≤ Z_N^{twist = z}(2 m₀, (32 m₀)³; β)` for all `z ∈ ℤ_N³`
   (`25%` twist deficit allowed instead of `0.4%`, an `83x` relaxation of `η`), and
2. `zeroFluxTemporalDefect N (16 * m₀) m₀ β ≤ 1 / 5` (`= 0.20`, `20x` above `0.01`),
then `3` coupled quadratic doublings (`m₀ → 2 m₀ → 4 m₀ → 8 m₀`) simultaneously drive
`η(16 m₀) ≤ 6 / 3125 < 0.002` and `d^{(0)}(16 m₀) ≤ 2187 / 390625 < 0.0056`, closing
`singleTorusPartitionDefect N (16 * m₀) β < 1 / 100`. -/
theorem singleTorusPartitionDefect_even_lt_one_hundredth_of_coarseTwistThreeQuarters_and_zeroFluxDefect
    (N m₀ : ℕ) [NeZero N] [NeZero m₀] (β : ℝ)
    (htwist₀ : ∀ z : (Fin 3 → ZMod N),
      (3 / 4 : ℝ) * partitionFunction N (kChordTorusDim 2 m₀ (16 * m₀)) β ≤
        twistedKChordTwoPartitionFunction N (16 * m₀) m₀ β z)
    (hd₀ : zeroFluxTemporalDefect N (16 * m₀) m₀ β ≤ 1 / 5) :
    singleTorusPartitionDefect N (16 * m₀) β < 1 / 100 := by
  have h2 : NeZero (2 * m₀) := inferInstance
  have h4 : NeZero (4 * m₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m₀)⟩
  have h8 : NeZero (8 * m₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m₀)⟩
  have h16 : NeZero (16 * m₀) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m₀)⟩
  have exp_bound : ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 / 5 → Real.exp (2 * d) ≤ 1 / (1 - d) ^ 2 := by
    intro d hd_nn hd_le
    have hp : 0 < 1 - d := by linarith
    have h1 : 1 - d ≤ Real.exp (-d) := by have h := Real.add_one_le_exp (-d); linarith
    have h2 : (1 - d) ^ 2 ≤ Real.exp (-2 * d) := by
      calc (1 - d) ^ 2 ≤ (Real.exp (-d)) ^ 2 := pow_le_pow_left₀ (le_of_lt hp) h1 2
        _ = Real.exp (-d) * Real.exp (-d) := sq _
        _ = Real.exp (-2 * d) := by rw [← Real.exp_add]; congr 1; ring
    rw [le_div_iff₀ (sq_pos_of_pos hp)]
    calc Real.exp (2 * d) * (1 - d) ^ 2
        ≤ Real.exp (2 * d) * Real.exp (-2 * d) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = Real.exp (2 * d + (-2 * d)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  -- Step 0: η₀ ≤ 1 / 3 and d₀ ≤ 1 / 5
  have hd₀_nn : 0 ≤ zeroFluxTemporalDefect N (16 * m₀) m₀ β :=
    @zeroFluxTemporalDefect_nonneg N (16 * m₀) m₀ _ h16 _ β
  have hη₀ : @centerFluxRelativeExcess N (16 * m₀) m₀ _ h16 _ β ≤ 1 / 3 := by
    unfold centerFluxRelativeExcess
    set Z₀ := partitionFunction N (kChordTorusDim 2 m₀ (16 * m₀)) β
    set W₀ := @zeroFluxPartitionFunction N (16 * m₀) m₀ _ h16 β
    have hW₀_pos : 0 < W₀ := @zeroFluxPartitionFunction_pos N (16 * m₀) m₀ _ h16 β
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
    have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
      rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
    have hW₀_ge : (3 / 4 : ℝ) * Z₀ ≤ W₀ := by
      dsimp only [W₀, zeroFluxPartitionFunction]
      have hsum : (N : ℝ) ^ 3 * ((3 / 4 : ℝ) * Z₀) ≤
          ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (16 * m₀) m₀ β z := by
        calc (N : ℝ) ^ 3 * ((3 / 4 : ℝ) * Z₀)
            = ∑ _z : (Fin 3 → ZMod N), (3 / 4 : ℝ) * Z₀ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          _ ≤ ∑ z, twistedKChordTwoPartitionFunction N (16 * m₀) m₀ β z :=
                Finset.sum_le_sum fun z _ => htwist₀ z
      calc (3 / 4 : ℝ) * Z₀
          = ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) ^ 3 * ((3 / 4 : ℝ) * Z₀)) :=
            (inv_mul_cancel_left₀ (ne_of_gt hN_pos) _).symm
        _ ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ z, twistedKChordTwoPartitionFunction N (16 * m₀) m₀ β z :=
            mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hN_pos))
    have hdiv : Z₀ / W₀ ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hW₀_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    linarith
  have hη₀_nn : 0 ≤ @centerFluxRelativeExcess N (16 * m₀) m₀ _ h16 _ β :=
    @centerFluxRelativeExcess_nonneg N (16 * m₀) m₀ _ h16 _ β
  -- Step 1 (2 * m₀): d₁ ≤ 3/25, η₁ ≤ 25/144
  have hd₁ : zeroFluxTemporalDefect N (16 * m₀) (2 * m₀) β ≤ 3 / 25 := by
    have hs := @zeroFluxTemporalDefect_double_le_three_mul_sq N (16 * m₀) m₀ _ h16 _ β hd₀
    have hp : (zeroFluxTemporalDefect N (16 * m₀) m₀ β) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hd₀_nn hd₀ 2
    linarith
  have hd₁_nn : 0 ≤ zeroFluxTemporalDefect N (16 * m₀) (2 * m₀) β :=
    @zeroFluxTemporalDefect_nonneg N (16 * m₀) (2 * m₀) _ h16 h2 β
  have hexp₀ : Real.exp (2 * zeroFluxTemporalDefect N (16 * m₀) m₀ β) ≤ 25 / 16 := by
    have he := exp_bound hd₀_nn hd₀
    have h1 : (4 / 5 : ℝ) ^ 2 ≤ (1 - zeroFluxTemporalDefect N (16 * m₀) m₀ β) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 : 1 / (1 - zeroFluxTemporalDefect N (16 * m₀) m₀ β) ^ 2 ≤ 25 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)]; linarith
    exact le_trans he h2
  have hη₁ : @centerFluxRelativeExcess N (16 * m₀) (2 * m₀) _ h16 h2 β ≤ 25 / 144 := by
    have hs := @centerFluxRelativeExcess_double_le N (16 * m₀) m₀ _ h16 _ β
    have hp : (@centerFluxRelativeExcess N (16 * m₀) m₀ _ h16 _ β) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hη₀_nn hη₀ 2
    calc @centerFluxRelativeExcess N (16 * m₀) (2 * m₀) _ h16 h2 β
        ≤ Real.exp (2 * zeroFluxTemporalDefect N (16 * m₀) m₀ β) *
            (@centerFluxRelativeExcess N (16 * m₀) m₀ _ h16 _ β) ^ 2 := hs
      _ ≤ (25 / 16 : ℝ) * (1 / 3 : ℝ) ^ 2 :=
          mul_le_mul hexp₀ hp (sq_nonneg _) (by norm_num)
      _ = 25 / 144 := by norm_num
  have hη₁_nn : 0 ≤ @centerFluxRelativeExcess N (16 * m₀) (2 * m₀) _ h16 h2 β :=
    @centerFluxRelativeExcess_nonneg N (16 * m₀) (2 * m₀) _ h16 h2 β
  -- Step 2 (4 * m₀): d₂ ≤ 27/625, η₂ ≤ 1/25
  have h4_eq : 4 * m₀ = 2 * (2 * m₀) := by omega
  have hd₂ : zeroFluxTemporalDefect N (16 * m₀) (4 * m₀) β ≤ 27 / 625 := by
    rw [h4_eq]
    have hs := @zeroFluxTemporalDefect_double_le_three_mul_sq N (16 * m₀) (2 * m₀) _ h16 h2 β
      (by linarith)
    have hp : (zeroFluxTemporalDefect N (16 * m₀) (2 * m₀) β) ^ 2 ≤ (3 / 25 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hd₁_nn hd₁ 2
    linarith
  have hd₂_nn : 0 ≤ zeroFluxTemporalDefect N (16 * m₀) (4 * m₀) β :=
    @zeroFluxTemporalDefect_nonneg N (16 * m₀) (4 * m₀) _ h16 h4 β
  have hexp₁ : Real.exp (2 * zeroFluxTemporalDefect N (16 * m₀) (2 * m₀) β) ≤ 625 / 484 := by
    have he := exp_bound hd₁_nn (by linarith)
    have h1 : (22 / 25 : ℝ) ^ 2 ≤ (1 - zeroFluxTemporalDefect N (16 * m₀) (2 * m₀) β) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 : 1 / (1 - zeroFluxTemporalDefect N (16 * m₀) (2 * m₀) β) ^ 2 ≤ 625 / 484 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 484)]; linarith
    exact le_trans he h2
  have hη₂ : @centerFluxRelativeExcess N (16 * m₀) (4 * m₀) _ h16 h4 β ≤ 1 / 25 := by
    have hs : @centerFluxRelativeExcess N (16 * m₀) (4 * m₀) _ h16 h4 β ≤
        Real.exp (2 * zeroFluxTemporalDefect N (16 * m₀) (2 * m₀) β) *
          (@centerFluxRelativeExcess N (16 * m₀) (2 * m₀) _ h16 h2 β) ^ 2 := by
      have hs' := @centerFluxRelativeExcess_double_le N (16 * m₀) (2 * m₀) _ h16 h2 β
      simpa only [← h4_eq] using hs'
    have hp : (@centerFluxRelativeExcess N (16 * m₀) (2 * m₀) _ h16 h2 β) ^ 2 ≤
        (25 / 144 : ℝ) ^ 2 := pow_le_pow_left₀ hη₁_nn hη₁ 2
    calc @centerFluxRelativeExcess N (16 * m₀) (4 * m₀) _ h16 h4 β
        ≤ (625 / 484 : ℝ) * (25 / 144 : ℝ) ^ 2 :=
            le_trans hs (mul_le_mul hexp₁ hp (sq_nonneg _) (by norm_num))
      _ ≤ 1 / 25 := by norm_num
  have hη₂_nn : 0 ≤ @centerFluxRelativeExcess N (16 * m₀) (4 * m₀) _ h16 h4 β :=
    @centerFluxRelativeExcess_nonneg N (16 * m₀) (4 * m₀) _ h16 h4 β
  -- Step 3 (8 * m₀): d₃ ≤ 2187/390625, η₃ ≤ 6/3125
  have h8_eq : 8 * m₀ = 2 * (4 * m₀) := by omega
  have hd₃ : zeroFluxTemporalDefect N (16 * m₀) (8 * m₀) β ≤ 2187 / 390625 := by
    rw [h8_eq]
    have hs := @zeroFluxTemporalDefect_double_le_three_mul_sq N (16 * m₀) (4 * m₀) _ h16 h4 β
      (by linarith)
    have hp : (zeroFluxTemporalDefect N (16 * m₀) (4 * m₀) β) ^ 2 ≤ (27 / 625 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hd₂_nn hd₂ 2
    linarith
  have hexp₂ : Real.exp (2 * zeroFluxTemporalDefect N (16 * m₀) (4 * m₀) β) ≤ 6 / 5 := by
    have he := exp_bound hd₂_nn (by linarith)
    have h1 : (598 / 625 : ℝ) ^ 2 ≤ (1 - zeroFluxTemporalDefect N (16 * m₀) (4 * m₀) β) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 : 1 / (1 - zeroFluxTemporalDefect N (16 * m₀) (4 * m₀) β) ^ 2 ≤ 6 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 5)]; linarith
    exact le_trans he h2
  have hη₃ : @centerFluxRelativeExcess N (16 * m₀) (8 * m₀) _ h16 h8 β ≤ 6 / 3125 := by
    have hs : @centerFluxRelativeExcess N (16 * m₀) (8 * m₀) _ h16 h8 β ≤
        Real.exp (2 * zeroFluxTemporalDefect N (16 * m₀) (4 * m₀) β) *
          (@centerFluxRelativeExcess N (16 * m₀) (4 * m₀) _ h16 h4 β) ^ 2 := by
      have hs' := @centerFluxRelativeExcess_double_le N (16 * m₀) (4 * m₀) _ h16 h4 β
      simpa only [← h8_eq] using hs'
    have hp : (@centerFluxRelativeExcess N (16 * m₀) (4 * m₀) _ h16 h4 β) ^ 2 ≤
        (1 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hη₂_nn hη₂ 2
    calc @centerFluxRelativeExcess N (16 * m₀) (8 * m₀) _ h16 h8 β
        ≤ (6 / 5 : ℝ) * (1 / 25 : ℝ) ^ 2 :=
            le_trans hs (mul_le_mul hexp₂ hp (sq_nonneg _) (by norm_num))
      _ = 6 / 3125 := by norm_num
  have h16_eq : 16 * m₀ = 2 * (8 * m₀) := by omega
  have hdim_half : halfTorusDim (16 * m₀) = kChordTorusDim 2 (8 * m₀) (16 * m₀) := by
    funext ν; fin_cases ν
    · change 16 * m₀ = 2 * (8 * m₀); omega
    · rfl
    · rfl
    · rfl
  have hratio3 : partitionFunction N (halfTorusDim (16 * m₀)) β /
      @zeroFluxPartitionFunction N (16 * m₀) (8 * m₀) _ h16 β ≤ 1 + 6 / 3125 := by
    rw [partitionFunction_congr_dim N hdim_half β]
    unfold centerFluxRelativeExcess at hη₃
    linarith
  have hZ_pos : 0 < partitionFunction N (halfTorusDim (16 * m₀)) β :=
    partitionFunction_pos N (halfTorusDim (16 * m₀)) β
  have hW_pos : 0 < @zeroFluxPartitionFunction N (16 * m₀) (8 * m₀) _ h16 β :=
    @zeroFluxPartitionFunction_pos N (16 * m₀) (8 * m₀) _ h16 β
  have hlog_tw : Real.log (partitionFunction N (halfTorusDim (16 * m₀)) β /
      @zeroFluxPartitionFunction N (16 * m₀) (8 * m₀) _ h16 β) ≤ 6 / 3125 := by
    have h1 := Real.log_le_log (div_pos hZ_pos hW_pos) hratio3
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 6 / 3125)
    linarith
  have hdecomp : singleTorusPartitionDefect N (16 * m₀) β ≤
      Real.log (partitionFunction N (halfTorusDim (16 * m₀)) β /
        @zeroFluxPartitionFunction N (16 * m₀) (8 * m₀) _ h16 β) +
      zeroFluxTemporalDefect N (16 * m₀) (8 * m₀) β := by
    have hd := @singleTorusPartitionDefect_even_le_centerTwist_add_zeroFluxTemporalDefect
      N (8 * m₀) _ h8 β
    simpa only [← h16_eq] using hd
  have hnum : (6 / 3125 : ℝ) + 2187 / 390625 < 1 / 100 := by norm_num
  linarith

end TruthMines.YangMills4DMassGap
