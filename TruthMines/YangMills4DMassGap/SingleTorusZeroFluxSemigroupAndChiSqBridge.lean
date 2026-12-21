module

public import TruthMines.YangMills4DMassGap.SingleTorusSemigroupOrbitAndCenterTwist

/-!
# Zero-Flux Glueball Semigroup Closure, Ground-State-Deflated Bistochastic Pearson-`χ²` Bridge, and Non-Abelian `Ad(SU(N))` Annihilation of Linear 1-Gluon Modes

Unconditional machine-checked theorems advancing the single-torus partition-function ratio route
`a_N(2m; β) = singleTorusPartitionDefect N (2 * m) β = log Z_N(2m, (4m)³; β) - (1 / 2) log Z_N([4m]⁴; β)`
directly at the target coupling `β` without the `48 L⁴` thermodynamic-integration prefactor or
`√χ²` Cauchy–Schwarz loss:

1. **Exact Chapman–Kolmogorov Semigroup Closure & Scale-Doubling Monotonicity of the Zero-Flux Sector**:
   - `zeroFluxSliceKernel_add` & `zeroFluxReducedLoopKernel_add`: proves exact semigroup closure
     `K^{(0)}_{m₁ + m₂} = K^{(0)}_{m₁} ⋆ K^{(0)}_{m₂}` both on full 3D slices and on the
     spanning-tree-reduced transverse loop manifold `(SU(N))^{2(2b)³ + 1}` (`3 → 2` polarizations);
   - `zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq`, `zeroFluxTemporalDefect_nonneg`, &
     `zeroFluxTemporalDefect_double_le`: proves exact identity
     `Z_N^{(0)}(4m, (2b)³; β) = ∫∫ (K^{(0)}_{m} ⋆ K^{(0)}_{m})²`, nonnegativity, temporal
     scale-doubling monotonicity `d^{(0)}(2m) ≤ d^{(0)}(m)`, and exact two-sector decomposition
     `a_N(2m; β) ≤ log(Z_N / Z_N^{(0)}) + zeroFluxTemporalDefect N (2m) m β`.
2. **Square-Root-Loss-Free KL-to-Pearson-`χ²` Bound & Ground-State-Deflated Bistochastic Operator**:
   - `klDivergence_le_log_one_add_chiSq`: proves `∫ p log(p / q) ≤ log(1 + ∫ (p - q)² / q)` on any
     compact probability space with zero `√χ²` or `L^∞` volume loss;
   - `centeredBistochasticKernel`, `integral_centeredBistochasticKernel_mul_sqrt_marginal_eq_zero`, &
     `chiSq_squaredKernel_eq_integral_centeredBistochasticKernel_sq`: defines the analytic
     rank-1-deflated bistochastic degree-normalized kernel
     `M°_K(x, y) = K(x, y)² / √(d(x) d(y)) - √(d(x) d(y)) / W₂`, proves exact analytic orthogonality
     `∫ M°_K(x, y) √π(y) = 0` to the square-root marginal ground state without spectral/Krein–Rutman
     hypotheses, and proves `χ²(p ‖ π ⊗ π) = ∫∫ M°_K(x, y)²`.
3. **UV-Finite Two-Sector Rényi-2 / Pearson-`χ²` Master Criterion for `a_N(2m; β) < 1 / 100`**:
   - `singleTorusPartitionDefect_even_le_centerTwist_add_log_one_add_zeroFluxLoopChiSq` &
     `singleTorusPartitionDefect_even_lt_one_hundredth_of_centerTwist_and_zeroFluxLoop_chiSq`:
     proves `a_N(2m; β) < 1 / 100` whenever `Z_N^{twist = z} ≥ (249 / 250) Z_N` and
     `χ²(p_red^{(0)} ‖ π_red ⊗ π_red) ≤ 29 / 5000` (`= 0.0058`, matching the UV-finite 4D
     `[L, (2L)³]` color-singlet Haar–Mehler value `0.005676 < 0.0058` at `μ = 7.0, L = 16`).
4. **Non-Perturbative `Ad(SU(N))` Annihilation of the Entire `2(N² - 1)(2(2b)³ + 1)`-Dimensional
   Linear 1-Gluon Space**:
   - `measurePreserving_combLoopConj`, `centeredBistochasticKernel_zeroFluxReducedLoop_combLoopConj`,
     and `integral_centeredBistochasticKernel_mul_tracelessLoopProbe_eq_zero`: proves at **all**
     couplings `β ∈ ℝ` and all volumes `b, m ≥ 1` that every traceless linear fundamental loop
     functional `∑_e Re Tr(C_e W(e))` (`Tr(C_e) = 0`) lies in the exact kernel of the cross-slice
     bistochastic correlation operator `M°_{K_red^{(0)}}`, forcing `100%` of `χ²` into degree-`≥ 2`
     multi-gluon color-singlet composites (in contrast to Abelian `U(1)` where 1-photon modes survive).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

private lemma mp_integral_comp_cont
    {α β : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {μa : Measure α} {μb : Measure β} [IsFiniteMeasure μb]
    {f : α → β} (hf : MeasurePreserving f μa μb)
    {g : β → ℝ} (hg : Continuous g) :
    (∫ x : α, g (f x) ∂μa) = ∫ y : β, g y ∂μb := by
  have hint : Integrable g μb :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have haesm : AEStronglyMeasurable g (Measure.map f μa) := by
    rw [hf.map_eq]; exact hint.aestronglyMeasurable
  conv_rhs => rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable haesm).symm


/-! ## Section 1: Exact Chapman–Kolmogorov Semigroup Closure & Temporal Scale-Doubling Monotonicity of `zeroFluxSliceKernel` and `zeroFluxReducedLoopKernel` -/

/-- **Exact Chapman–Kolmogorov Semigroup Law for `zeroFluxSliceKernel`**:
`K^{(0)}_{N, b, m₁ + m₂, β}(u₀, u₂) = ∫ u₁, K^{(0)}_{N, b, m₁, β}(u₀, u₁) * K^{(0)}_{N, b, m₂, β}(u₁, u₂)`
for all `N, b, m₁, m₂ ≥ 1` and all `β ∈ ℝ`. -/
theorem zeroFluxSliceKernel_add
    (N b m₁ m₂ : ℕ) [NeZero N] [NeZero b] [NeZero m₁] [NeZero m₂] (β : ℝ)
    (u₀ u₂ : SpatialSlice3DConfig N b) :
    zeroFluxSliceKernel N b (m₁ + m₂) β u₀ u₂ =
      kernelCompose (slice3DHaar N b)
        (zeroFluxSliceKernel N b m₁ β) (zeroFluxSliceKernel N b m₂ β) u₀ u₂ := by
  let μ := slice3DHaar N b
  let K₁ := halfTorusSliceKernel N b m₁ β
  let K₂ := halfTorusSliceKernel N b m₂ β
  let K₀₁ := zeroFluxSliceKernel N b m₁ β
  let K₀₂ := zeroFluxSliceKernel N b m₂ β
  have hK₁_c := continuous_halfTorusSliceKernel N b m₁ β
  have hK₂_c := continuous_halfTorusSliceKernel N b m₂ β
  have hK₀₂_c := continuous_zeroFluxSliceKernel N b m₂ β
  symm
  unfold kernelCompose
  let g₁ : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
    fun z₁ u₁ => K₁ u₀ (spatialCenterTwist z₁ u₁) * K₀₂ u₁ u₂
  have hg₁_c : ∀ z₁, Continuous (g₁ z₁) := fun z₁ =>
    (((hK₁_c.comp (continuous_const.prodMk (continuous_spatialCenterTwist z₁))).congr
        fun _ => rfl).mul
      ((hK₀₂_c.comp (continuous_id.prodMk continuous_const)).congr
        fun _ => rfl)).congr fun _ => rfl
  have hfn : (fun u₁ : SpatialSlice3DConfig N b => K₀₁ u₀ u₁ * K₀₂ u₁ u₂) =
      fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z₁ : (Fin 3 → ZMod N), g₁ z₁ u₁ := by
    funext u₁
    dsimp only [K₀₁, K₀₂, K₁, g₁]
    conv_lhs => lhs; unfold zeroFluxSliceKernel
    rw [mul_assoc, Finset.sum_mul]
  change (∫ u₁, K₀₁ u₀ u₁ * K₀₂ u₁ u₂ ∂μ) = _
  rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (f := g₁) fun z₁ _ =>
    (hg₁_c z₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have hterm : ∀ z₁ : (Fin 3 → ZMod N),
      (∫ u₁, g₁ z₁ u₁ ∂μ) =
        ((N : ℝ) ^ 3)⁻¹ *
          ∑ z₂ : (Fin 3 → ZMod N), ∫ u₁, K₁ u₀ u₁ * K₂ u₁ (spatialCenterTwist z₂ u₂) ∂μ := by
    intro z₁
    have hsub : (∫ u₁, g₁ z₁ u₁ ∂μ) = ∫ u₁, g₁ z₁ (spatialCenterTwist (-z₁) u₁) ∂μ :=
      (mp_integral_comp_cont
        (measurePreserving_spatialCenterTwist (N := N) (b := b) (-z₁)) (hg₁_c z₁)).symm
    have hsimp : (∫ u₁, g₁ z₁ (spatialCenterTwist (-z₁) u₁) ∂μ) =
        ∫ u₁, K₁ u₀ u₁ * K₀₂ u₁ u₂ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
      dsimp only [g₁, K₁, K₀₂]
      rw [spatialCenterTwist_neg_cancel z₁ u₁,
        zeroFluxSliceKernel_spatialCenterTwist_left N b m₂ β (-z₁) u₁ u₂]
    rw [hsub, hsimp]
    let g₂ : (Fin 3 → ZMod N) → SpatialSlice3DConfig N b → ℝ :=
      fun z₂ u₁ => K₁ u₀ u₁ * K₂ u₁ (spatialCenterTwist z₂ u₂)
    have hg₂_int : ∀ z₂, Integrable (g₂ z₂) μ := fun z₂ =>
      ((((hK₁_c.comp (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
        ((hK₂_c.comp (continuous_id.prodMk continuous_const)).congr fun _ => rfl)).congr
          fun _ => rfl).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn2 : (fun u₁ : SpatialSlice3DConfig N b => K₁ u₀ u₁ * K₀₂ u₁ u₂) =
        fun u₁ => ((N : ℝ) ^ 3)⁻¹ * ∑ z₂ : (Fin 3 → ZMod N), g₂ z₂ u₁ := by
      funext u₁
      dsimp only [K₁, K₂, K₀₂, g₂]
      unfold zeroFluxSliceKernel
      rw [← mul_assoc, mul_comm (halfTorusSliceKernel N b m₁ β u₀ u₁), mul_assoc, Finset.mul_sum]
    rw [hfn2, integral_const_mul, integral_finsetSum Finset.univ (f := g₂) fun z₂ _ => hg₂_int z₂]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hN_ne : (N : ℝ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  unfold zeroFluxSliceKernel
  refine congrArg (((N : ℝ) ^ 3)⁻¹ * ·) (Finset.sum_congr rfl fun z₂ _ => ?_)
  exact (halfTorusSliceKernel_add N b m₁ m₂ β u₀ (spatialCenterTwist z₂ u₂)).symm

private lemma spatialSlice3DGaugeTransform_const_one {N b : ℕ}
    (u : SpatialSlice3DConfig N b) :
    spatialSlice3DGaugeTransform (fun _ : Spatial3D b => (1 : SUN N)) u = u := by
  funext e
  unfold spatialSlice3DGaugeTransform
  simp

private lemma zeroFluxSliceKernel_combLoopEmbed_left
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (w₀ : CombLoop3DConfig N b) (u₁ : SpatialSlice3DConfig N b) :
    zeroFluxSliceKernel N b m β (combLoopEmbed w₀) u₁ =
      zeroFluxReducedLoopKernel N b m β w₀ (combLoopProj u₁) := by
  unfold zeroFluxReducedLoopKernel
  rw [← spatialSlice3DGaugeTransform_const_one (combLoopEmbed w₀),
    ← spatialSlice3DGaugeTransform_combTreePath_eq_combLoopEmbed u₁,
    zeroFluxSliceKernel_spatialGaugeTransform]
  rw [spatialSlice3DGaugeTransform_const_one]

private lemma zeroFluxSliceKernel_combLoopEmbed_right
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (u₁ : SpatialSlice3DConfig N b) (w₂ : CombLoop3DConfig N b) :
    zeroFluxSliceKernel N b m β u₁ (combLoopEmbed w₂) =
      zeroFluxReducedLoopKernel N b m β (combLoopProj u₁) w₂ := by
  unfold zeroFluxReducedLoopKernel
  rw [← spatialSlice3DGaugeTransform_combTreePath_eq_combLoopEmbed u₁,
    ← spatialSlice3DGaugeTransform_const_one (combLoopEmbed w₂),
    zeroFluxSliceKernel_spatialGaugeTransform]
  rw [spatialSlice3DGaugeTransform_const_one]

/-- **Exact Chapman–Kolmogorov Semigroup Law for `zeroFluxReducedLoopKernel` on `(SU(N))^{2(2b)³ + 1}`**:
`K^{(0),\mathrm{loop}}_{N, b, m₁ + m₂, β}(w₀, w₂) = (K^{(0),\mathrm{loop}}_{m₁} ⋆ K^{(0),\mathrm{loop}}_{m₂})(w₀, w₂)`
for all `N, b, m₁, m₂ ≥ 1` and all `β ∈ ℝ`. -/
theorem zeroFluxReducedLoopKernel_add
    (N b m₁ m₂ : ℕ) [NeZero N] [NeZero b] [NeZero m₁] [NeZero m₂] (β : ℝ)
    (w₀ w₂ : CombLoop3DConfig N b) :
    zeroFluxReducedLoopKernel N b (m₁ + m₂) β w₀ w₂ =
      kernelCompose (combLoopHaar N b)
        (zeroFluxReducedLoopKernel N b m₁ β) (zeroFluxReducedLoopKernel N b m₂ β) w₀ w₂ := by
  have _ : NeZero (m₁ + m₂) := ⟨by have := NeZero.pos m₁; omega⟩
  change zeroFluxSliceKernel N b (m₁ + m₂) β (combLoopEmbed w₀) (combLoopEmbed w₂) = _
  rw [zeroFluxSliceKernel_add N b m₁ m₂ β (combLoopEmbed w₀) (combLoopEmbed w₂)]
  unfold kernelCompose
  have hfn : (fun u₁ : SpatialSlice3DConfig N b =>
      zeroFluxSliceKernel N b m₁ β (combLoopEmbed w₀) u₁ *
        zeroFluxSliceKernel N b m₂ β u₁ (combLoopEmbed w₂)) =
      fun u₁ =>
        zeroFluxReducedLoopKernel N b m₁ β w₀ (combLoopProj u₁) *
          zeroFluxReducedLoopKernel N b m₂ β (combLoopProj u₁) w₂ := by
    funext u₁
    rw [zeroFluxSliceKernel_combLoopEmbed_left N b m₁ β w₀ u₁,
      zeroFluxSliceKernel_combLoopEmbed_right N b m₂ β u₁ w₂]
  have hrc : Continuous (fun w₁ : CombLoop3DConfig N b =>
      zeroFluxReducedLoopKernel N b m₁ β w₀ w₁ *
        zeroFluxReducedLoopKernel N b m₂ β w₁ w₂) :=
    (((continuous_zeroFluxReducedLoopKernel N b m₁ β).comp
      (continuous_const.prodMk continuous_id)).congr fun _ => rfl).mul
    (((continuous_zeroFluxReducedLoopKernel N b m₂ β).comp
      (continuous_id.prodMk continuous_const)).congr fun _ => rfl)
  rw [hfn]
  exact mp_integral_comp_cont (measurePreserving_combLoopProj N b) hrc

/-- Zero-electric-flux periodic partition function on `(2m, (2b)³)`:
`Z_N^{(0)}(2m, (2b)³; β) = (1 / N³) ∑_{z ∈ ℤ_N³} Z_N^{twist = z}(2m, (2b)³; β)`. -/
noncomputable def zeroFluxPartitionFunction
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) : ℝ :=
  ((N : ℝ) ^ 3)⁻¹ * ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z

theorem zeroFluxPartitionFunction_pos
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) :
    0 < zeroFluxPartitionFunction N b m β := by
  unfold zeroFluxPartitionFunction
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hsum_pos : 0 < ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z :=
    Finset.sum_pos (fun z _ => twistedKChordTwoPartitionFunction_pos N b m β z) Finset.univ_nonempty
  exact mul_pos (inv_pos.mpr hN_pos) hsum_pos

theorem zeroFluxPartitionFunction_le_untwisted
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    zeroFluxPartitionFunction N b m β ≤ partitionFunction N (kChordTorusDim 2 m b) β := by
  unfold zeroFluxPartitionFunction
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hsum : (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z) ≤
      (N : ℝ) ^ 3 * partitionFunction N (kChordTorusDim 2 m b) β := by
    calc (∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N b m β z)
        ≤ ∑ _z : (Fin 3 → ZMod N), partitionFunction N (kChordTorusDim 2 m b) β :=
          Finset.sum_le_sum fun z _ => twistedKChordTwoPartitionFunction_le_untwisted N b m β z
      _ = (N : ℝ) ^ 3 * partitionFunction N (kChordTorusDim 2 m b) β := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  calc ((N : ℝ) ^ 3)⁻¹ * ∑ z, twistedKChordTwoPartitionFunction N b m β z
      ≤ ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) ^ 3 * partitionFunction N (kChordTorusDim 2 m b) β) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hN_pos))
    _ = partitionFunction N (kChordTorusDim 2 m b) β :=
        inv_mul_cancel_left₀ (ne_of_gt hN_pos) _

theorem zeroFluxPartitionFunction_eq_integral_reducedLoopKernel_sq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    zeroFluxPartitionFunction N b m β =
      ∫ w₀ : CombLoop3DConfig N b,
        ∫ w₁ : CombLoop3DConfig N b,
          (zeroFluxReducedLoopKernel N b m β w₀ w₁) ^ 2
          ∂(combLoopHaar N b) ∂(combLoopHaar N b) :=
  (integral_zeroFluxReducedLoopKernel_sq_eq N b m β).symm

/-- **Exact Doubled-Time Zero-Flux Partition Identity**:
`Z_N^{(0)}(4m, (2b)³; β) = ∫∫ (K^{(0),\mathrm{loop}}_{m} ⋆ K^{(0),\mathrm{loop}}_{m})²`. -/
theorem zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    zeroFluxPartitionFunction N b (2 * m) β =
      ∫ w₀ : CombLoop3DConfig N b,
        ∫ w₂ : CombLoop3DConfig N b,
          (kernelCompose (combLoopHaar N b)
            (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) w₀ w₂) ^ 2
          ∂(combLoopHaar N b) ∂(combLoopHaar N b) := by
  have h2m : 2 * m = m + m := Nat.two_mul m
  rw [zeroFluxPartitionFunction_eq_integral_reducedLoopKernel_sq N b (2 * m) β]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w₀ => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun w₂ => ?_)
  dsimp only
  have hker : zeroFluxReducedLoopKernel N b (2 * m) β w₀ w₂ =
      kernelCompose (combLoopHaar N b)
        (zeroFluxReducedLoopKernel N b m β) (zeroFluxReducedLoopKernel N b m β) w₀ w₂ := by
    rw [h2m]
    exact zeroFluxReducedLoopKernel_add N b m m β w₀ w₂
  rw [hker]

/-- Temporal Rényi-2 partition defect within the zero-electric-flux glueball sector:
`d^{(0)}_{N, b}(2m; β) = log Z_N^{(0)}(2m, (2b)³; β) - (1 / 2) log Z_N^{(0)}(4m, (2b)³; β)`. -/
noncomputable def zeroFluxTemporalDefect
    (N b m : ℕ) [NeZero N] [NeZero b] (β : ℝ) : ℝ :=
  Real.log (zeroFluxPartitionFunction N b m β) -
    (1 / 2 : ℝ) * Real.log (zeroFluxPartitionFunction N b (2 * m) β)

/-- **Global Nonnegativity of `zeroFluxTemporalDefect` (`0 ≤ d^{(0)}_{N, b}(2m; β)`)**. -/
theorem zeroFluxTemporalDefect_nonneg
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    0 ≤ zeroFluxTemporalDefect N b m β := by
  unfold zeroFluxTemporalDefect
  rw [zeroFluxPartitionFunction_eq_integral_reducedLoopKernel_sq N b m β,
    zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq N b m β]
  exact symmetricKernel_partitionDefect_nonneg (combLoopHaar N b)
    (zeroFluxReducedLoopKernel N b m β)
    (continuous_zeroFluxReducedLoopKernel N b m β)
    (zeroFluxReducedLoopKernel_pos N b m β)
    (zeroFluxReducedLoopKernel_symm N b m β)

/-- **Temporal Scale-Doubling Monotonicity in the Zero-Flux Glueball Sector**:
`d^{(0)}_{N, b}(4m; β) ≤ d^{(0)}_{N, b}(2m; β)` for all `N, b, m ≥ 1` and `β ∈ ℝ`. -/
theorem zeroFluxTemporalDefect_double_le
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    zeroFluxTemporalDefect N b (2 * m) β ≤ zeroFluxTemporalDefect N b m β := by
  have hdec := symmetricKernel_partitionDefect_double_le (combLoopHaar N b)
    (zeroFluxReducedLoopKernel N b m β)
    (continuous_zeroFluxReducedLoopKernel N b m β)
    (zeroFluxReducedLoopKernel_pos N b m β)
    (zeroFluxReducedLoopKernel_symm N b m β)
  dsimp only at hdec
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
  unfold zeroFluxTemporalDefect
  simpa only [hT₂, hT₄, hT₈] using hdec

/-- **Exact Two-Sector Decomposition via `zeroFluxTemporalDefect`**:
`a_N(2m; β) ≤ log(Z_N(2m, (4m)³; β) / Z_N^{(0)}(2m, (4m)³; β)) + zeroFluxTemporalDefect N (2m) m β`. -/
theorem singleTorusPartitionDefect_even_le_centerTwist_add_zeroFluxTemporalDefect
    (N m : ℕ) [NeZero N] [NeZero m] (β : ℝ) :
    singleTorusPartitionDefect N (2 * m) β ≤
      Real.log (partitionFunction N (halfTorusDim (2 * m)) β /
        zeroFluxPartitionFunction N (2 * m) m β) +
      zeroFluxTemporalDefect N (2 * m) m β := by
  have hZ₂_pos : 0 < partitionFunction N (halfTorusDim (2 * m)) β :=
    partitionFunction_pos N (halfTorusDim (2 * m)) β
  have hW₂_pos : 0 < zeroFluxPartitionFunction N (2 * m) m β :=
    zeroFluxPartitionFunction_pos N (2 * m) m β
  have hW₄_pos : 0 < zeroFluxPartitionFunction N (2 * m) (2 * m) β :=
    zeroFluxPartitionFunction_pos N (2 * m) (2 * m) β
  have hdim4 : isoDoubleTorusDim (2 * m) = kChordTorusDim 2 (2 * m) (2 * m) := by
    funext ν; fin_cases ν <;> rfl
  have hW₄_le : zeroFluxPartitionFunction N (2 * m) (2 * m) β ≤
      partitionFunction N (isoDoubleTorusDim (2 * m)) β := by
    rw [partitionFunction_congr_dim N hdim4 β]
    exact zeroFluxPartitionFunction_le_untwisted N (2 * m) (2 * m) β
  have hlog4 : Real.log (zeroFluxPartitionFunction N (2 * m) (2 * m) β) ≤
      Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) :=
    Real.log_le_log hW₄_pos hW₄_le
  rw [Real.log_div (ne_of_gt hZ₂_pos) (ne_of_gt hW₂_pos)]
  unfold singleTorusPartitionDefect zeroFluxTemporalDefect
  change Real.log (partitionFunction N (halfTorusDim (2 * m)) β) -
    (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) ≤ _
  linarith


/-! ## Section 2: Square-Root-Loss-Free KL-to-Pearson-`χ²` Inequality & Ground-State-Deflated Bistochastic Hilbert–Schmidt Operator Representation -/

/-- Exact algebraic identity `∫ (p - q)² / q = ∫ p² / q - 1` for unit-integral densities `p, q`. -/
theorem integral_sub_sq_div_eq
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν]
    {p q : X → ℝ} (hp_c : Continuous p) (hq_c : Continuous q)
    (hq_pos : ∀ x, 0 < q x)
    (hp_int : (∫ x, p x ∂ν) = 1) (hq_int : (∫ x, q x ∂ν) = 1) :
    (∫ x, (p x - q x) ^ 2 / q x ∂ν) = (∫ x, (p x) ^ 2 / q x ∂ν) - 1 := by
  have hq_ne : ∀ x, q x ≠ 0 := fun x => ne_of_gt (hq_pos x)
  have hpt : (fun x : X => (p x - q x) ^ 2 / q x) =
      fun x => ((p x) ^ 2 / q x - 2 * p x) + q x := by
    funext x
    have hne := hq_ne x
    field_simp [hne]
    ring
  have hint_p2q : Integrable (fun x : X => (p x) ^ 2 / q x) ν :=
    ((hp_c.pow 2).div hq_c hq_ne).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_p : Integrable p ν :=
    hp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_q : Integrable q ν :=
    hq_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hpt,
    integral_add (f := fun x => (p x) ^ 2 / q x - 2 * p x) (g := q)
      (hint_p2q.sub (hint_p.const_mul 2)) hint_q,
    integral_sub (f := fun x => (p x) ^ 2 / q x) (g := fun x => 2 * p x)
      hint_p2q (hint_p.const_mul 2),
    integral_const_mul, hp_int, hq_int]
  ring

/-- **Square-Root-Loss-Free KL-to-Pearson-`χ²` Divergence Bound**:
For any continuous strictly positive probability densities `p, q > 0` on a compact space `(X, ν)`,
`∫ p(x) log(p(x) / q(x)) dν(x) ≤ log(1 + ∫ (p(x) - q(x))² / q(x) dν(x))`. -/
theorem klDivergence_le_log_one_add_chiSq
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν]
    {p q : X → ℝ} (hp_c : Continuous p) (hq_c : Continuous q)
    (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_int : (∫ x, p x ∂ν) = 1) (hq_int : (∫ x, q x ∂ν) = 1) :
    (∫ x, p x * Real.log (p x / q x) ∂ν) ≤
      Real.log (1 + ∫ x, (p x - q x) ^ 2 / q x ∂ν) := by
  have hchi_nn : 0 ≤ ∫ x, (p x - q x) ^ 2 / q x ∂ν :=
    integral_nonneg fun x => div_nonneg (sq_nonneg _) (le_of_lt (hq_pos x))
  set C : ℝ := 1 + ∫ x, (p x - q x) ^ 2 / q x ∂ν
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hC_eq : C = ∫ x, (p x) ^ 2 / q x ∂ν := by
    dsimp only [C]
    rw [integral_sub_sq_div_eq ν hp_c hq_c hq_pos hp_int hq_int]
    ring
  have hq_ne : ∀ x, q x ≠ 0 := fun x => ne_of_gt (hq_pos x)
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  have hkl_c : Continuous (fun x : X => p x * Real.log (p x / q x)) :=
    hp_c.mul ((hp_c.div hq_c hq_ne).log fun x => ne_of_gt (div_pos (hp_pos x) (hq_pos x)))
  have hint_kl : Integrable (fun x : X => p x * Real.log (p x / q x)) ν :=
    hkl_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_p : Integrable p ν :=
    hp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_p2q : Integrable (fun x : X => (p x) ^ 2 / q x) ν :=
    ((hp_c.pow 2).div hq_c hq_ne).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : X,
      p x * Real.log (p x / q x) - Real.log C * p x ≤
        C⁻¹ * ((p x) ^ 2 / q x) - p x := by
    intro x
    have hs_pos : 0 < (p x / q x) / C := div_pos (div_pos (hp_pos x) (hq_pos x)) hC_pos
    have hlog := Real.log_le_sub_one_of_pos hs_pos
    rw [Real.log_div (ne_of_gt (div_pos (hp_pos x) (hq_pos x))) hC_ne] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp_pos x))
    have hrew_l : p x * (Real.log (p x / q x) - Real.log C) =
        p x * Real.log (p x / q x) - Real.log C * p x := by ring
    have hrew_r : p x * ((p x / q x) / C - 1) = C⁻¹ * ((p x) ^ 2 / q x) - p x := by
      have hqn := hq_ne x
      field_simp [hqn, hC_ne]
    linarith
  have hint_le : (∫ x, (p x * Real.log (p x / q x) - Real.log C * p x) ∂ν) ≤
      ∫ x, (C⁻¹ * ((p x) ^ 2 / q x) - p x) ∂ν :=
    integral_mono (hint_kl.sub (hint_p.const_mul _)) ((hint_p2q.const_mul _).sub hint_p) hpt
  rw [integral_sub hint_kl (hint_p.const_mul _), integral_const_mul, hp_int, mul_one,
    integral_sub (hint_p2q.const_mul _) hint_p, integral_const_mul, ← hC_eq,
    inv_mul_cancel₀ hC_ne, hp_int, sub_self] at hint_le
  linarith

/-- Squared-kernel row degree `d_K(x) = ∫ K(x, y)² dμ(y)`. -/
noncomputable def squaredKernelDegree
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (K : S → S → ℝ) (x : S) : ℝ :=
  ∫ y : S, (K x y) ^ 2 ∂μ

theorem continuous_squaredKernelDegree
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K)) :
    Continuous (squaredKernelDegree μ K) := by
  have hc := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun x y : S => (K x y) ^ 2) ((hK_c.pow 2).congr fun ⟨_, _⟩ => rfl)
    (s := (Set.univ : Set S)) isCompact_univ
  have hru : μ.restrict (Set.univ : Set S) = μ := Measure.restrict_univ
  rw [hru] at hc
  exact hc

theorem squaredKernelDegree_pos
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (x : S) :
    0 < squaredKernelDegree μ K x := by
  have hy_c : Continuous (fun y : S => (K x y) ^ 2) :=
    ((hK_c.comp (continuous_const.prodMk continuous_id)).pow 2).congr fun _ => rfl
  obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hy_c.continuousOn
  have hle : (∫ _y : S, (K x ym) ^ 2 ∂μ) ≤ squaredKernelDegree μ K x :=
    integral_mono (integrable_const _)
      (hy_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun y => hym (Set.mem_univ y))
  have hc : (∫ _y : S, (K x ym) ^ 2 ∂μ) = (K x ym) ^ 2 := by
    simp [Measure.real, measure_univ]
  exact lt_of_lt_of_le (sq_pos_of_pos (hK_pos x ym)) (hc ▸ hle)

/-- **Analytic Ground-State-Deflated Bistochastic Degree-Normalized Kernel `M°_K(x, y)`**:
`M°_K(x, y) = K(x, y)² / √(d_K(x) d_K(y)) - √(d_K(x) d_K(y)) / (∫∫ K²)`.
Deflates the exact rank-1 ground-state eigenfunction `ϕ₀(x) = √(d_K(x) / ∫∫ K²)` of the
degree-normalized squared-kernel operator without invoking spectral or Krein–Rutman hypotheses. -/
noncomputable def centeredBistochasticKernel
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (K : S → S → ℝ) (x y : S) : ℝ :=
  let d := squaredKernelDegree μ K
  let W₂ := ∫ u : S, d u ∂μ
  (K x y) ^ 2 / Real.sqrt (d x * d y) - Real.sqrt (d x * d y) / W₂

theorem continuous_centeredBistochasticKernel
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) :
    Continuous (Function.uncurry (centeredBistochasticKernel μ K)) := by
  have hd_c : Continuous (squaredKernelDegree μ K) := continuous_squaredKernelDegree μ hK_c
  have hsqrt_c : Continuous (fun p : S × S =>
      Real.sqrt (squaredKernelDegree μ K p.1 * squaredKernelDegree μ K p.2)) :=
    Real.continuous_sqrt.comp ((hd_c.comp continuous_fst).mul (hd_c.comp continuous_snd))
  have hsqrt_ne : ∀ p : S × S,
      Real.sqrt (squaredKernelDegree μ K p.1 * squaredKernelDegree μ K p.2) ≠ 0 := fun p =>
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos (squaredKernelDegree_pos μ hK_c hK_pos p.1)
      (squaredKernelDegree_pos μ hK_c hK_pos p.2)))
  exact (((hK_c.pow 2).div hsqrt_c hsqrt_ne).sub (hsqrt_c.div_const _)).congr fun ⟨_, _⟩ => rfl

/-- **Exact Analytic Ground-State Orthogonality of `centeredBistochasticKernel`**:
For every `x ∈ S`, `∫ y, M°_K(x, y) * √(d_K(y) / W₂) dμ(y) = 0`. -/
theorem integral_centeredBistochasticKernel_mul_sqrt_marginal_eq_zero
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (x : S) :
    let d := squaredKernelDegree μ K
    let W₂ := ∫ u : S, d u ∂μ
    (∫ y : S, centeredBistochasticKernel μ K x y * Real.sqrt (d y / W₂) ∂μ) = 0 := by
  intro d W₂
  have hd_c : Continuous d := continuous_squaredKernelDegree μ hK_c
  have hd_pos : ∀ u, 0 < d u := squaredKernelDegree_pos μ hK_c hK_pos
  have hW₂_pos : 0 < W₂ := by
    obtain ⟨um, _, hum⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hd_c.continuousOn
    have hle : (∫ _u : S, d um ∂μ) ≤ W₂ :=
      integral_mono (integrable_const _)
        (hd_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u => hum (Set.mem_univ u))
    have hc : (∫ _u : S, d um ∂μ) = d um := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (hd_pos um) (hc ▸ hle)
  have hpt : ∀ y : S,
      centeredBistochasticKernel μ K x y * Real.sqrt (d y / W₂) =
        (Real.sqrt (d x) * Real.sqrt W₂)⁻¹ * (K x y) ^ 2 -
          (Real.sqrt (d x) / ((Real.sqrt W₂) ^ 3)) * d y := by
    intro y
    unfold centeredBistochasticKernel
    change ((K x y) ^ 2 / Real.sqrt (d x * d y) - Real.sqrt (d x * d y) / W₂) *
      Real.sqrt (d y / W₂) = _
    rw [Real.sqrt_mul (le_of_lt (hd_pos x)), Real.sqrt_div (le_of_lt (hd_pos y))]
    have hdx : Real.sqrt (d x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos x))
    have hdy : Real.sqrt (d y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos y))
    have hsw : Real.sqrt W₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW₂_pos)
    have hdy_sq : Real.sqrt (d y) * Real.sqrt (d y) = d y :=
      Real.mul_self_sqrt (le_of_lt (hd_pos y))
    have hsw_sq : Real.sqrt W₂ * Real.sqrt W₂ = W₂ :=
      Real.mul_self_sqrt (le_of_lt hW₂_pos)
    field_simp [hdx, hdy, hsw, ne_of_gt hW₂_pos]
    rw [Real.sq_sqrt (le_of_lt (hd_pos y)), Real.sq_sqrt (le_of_lt hW₂_pos)]
    ring
  have hK_x_int : Integrable (fun y : S => (K x y) ^ 2) μ :=
    (((hK_c.comp (continuous_const.prodMk continuous_id)).pow 2).congr
      fun _ => rfl).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd_int : Integrable d μ :=
    hd_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hpt]
  rw [integral_sub (hK_x_int.const_mul _) (hd_int.const_mul _),
    integral_const_mul, integral_const_mul]
  change (Real.sqrt (d x) * Real.sqrt W₂)⁻¹ * d x -
    (Real.sqrt (d x) / ((Real.sqrt W₂) ^ 3)) * W₂ = 0
  have hdx : Real.sqrt (d x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hd_pos x))
  have hsw : Real.sqrt W₂ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hW₂_pos)
  have hdx_sq : Real.sqrt (d x) * Real.sqrt (d x) = d x :=
    Real.mul_self_sqrt (le_of_lt (hd_pos x))
  have hsw_sq : Real.sqrt W₂ * Real.sqrt W₂ = W₂ :=
    Real.mul_self_sqrt (le_of_lt hW₂_pos)
  field_simp [hdx, hsw]
  nlinarith [hdx_sq, hsw_sq]

/-- **Exact Hilbert–Schmidt Identity for Pearson `χ²(p ‖ π ⊗ π)`**:
`∫∫ (p(x, y) - π(x) π(y))² / (π(x) π(y)) dμ(x) dμ(y) = ∫∫ M°_K(x, y)² dμ(x) dμ(y)`. -/
theorem chiSq_squaredKernel_eq_integral_centeredBistochasticKernel_sq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    {K : S → S → ℝ} (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) :
    let d := squaredKernelDegree μ K
    let W₂ := ∫ u : S, d u ∂μ
    let p : S → S → ℝ := fun x y => (K x y) ^ 2 / W₂
    let π : S → ℝ := fun x => ∫ y, p x y ∂μ
    (∫ x : S, ∫ y : S, (p x y - π x * π y) ^ 2 / (π x * π y) ∂μ ∂μ) =
      ∫ x : S, ∫ y : S, (centeredBistochasticKernel μ K x y) ^ 2 ∂μ ∂μ := by
  intro d W₂ p π
  have hd_c : Continuous d := continuous_squaredKernelDegree μ hK_c
  have hd_pos : ∀ u, 0 < d u := squaredKernelDegree_pos μ hK_c hK_pos
  have hW₂_pos : 0 < W₂ := by
    obtain ⟨um, _, hum⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hd_c.continuousOn
    have hle : (∫ _u : S, d um ∂μ) ≤ W₂ :=
      integral_mono (integrable_const _)
        (hd_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u => hum (Set.mem_univ u))
    have hc : (∫ _u : S, d um ∂μ) = d um := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (hd_pos um) (hc ▸ hle)
  have hπ_eq : ∀ x : S, π x = d x / W₂ := fun x => by
    dsimp only [π, p, d]
    exact MeasureTheory.integral_div W₂ (fun y => (K x y) ^ 2)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [p]
  rw [hπ_eq x, hπ_eq y]
  unfold centeredBistochasticKernel
  change ((K x y) ^ 2 / W₂ - d x / W₂ * (d y / W₂)) ^ 2 / (d x / W₂ * (d y / W₂)) =
    ((K x y) ^ 2 / Real.sqrt (d x * d y) - Real.sqrt (d x * d y) / W₂) ^ 2
  have hprod_nn : 0 ≤ d x * d y := le_of_lt (mul_pos (hd_pos x) (hd_pos y))
  have hsqrt_ne : Real.sqrt (d x * d y) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (mul_pos (hd_pos x) (hd_pos y)))
  have hdx_ne : d x ≠ 0 := ne_of_gt (hd_pos x)
  have hdy_ne : d y ≠ 0 := ne_of_gt (hd_pos y)
  have hW₂_ne : W₂ ≠ 0 := ne_of_gt hW₂_pos
  field_simp [hsqrt_ne, hdx_ne, hdy_ne, hW₂_ne]
  rw [Real.sq_sqrt hprod_nn]
  ring

/-- **General Symmetric-Kernel Partition-Defect Upper Bound via Pearson `χ²` / Bistochastic HS Norm**:
`log(∫∫ K²) - (1 / 2) log(∫∫ (K ⋆ K)²) ≤ log(1 + ∫∫ M°_K(x, y)²)`. -/
theorem symmetricKernel_partitionDefect_le_log_one_add_bistochastic_hs_sq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [Nonempty S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y) (hK_symm : ∀ x y, K x y = K y x) :
    let T₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let T₄ := ∫ x, ∫ z, (kernelCompose μ K K x z) ^ 2 ∂μ ∂μ
    Real.log T₂ - (1 / 2 : ℝ) * Real.log T₄ ≤
      Real.log (1 + ∫ x, ∫ y, (centeredBistochasticKernel μ K x y) ^ 2 ∂μ ∂μ) := by
  intro T₂ T₄
  have hmi := symmetricKernel_partitionDefect_le_mutualInfo
    (μ := μ) (K := K) hK_c hK_pos hK_symm
  dsimp only at hmi
  let d := squaredKernelDegree μ K
  have hd_c : Continuous d := continuous_squaredKernelDegree μ hK_c
  have hd_pos : ∀ u, 0 < d u := squaredKernelDegree_pos μ hK_c hK_pos
  have hT₂_pos : 0 < T₂ := by
    change 0 < ∫ x, d x ∂μ
    obtain ⟨um, _, hum⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set S).Nonempty) hd_c.continuousOn
    have hle : (∫ _u : S, d um ∂μ) ≤ ∫ u, d u ∂μ :=
      integral_mono (integrable_const _)
        (hd_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun u => hum (Set.mem_univ u))
    have hc : (∫ _u : S, d um ∂μ) = d um := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (hd_pos um) (hc ▸ hle)
  let p : S × S → ℝ := fun q => (K q.1 q.2) ^ 2 / T₂
  let π : S → ℝ := fun x => ∫ y, (K x y) ^ 2 / T₂ ∂μ
  let q_prod : S × S → ℝ := fun q => π q.1 * π q.2
  have hπ_eq : ∀ x, π x = d x / T₂ := fun x => MeasureTheory.integral_div T₂ (fun y => (K x y) ^ 2)
  have hπ_c : Continuous π := by
    have h1 : π = fun x => d x / T₂ := funext hπ_eq
    rw [h1]; exact hd_c.div_const T₂
  have hπ_pos : ∀ x, 0 < π x := fun x => by rw [hπ_eq x]; exact div_pos (hd_pos x) hT₂_pos
  have hp_c : Continuous p := ((hK_c.pow 2).div_const T₂).congr fun ⟨_, _⟩ => rfl
  have hq_c : Continuous q_prod := (hπ_c.comp continuous_fst).mul (hπ_c.comp continuous_snd)
  have hp_pos : ∀ q, 0 < p q := fun q => div_pos (sq_pos_of_pos (hK_pos q.1 q.2)) hT₂_pos
  have hq_pos : ∀ q, 0 < q_prod q := fun q => mul_pos (hπ_pos q.1) (hπ_pos q.2)
  have hp_int : (∫ q, p q ∂(μ.prod μ)) = 1 := by
    rw [MeasureTheory.integral_prod (μ := μ) (ν := μ) p
      (hp_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    dsimp only [p]
    simp_rw [MeasureTheory.integral_div T₂]
    exact div_self (ne_of_gt hT₂_pos)
  have hπ_int : (∫ x, π x ∂μ) = 1 := by
    simp_rw [hπ_eq]
    rw [MeasureTheory.integral_div T₂]
    exact div_self (ne_of_gt hT₂_pos)
  have hq_int : (∫ q, q_prod q ∂(μ.prod μ)) = 1 := by
    dsimp only [q_prod]
    rw [MeasureTheory.integral_prod_mul (μ := μ) (ν := μ) π π, hπ_int, mul_one]
  have hkl_prod : (∫ x, ∫ y, ((K x y) ^ 2 / T₂) *
      Real.log (((K x y) ^ 2 / T₂) / (π x * π y)) ∂μ ∂μ) =
      ∫ q, p q * Real.log (p q / q_prod q) ∂(μ.prod μ) := by
    have hkl_c : Continuous (fun q : S × S => p q * Real.log (p q / q_prod q)) :=
      hp_c.mul ((hp_c.div hq_c fun q => ne_of_gt (hq_pos q)).log
        fun q => ne_of_gt (div_pos (hp_pos q) (hq_pos q)))
    exact (MeasureTheory.integral_prod (μ := μ) (ν := μ)
      (fun q => p q * Real.log (p q / q_prod q))
      (hkl_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hchi_prod : (∫ q, (p q - q_prod q) ^ 2 / q_prod q ∂(μ.prod μ)) =
      ∫ x, ∫ y, (centeredBistochasticKernel μ K x y) ^ 2 ∂μ ∂μ := by
    have hchi_c : Continuous (fun q : S × S => (p q - q_prod q) ^ 2 / q_prod q) :=
      ((hp_c.sub hq_c).pow 2).div hq_c fun q => ne_of_gt (hq_pos q)
    rw [MeasureTheory.integral_prod (μ := μ) (ν := μ)
      (fun q => (p q - q_prod q) ^ 2 / q_prod q)
      (hchi_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact chiSq_squaredKernel_eq_integral_centeredBistochasticKernel_sq μ hK_c hK_pos
  have hkl_le := klDivergence_le_log_one_add_chiSq (μ.prod μ) hp_c hq_c hp_pos hq_pos hp_int hq_int
  rw [← hkl_prod, hchi_prod] at hkl_le
  exact le_trans hmi hkl_le


/-! ## Section 3: UV-Finite Two-Sector Rényi-2 / Pearson-`χ²` Master Criterion for `a_N(2m; β) < 1 / 100` -/

/-- **Zero-Flux Temporal Defect Upper Bound via Reduced-Loop Bistochastic Hilbert–Schmidt Norm**:
`d^{(0)}_{N, b}(2m; β) ≤ log(1 + ∫∫ M°_{K_red^{(0)}}(w₀, w₁)²)`. -/
theorem zeroFluxTemporalDefect_le_log_one_add_bistochastic_hs_sq
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ) :
    zeroFluxTemporalDefect N b m β ≤
      Real.log (1 + ∫ w₀ : CombLoop3DConfig N b, ∫ w₁ : CombLoop3DConfig N b,
        (centeredBistochasticKernel (combLoopHaar N b)
          (zeroFluxReducedLoopKernel N b m β) w₀ w₁) ^ 2
        ∂(combLoopHaar N b) ∂(combLoopHaar N b)) := by
  unfold zeroFluxTemporalDefect
  rw [zeroFluxPartitionFunction_eq_integral_reducedLoopKernel_sq N b m β,
    zeroFluxPartitionFunction_two_mul_eq_integral_compose_sq N b m β]
  exact symmetricKernel_partitionDefect_le_log_one_add_bistochastic_hs_sq
    (combLoopHaar N b) (zeroFluxReducedLoopKernel N b m β)
    (continuous_zeroFluxReducedLoopKernel N b m β)
    (zeroFluxReducedLoopKernel_pos N b m β)
    (zeroFluxReducedLoopKernel_symm N b m β)

/-- **Unconditional Two-Sector Rényi-2 / Pearson-`χ²` Master Bound for `a_N(2m; β)`**:
`a_N(2m; β) ≤ log(Z_N / Z_N^{(0)}) + log(1 + χ²(p_red^{(0)} ‖ π_red ⊗ π_red))`
with `χ²(p_red^{(0)} ‖ π_red ⊗ π_red) = ∫∫ M°_{K_red^{(0)}}(w₀, w₁)²`. -/
theorem singleTorusPartitionDefect_even_le_centerTwist_add_log_one_add_zeroFluxLoopChiSq
    (N m : ℕ) [NeZero N] [NeZero m] (β : ℝ) :
    singleTorusPartitionDefect N (2 * m) β ≤
      Real.log (partitionFunction N (halfTorusDim (2 * m)) β /
        zeroFluxPartitionFunction N (2 * m) m β) +
      Real.log (1 + ∫ w₀ : CombLoop3DConfig N (2 * m), ∫ w₁ : CombLoop3DConfig N (2 * m),
        (centeredBistochasticKernel (combLoopHaar N (2 * m))
          (zeroFluxReducedLoopKernel N (2 * m) m β) w₀ w₁) ^ 2
        ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m))) :=
  le_trans (singleTorusPartitionDefect_even_le_centerTwist_add_zeroFluxTemporalDefect N m β)
    (add_le_add le_rfl
      (zeroFluxTemporalDefect_le_log_one_add_bistochastic_hs_sq N (2 * m) m β))

/-- **UV-Finite Two-Sector Pearson-`χ²` Sufficient Criterion for `a_N(2m; β) < 1 / 100`**:
Eliminates the `√χ²` Cauchy–Schwarz loss: if
1. `(249 / 250) Z_N(2m, (4m)³; β) ≤ Z_N^{twist = z}(2m, (4m)³; β)` for every `z ∈ ℤ_N³`, and
2. `χ²(p_red^{(0)} ‖ π_red ⊗ π_red) = ∫∫ M°_{K_red^{(0)}}(w₀, w₁)² ≤ 29 / 5000` (`= 0.0058`,
   satisfied by the 4D `[L, (2L)³]` color-singlet Haar–Mehler benchmark `0.005676` at `μ = 7.0`),
then `singleTorusPartitionDefect N (2 * m) β < 1 / 100`. -/
theorem singleTorusPartitionDefect_even_lt_one_hundredth_of_centerTwist_and_zeroFluxLoop_chiSq
    (N m : ℕ) [NeZero N] [NeZero m] (β : ℝ)
    (htwist : ∀ z : (Fin 3 → ZMod N),
      (249 / 250 : ℝ) * partitionFunction N (halfTorusDim (2 * m)) β ≤
        twistedKChordTwoPartitionFunction N (2 * m) m β z)
    (hchi : (∫ w₀ : CombLoop3DConfig N (2 * m), ∫ w₁ : CombLoop3DConfig N (2 * m),
        (centeredBistochasticKernel (combLoopHaar N (2 * m))
          (zeroFluxReducedLoopKernel N (2 * m) m β) w₀ w₁) ^ 2
        ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m))) ≤ 29 / 5000) :
    singleTorusPartitionDefect N (2 * m) β < 1 / 100 := by
  set Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
  set W₂ := zeroFluxPartitionFunction N (2 * m) m β
  set χ₂ := ∫ w₀ : CombLoop3DConfig N (2 * m), ∫ w₁ : CombLoop3DConfig N (2 * m),
      (centeredBistochasticKernel (combLoopHaar N (2 * m))
        (zeroFluxReducedLoopKernel N (2 * m) m β) w₀ w₁) ^ 2
      ∂(combLoopHaar N (2 * m)) ∂(combLoopHaar N (2 * m))
  have hZ₂_pos : 0 < Z₂ := partitionFunction_pos N (halfTorusDim (2 * m)) β
  have hW₂_pos : 0 < W₂ := zeroFluxPartitionFunction_pos N (2 * m) m β
  have hχ_nn : 0 ≤ χ₂ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) 3
  have hcard : (Fintype.card (Fin 3 → ZMod N) : ℝ) = (N : ℝ) ^ 3 := by
    rw [Fintype.card_pi]; simp [ZMod.card, pow_three]
  have hW₂_ge : (249 / 250 : ℝ) * Z₂ ≤ W₂ := by
    dsimp only [W₂, zeroFluxPartitionFunction]
    have hsum : (N : ℝ) ^ 3 * ((249 / 250 : ℝ) * Z₂) ≤
        ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z := by
      calc (N : ℝ) ^ 3 * ((249 / 250 : ℝ) * Z₂)
          = ∑ _z : (Fin 3 → ZMod N), (249 / 250 : ℝ) * Z₂ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        _ ≤ ∑ z : (Fin 3 → ZMod N), twistedKChordTwoPartitionFunction N (2 * m) m β z :=
              Finset.sum_le_sum fun z _ => htwist z
    calc (249 / 250 : ℝ) * Z₂
        = ((N : ℝ) ^ 3)⁻¹ * ((N : ℝ) ^ 3 * ((249 / 250 : ℝ) * Z₂)) :=
          (inv_mul_cancel_left₀ (ne_of_gt hN_pos) _).symm
      _ ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ z, twistedKChordTwoPartitionFunction N (2 * m) m β z :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hN_pos))
  have hratio_le : Z₂ / W₂ ≤ 250 / 249 := by
    rw [div_le_div_iff₀ hW₂_pos (by norm_num : (0 : ℝ) < 249)]
    linarith
  have hlog1 : Real.log (Z₂ / W₂) ≤ Real.log (250 / 249) :=
    Real.log_le_log (div_pos hZ₂_pos hW₂_pos) hratio_le
  have hlog2 : Real.log (1 + χ₂) ≤ Real.log (1 + 29 / 5000) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsum_log : Real.log (250 / 249) + Real.log (1 + 29 / 5000) < 1 / 100 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    have hmul_eq : (250 / 249 : ℝ) * (1 + 29 / 5000) = 5029 / 4980 := by norm_num
    rw [hmul_eq]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5029 / 4980)
    linarith
  have hmaster :=
    singleTorusPartitionDefect_even_le_centerTwist_add_log_one_add_zeroFluxLoopChiSq N m β
  exact lt_of_le_of_lt (le_trans hmaster (add_le_add hlog1 hlog2)) hsum_log


/-! ## Section 4: Non-Perturbative `Ad(SU(N)) × Ad(SU(N))` Basepoint Invariance & Exact Annihilation of the Entire Linear 1-Gluon Space by `centeredBistochasticKernel` -/

@[simp]
lemma combLoopConj_one {N b : ℕ} (w : CombLoop3DConfig N b) :
    combLoopConj (1 : SUN N) w = w := by
  funext e
  unfold combLoopConj
  simp

/-- `combLoopConj g` as a `MeasurableEquiv` on `CombLoop3DConfig N b`. -/
noncomputable def combLoopConjMeasurableEquiv {N b : ℕ} (g : SUN N) :
    CombLoop3DConfig N b ≃ᵐ CombLoop3DConfig N b :=
  MeasurableEquiv.piCongrRight fun _ => sunBilateralMeasurableEquiv g g

@[simp]
lemma combLoopConjMeasurableEquiv_apply {N b : ℕ} (g : SUN N) (w : CombLoop3DConfig N b) :
    combLoopConjMeasurableEquiv g w = combLoopConj g w := by
  funext e
  unfold combLoopConjMeasurableEquiv combLoopConj
  exact sunBilateralMeasurableEquiv_apply g g (w e)

theorem continuous_combLoopConj {N b : ℕ} (g : SUN N) :
    Continuous (combLoopConj (N := N) (b := b) g) := by
  unfold combLoopConj
  exact continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

/-- **Haar-Measure Preservation of Diagonal Basepoint Conjugation `combLoopConj g`**:
`w ↦ g w g⁻¹` preserves `combLoopHaar N b` on `(SU(N))^{2(2b)³ + 1}` for every `g ∈ SU(N)`. -/
theorem measurePreserving_combLoopConj
    {N b : ℕ} [NeZero b] (g : SUN N) :
    MeasurePreserving (combLoopConj (N := N) (b := b) g)
      (combLoopHaar N b) (combLoopHaar N b) := by
  have hmp : MeasurePreserving (combLoopConjMeasurableEquiv (N := N) (b := b) g)
      (Measure.pi fun _ : CombLoop3DLink b => sunHaar N)
      (Measure.pi fun _ : CombLoop3DLink b => sunHaar N) :=
    MeasureTheory.measurePreserving_pi _ _
      (fun _ => measurePreserving_sunBilateralMeasurableEquiv g g)
  have hcoe : (⇑(combLoopConjMeasurableEquiv (N := N) (b := b) g)) = combLoopConj g := by
    funext w; exact combLoopConjMeasurableEquiv_apply g w
  rw [hcoe] at hmp
  exact hmp

theorem squaredKernelDegree_zeroFluxReducedLoop_combLoopConj
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (g : SUN N) (w : CombLoop3DConfig N b) :
    squaredKernelDegree (combLoopHaar N b) (zeroFluxReducedLoopKernel N b m β)
        (combLoopConj g w) =
      squaredKernelDegree (combLoopHaar N b) (zeroFluxReducedLoopKernel N b m β) w := by
  unfold squaredKernelDegree
  refine integral_congr_ae (Filter.Eventually.of_forall fun w₁ => ?_)
  dsimp only
  have h1 : zeroFluxReducedLoopKernel N b m β (combLoopConj g w) w₁ =
      zeroFluxReducedLoopKernel N b m β w w₁ := by
    conv_lhs => rw [← combLoopConj_one w₁]
    exact zeroFluxReducedLoopKernel_basepointConj N b m β g 1 w w₁
  rw [h1]

/-- **Independent Two-Slice Basepoint `Ad(SU(N)) × Ad(SU(N))` Invariance of
`centeredBistochasticKernel` on the Zero-Flux Loop Manifold**:
`M°_{K_red^{(0)}}(g₀ w₀ g₀⁻¹, g₁ w₁ g₁⁻¹) = M°_{K_red^{(0)}}(w₀, w₁)` for all independent
`g₀, g₁ ∈ SU(N)`. -/
theorem centeredBistochasticKernel_zeroFluxReducedLoop_combLoopConj
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (g₀ g₁ : SUN N) (w₀ w₁ : CombLoop3DConfig N b) :
    centeredBistochasticKernel (combLoopHaar N b) (zeroFluxReducedLoopKernel N b m β)
        (combLoopConj g₀ w₀) (combLoopConj g₁ w₁) =
      centeredBistochasticKernel (combLoopHaar N b) (zeroFluxReducedLoopKernel N b m β)
        w₀ w₁ := by
  unfold centeredBistochasticKernel
  dsimp only
  rw [zeroFluxReducedLoopKernel_basepointConj N b m β g₀ g₁ w₀ w₁,
    squaredKernelDegree_zeroFluxReducedLoop_combLoopConj N b m β g₀ w₀,
    squaredKernelDegree_zeroFluxReducedLoop_combLoopConj N b m β g₁ w₁]

/-- Real-valued linear 1-gluon loop probe `Φ_C(w) = ∑_e Re Tr(C_e * W_e)` on `(SU(N))^{2(2b)³ + 1}`. -/
def linearLoopTraceProbe {N b : ℕ} [NeZero b]
    (C : CombLoop3DLink b → Matrix (Fin N) (Fin N) ℂ)
    (w : CombLoop3DConfig N b) : ℝ :=
  ∑ e : CombLoop3DLink b, ((C e * (w e).1).trace).re

theorem continuous_linearLoopTraceProbe {N b : ℕ} [NeZero b]
    (C : CombLoop3DLink b → Matrix (Fin N) (Fin N) ℂ) :
    Continuous (linearLoopTraceProbe C) := by
  unfold linearLoopTraceProbe
  refine continuous_finsetSum Finset.univ fun e _ => ?_
  have hW : Continuous (fun w : CombLoop3DConfig N b => (w e).1) :=
    continuous_subtype_val.comp (continuous_apply e)
  have hmul : Continuous (fun w : CombLoop3DConfig N b => C e * (w e).1) :=
    continuous_const.matrix_mul hW
  have htr : Continuous (fun w : CombLoop3DConfig N b => (C e * (w e).1).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).comp ((continuous_apply i).comp hmul)
  exact Complex.continuous_re.comp htr

lemma integral_sunHaar_re_trace_mul_conj_eq_zero
    {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (hC : C.trace = 0) (W : SUN N) :
    (∫ g : SUN N, ((C * (g * W * g⁻¹).1).trace).re ∂(sunHaar N)) = 0 := by
  have hcyc : ∀ g : SUN N,
      (C * (g * W * g⁻¹).1).trace = (W.1 * sunAdjoint g⁻¹ C).trace := by
    intro g
    have hval : (g * W * g⁻¹).1 = g.1 * W.1 * (g⁻¹).1 := rfl
    rw [hval]
    have hassoc1 : C * (g.1 * W.1 * (g⁻¹).1) = (C * g.1) * (W.1 * (g⁻¹).1) := by
      simp [Matrix.mul_assoc]
    have hassoc2 : (W.1 * (g⁻¹).1) * (C * g.1) = W.1 * ((g⁻¹).1 * C * g.1) := by
      simp [Matrix.mul_assoc]
    have hadj : sunAdjoint g⁻¹ C = (g⁻¹).1 * C * g.1 := by
      unfold sunAdjoint
      rw [inv_inv]
    rw [hassoc1, Matrix.trace_mul_comm, hassoc2, hadj]
  have hf_c : Continuous (fun g : SUN N => (C * (g * W * g⁻¹).1).trace) := by
    have hconj : Continuous (fun g : SUN N => C * (g * W * g⁻¹).1) :=
      continuous_const.matrix_mul
        (continuous_subtype_val.comp
          ((continuous_id.mul continuous_const).mul continuous_inv))
    simp only [Matrix.trace, Matrix.diag_apply]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (continuous_apply i).comp ((continuous_apply i).comp hconj)
  have hf_int : Integrable (fun g : SUN N => (C * (g * W * g⁻¹).1).trace) (sunHaar N) :=
    hf_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ g : SUN N, ((C * (g * W * g⁻¹).1).trace).re ∂(sunHaar N)) =
      (∫ g : SUN N, (C * (g * W * g⁻¹).1).trace ∂(sunHaar N)).re :=
    Complex.reCLM.integral_comp_comm hf_int
  rw [hre]
  simp_rw [hcyc]
  rw [MeasureTheory.integral_inv_eq_self (fun g : SUN N => (W.1 * sunAdjoint g C).trace) (sunHaar N),
    integral_sunHaar_trace_mul_sunAdjoint_eq_zero W.1 C hC, Complex.zero_re]

/-- **Non-Perturbative `Ad(SU(N))` Annihilation of All Linear 1-Gluon Modes by
`centeredBistochasticKernel`**:
For every traceless coefficient family `C : CombLoop3DLink b → Matrix (Fin N) (Fin N) ℂ`
(`∀ e, (C e).trace = 0`, spanning the full `2(N² - 1)(2(2b)³ + 1)`-dimensional linear `𝔰𝔲(N)`
1-gluon coordinate space on the reduced 3D loop manifold), every `β ∈ ℝ`, and every `w₀`,
`∫ w₁, M°_{K_red^{(0)}}(w₀, w₁) * Φ_C(w₁) dμ_loop(w₁) = 0` identically. -/
theorem integral_centeredBistochasticKernel_mul_tracelessLoopProbe_eq_zero
    (N b m : ℕ) [NeZero N] [NeZero b] [NeZero m] (β : ℝ)
    (C : CombLoop3DLink b → Matrix (Fin N) (Fin N) ℂ)
    (hC : ∀ e : CombLoop3DLink b, (C e).trace = 0)
    (w₀ : CombLoop3DConfig N b) :
    (∫ w₁ : CombLoop3DConfig N b,
      centeredBistochasticKernel (combLoopHaar N b) (zeroFluxReducedLoopKernel N b m β) w₀ w₁ *
        linearLoopTraceProbe C w₁
      ∂(combLoopHaar N b)) = 0 := by
  let μL := combLoopHaar N b
  let M₀ := centeredBistochasticKernel μL (zeroFluxReducedLoopKernel N b m β)
  have hM_c : Continuous (fun w₁ : CombLoop3DConfig N b => M₀ w₀ w₁) :=
    ((continuous_centeredBistochasticKernel μL
      (continuous_zeroFluxReducedLoopKernel N b m β)
      (zeroFluxReducedLoopKernel_pos N b m β)).comp
      (continuous_const.prodMk continuous_id)).congr fun _ => rfl
  have hΦ_c : Continuous (linearLoopTraceProbe C) := continuous_linearLoopTraceProbe C
  have hinv_g : ∀ g : SUN N,
      (∫ w₁ : CombLoop3DConfig N b, M₀ w₀ w₁ * linearLoopTraceProbe C w₁ ∂μL) =
        ∫ w₁ : CombLoop3DConfig N b,
          M₀ w₀ w₁ * linearLoopTraceProbe C (combLoopConj g w₁) ∂μL := by
    intro g
    have hsub := (mp_integral_comp_cont (measurePreserving_combLoopConj (N := N) (b := b) g)
      (g := fun w₁ => M₀ w₀ w₁ * linearLoopTraceProbe C w₁)
      ((hM_c.mul hΦ_c).congr fun _ => rfl)).symm
    rw [hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w₁ => ?_)
    dsimp only [M₀]
    have hM_eq : centeredBistochasticKernel μL (zeroFluxReducedLoopKernel N b m β)
        w₀ (combLoopConj g w₁) =
        centeredBistochasticKernel μL (zeroFluxReducedLoopKernel N b m β) w₀ w₁ := by
      conv_lhs => rw [← combLoopConj_one w₀]
      exact centeredBistochasticKernel_zeroFluxReducedLoop_combLoopConj N b m β 1 g w₀ w₁
    rw [hM_eq]
  set I₀ : ℝ := ∫ w₁ : CombLoop3DConfig N b, M₀ w₀ w₁ * linearLoopTraceProbe C w₁ ∂μL
  have havg : I₀ = ∫ g : SUN N,
      (∫ w₁ : CombLoop3DConfig N b,
        M₀ w₀ w₁ * linearLoopTraceProbe C (combLoopConj g w₁) ∂μL) ∂(sunHaar N) := by
    simp_rw [← hinv_g]
    simp [Measure.real, measure_univ]
  have hprod_c : Continuous (fun p : SUN N × CombLoop3DConfig N b =>
      M₀ w₀ p.2 * linearLoopTraceProbe C (combLoopConj p.1 p.2)) := by
    have hconj_p : Continuous (fun p : SUN N × CombLoop3DConfig N b => combLoopConj p.1 p.2) := by
      unfold combLoopConj
      refine continuous_pi fun e => ?_
      have hc1 : Continuous (fun p : SUN N × CombLoop3DConfig N b => p.1) := continuous_fst
      have hc2 : Continuous (fun p : SUN N × CombLoop3DConfig N b => p.2 e) :=
        (continuous_apply e).comp continuous_snd
      have hc3 : Continuous (fun p : SUN N × CombLoop3DConfig N b => p.1⁻¹) := continuous_fst.inv
      exact (hc1.mul hc2).mul hc3
    exact (hM_c.comp continuous_snd).mul (hΦ_c.comp hconj_p)
  rw [havg, MeasureTheory.integral_integral_swap
    (hprod_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w₁ => ?_)
  simp only [Pi.zero_apply]
  rw [integral_const_mul]
  have hΦ_zero : (∫ g : SUN N, linearLoopTraceProbe C (combLoopConj g w₁) ∂(sunHaar N)) = 0 := by
    unfold linearLoopTraceProbe combLoopConj
    have hterm_int : ∀ e : CombLoop3DLink b,
        Integrable (fun g : SUN N => ((C e * (g * w₁ e * g⁻¹).1).trace).re) (sunHaar N) := by
      intro e
      have hc : Continuous (fun g : SUN N => ((C e * (g * w₁ e * g⁻¹).1).trace).re) := by
        have hmat : Continuous (fun g : SUN N => C e * (g * w₁ e * g⁻¹).1) :=
          continuous_const.matrix_mul
            (continuous_subtype_val.comp
              ((continuous_id.mul continuous_const).mul continuous_inv))
        have htr : Continuous (fun g : SUN N => (C e * (g * w₁ e * g⁻¹).1).trace) := by
          simp only [Matrix.trace, Matrix.diag_apply]
          refine continuous_finsetSum Finset.univ fun i _ => ?_
          exact (continuous_apply i).comp ((continuous_apply i).comp hmat)
        exact Complex.continuous_re.comp htr
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ
      (f := fun (e : CombLoop3DLink b) (g : SUN N) => ((C e * (g * w₁ e * g⁻¹).1).trace).re)
      (fun e _ => hterm_int e)]
    refine Finset.sum_eq_zero fun e _ => ?_
    exact integral_sunHaar_re_trace_mul_conj_eq_zero (C e) (hC e) (w₁ e)
  rw [hΦ_zero, mul_zero]

end TruthMines.YangMills4DMassGap
