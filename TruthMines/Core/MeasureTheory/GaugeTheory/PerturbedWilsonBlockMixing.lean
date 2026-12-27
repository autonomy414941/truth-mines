module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath

/-!
# `(SSB)` Perturbed Local Gibbs Measure Class `𝒞(b)`, Multiplicative Seam Decorrelation, and Temporal Thick-Slab Geometry

Aligns the Gear-3 finite-volume block-mixing bridge on `[1.04, b_c]` with the ball-invariant step
`(SSB)` measure class `𝒞(b)` (`descent-beta-star-explicit.md`) and the two-replica seam
Bhattacharyya denominator condition (`replica-seam-transfer.md`, `RT-11`):

1. **`(SSB)` Perturbed Local Gibbs Laws `𝒞(b)` (`perturbedWeight`, `perturbedPartition`,
   `perturbedWilsonMeasure`)**:
   Positive local Gibbs probability measures on `GaugeConfig N L` with unnormalized density
   `(∏ p, χ p U) * exp (- wilsonAction b U - ∑ x, a x U)`, supporting continuous gauge-invariant
   plaquette cutoffs `χ p ≥ 0` that may vanish outside an identity neighborhood (`∀ p, 0 < χ p 1`),
   together with smooth exponential-perturbation block conditional expectations
   `expPerturbedBlockHeatBath` satisfying exact DLR stationarity, `L²` self-adjointness,
   contraction, and alternating-block covariance decay.
2. **Multiplicative Log-Weight Truncation Stability on `𝒞(b)`
   (`perturbedPartition_truncation_bounds`, `integral_perturbedWilsonMeasure_truncation_bounds`,
   `seam_correlation_ratio_truncation_bounds`)**:
   Truncating long-range rooted corrections `a_x ↦ a_x^{(R)}` with log-action error `≤ ε` on the
   admissible cutoff support `{ ∏ p, χ p U ≠ 0 }` preserves all nonnegative expectations—and in
   particular exponentially small two-replica seam overlaps `μ₀ = 𝔼[g]`—up to multiplicative
   factors `exp (±2 ε)` (and `𝔼[g₁ g₂] / (𝔼[g₁] 𝔼[g₂])` up to `exp (±6 ε)`), completely avoiding
   additive `O(ε) / μ₀²` blowup.
3. **Seam-Conditioned Multiplicative Decorrelation & Two-Replica Doubling Ratio Without
   Bhattacharyya Volume Blowup (`multiplicative_seam_ratio_bound`,
   `seam_doubling_bound_of_multiplicative_decorrelation`,
   `abs_cov_le_mul_means_of_conditional_log_osc`,
   `abs_cov_perturbedWilsonMeasure_le_mul_means_of_truncation`)**:
   Resolves the `RT-11` Bhattacharyya denominator condition: under multiplicative seam
   decorrelation `|t - u * v| ≤ δ₀ * (u * v)` and `|t' - u' * v'| ≤ δ₁ * (u' * v')`, the
   exponentially small seam overlap `u * v = μ₀² ~ exp (-2 σ M³)` cancels identically to give
   `|1 - r| ≤ (δ₀ + δ₁) / (1 - δ₀)` and `A ≤ (1 + (δ₀ + δ₁) / (1 - 2 δ₀ - δ₁)) B`, and bounded
   log-oscillation `≤ η` across a separating mid-cut collar yields multiplicative decorrelation
   with `δ = exp (η + 6 ε) - 1`.
4. **Boundary-Free Periodic Temporal Thick-Slab Geometry (`temporalStarBlock`, `TimeSeparated`,
   `plaquetteSeparated_temporalStarBlock`, `collarLinks_temporalStarBlock_spatial`)**:
   Concrete realization of `starLinks` for full-spatial periodic temporal slabs, proving exact
   interior `SU(N)` gauge invariance, `PlaquetteSeparated` decoupling across a single frozen
   spatial slice, and pure spatial-slice collar localization (zero lateral spatial wall).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal

/-! ## Section 1: `(SSB)` Perturbed Local Gibbs Measure Class `𝒞(b)` -/

/-- Unnormalized density `(∏ p, χ p U) * exp (- wilsonAction b U - ∑ x, a x U)` of a local law in
the `(SSB)` perturbed measure class `𝒞(b)`. -/
def perturbedWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (χ : Plaquette4D L → GaugeConfig N L → ℝ)
    (a : Site4D L → GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (∏ p : Plaquette4D L, χ p U) *
    Real.exp (-wilsonAction b U - ∑ x : Site4D L, a x U)

@[simp]
theorem perturbedWeight_trivial {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (U : GaugeConfig N L) :
    perturbedWeight b (fun _ _ => (1 : ℝ)) (fun _ _ => (0 : ℝ)) U = boltzmannWeight b U := by
  simp [perturbedWeight, boltzmannWeight]

theorem perturbedWeight_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_nn : ∀ p U, 0 ≤ χ p U) (a : Site4D L → GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) :
    0 ≤ perturbedWeight b χ a U :=
  mul_nonneg (Finset.prod_nonneg fun p _ => hχ_nn p U) (Real.exp_pos _).le

theorem continuous_perturbedWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ : ∀ p, Continuous (χ p)) {a : Site4D L → GaugeConfig N L → ℝ}
    (ha : ∀ x, Continuous (a x)) :
    Continuous (perturbedWeight b χ a) := by
  unfold perturbedWeight
  refine (continuous_finsetProd Finset.univ fun p _ => hχ p).mul ?_
  exact Real.continuous_exp.comp
    ((continuous_wilsonAction b).neg.sub (continuous_finsetSum Finset.univ fun x _ => ha x))

theorem perturbedWeight_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ : ∀ p, IsGaugeInvariant (χ p)) {a : Site4D L → GaugeConfig N L → ℝ}
    (ha : ∀ x, IsGaugeInvariant (a x))
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    perturbedWeight b χ a (gaugeTransform g U) = perturbedWeight b χ a U := by
  unfold perturbedWeight
  rw [wilsonAction_gaugeTransform]
  congr 1
  · exact Finset.prod_congr rfl fun p _ => hχ p g U
  · congr 1
    congr 1
    exact Finset.sum_congr rfl fun x _ => ha x g U

/-- Partition function `Z_{N, L}(b, χ, a) = ∫ perturbedWeight b χ a U dμ_Haar(U)`. -/
def perturbedPartition (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) (χ : Plaquette4D L → GaugeConfig N L → ℝ)
    (a : Site4D L → GaugeConfig N L → ℝ) : ℝ :=
  ∫ U : GaugeConfig N L, perturbedWeight b χ a U ∂(configHaar N L)

/-- Every `(SSB)` law whose plaquette cutoffs `χ p ≥ 0` are continuous and strictly positive at the
trivial flat configuration `1 : GaugeConfig N L` (allowing `χ p = 0` outside an identity cap) has
strictly positive partition function `0 < perturbedPartition N L b χ a`. -/
theorem perturbedPartition_pos (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_cont : ∀ p, Continuous (χ p)) (hχ_nn : ∀ p U, 0 ≤ χ p U)
    (hχ_one : ∀ p, 0 < χ p 1)
    {a : Site4D L → GaugeConfig N L → ℝ} (ha_cont : ∀ x, Continuous (a x)) :
    0 < perturbedPartition N L b χ a := by
  set W : GaugeConfig N L → ℝ := perturbedWeight b χ a
  have hW_cont : Continuous W := continuous_perturbedWeight b hχ_cont ha_cont
  have hW_int : Integrable W (configHaar N L) :=
    hW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW1_pos : 0 < W 1 :=
    mul_pos (Finset.prod_pos fun p _ => hχ_one p) (Real.exp_pos _)
  set c : ℝ := W 1 / 2
  have hc_pos : 0 < c := half_pos hW1_pos
  let O : Set (GaugeConfig N L) := { U | c < W U }
  have hO_open : IsOpen O := isOpen_lt continuous_const hW_cont
  have h1O : (1 : GaugeConfig N L) ∈ O := half_lt_self hW1_pos
  have hμO_pos : 0 < (configHaar N L) O :=
    hO_open.measure_pos (configHaar N L) ⟨1, h1O⟩
  have hreal_pos : 0 < (configHaar N L).real O :=
    ENNReal.toReal_pos hμO_pos.ne' (measure_ne_top (configHaar N L) O)
  have hind_int : Integrable (O.indicator fun _ => c) (configHaar N L) :=
    (integrable_const c).indicator hO_open.measurableSet
  have hind_le : ∀ U : GaugeConfig N L, O.indicator (fun _ => c) U ≤ W U := by
    intro U
    by_cases hU : U ∈ O
    · simp only [Set.indicator_of_mem hU]
      exact le_of_lt hU
    · simp only [Set.indicator_of_notMem hU]
      exact perturbedWeight_nonneg b hχ_nn a U
  have hle : ∫ U, O.indicator (fun _ => c) U ∂(configHaar N L) ≤ perturbedPartition N L b χ a :=
    integral_mono hind_int hW_int hind_le
  rw [integral_indicator hO_open.measurableSet, integral_const, smul_eq_mul] at hle
  have hreal_eq : ((configHaar N L).restrict O).real Set.univ = (configHaar N L).real O := by
    simp [Measure.real]
  rw [hreal_eq] at hle
  exact lt_of_lt_of_le (mul_pos hreal_pos hc_pos) hle

/-- Normalized `(SSB)` perturbed Wilson Gibbs probability measure on `GaugeConfig N L`. -/
def perturbedWilsonMeasure (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) (χ : Plaquette4D L → GaugeConfig N L → ℝ)
    (a : Site4D L → GaugeConfig N L → ℝ) : Measure (GaugeConfig N L) :=
  (configHaar N L).withDensity fun U =>
    ENNReal.ofReal (perturbedWeight b χ a U / perturbedPartition N L b χ a)

theorem integral_perturbedWilsonMeasure {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_cont : ∀ p, Continuous (χ p)) (hχ_nn : ∀ p U, 0 ≤ χ p U)
    (hχ_one : ∀ p, 0 < χ p 1)
    {a : Site4D L → GaugeConfig N L → ℝ} (ha_cont : ∀ x, Continuous (a x))
    (F : GaugeConfig N L → ℝ) :
    ∫ U, F U ∂(perturbedWilsonMeasure N L b χ a) =
      (∫ U, perturbedWeight b χ a U * F U ∂(configHaar N L)) /
        perturbedPartition N L b χ a := by
  unfold perturbedWilsonMeasure
  have hZ : 0 < perturbedPartition N L b χ a :=
    perturbedPartition_pos N L b hχ_cont hχ_nn hχ_one ha_cont
  have hd_cont : Continuous (fun U =>
      perturbedWeight b χ a U / perturbedPartition N L b χ a) :=
    (continuous_perturbedWeight b hχ_cont ha_cont).div_const _
  have hd_nn : ∀ U, 0 ≤ perturbedWeight b χ a U / perturbedPartition N L b χ a := fun U =>
    div_nonneg (perturbedWeight_nonneg b hχ_nn a U) hZ.le
  have he : AEMeasurable (fun U =>
      ENNReal.ofReal (perturbedWeight b χ a U / perturbedPartition N L b χ a))
      (configHaar N L) :=
    (ENNReal.continuous_ofReal.comp hd_cont).aemeasurable
  have hlt : ∀ᵐ U ∂(configHaar N L),
      ENNReal.ofReal (perturbedWeight b χ a U / perturbedPartition N L b χ a) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ he hlt]
  simp_rw [ENNReal.toReal_ofReal (hd_nn _), smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]

theorem isProbabilityMeasure_perturbedWilsonMeasure
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_cont : ∀ p, Continuous (χ p)) (hχ_nn : ∀ p U, 0 ≤ χ p U)
    (hχ_one : ∀ p, 0 < χ p 1)
    {a : Site4D L → GaugeConfig N L → ℝ} (ha_cont : ∀ x, Continuous (a x)) :
    IsProbabilityMeasure (perturbedWilsonMeasure N L b χ a) := by
  constructor
  have h1 := integral_perturbedWilsonMeasure (N := N) (L := L) b hχ_cont hχ_nn hχ_one ha_cont
    (fun _ => (1 : ℝ))
  have hZ : perturbedPartition N L b χ a ≠ 0 :=
    (perturbedPartition_pos N L b hχ_cont hχ_nn hχ_one ha_cont).ne'
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one] at h1
  rw [show (∫ U : GaugeConfig N L, perturbedWeight b χ a U ∂configHaar N L) =
      perturbedPartition N L b χ a from rfl, div_self hZ] at h1
  exact (ENNReal.toReal_eq_one_iff ((perturbedWilsonMeasure N L b χ a) Set.univ)).mp h1

/-! ## Section 2: Smooth `(SSB)` Block Heat-Bath & Multiplicative Truncation Stability on `𝒞(b)` -/

/-- Smooth exponential-perturbation density `exp (- wilsonAction b U - ∑ x, a x U)` (specializing
`perturbedWeight` to `χ ≡ 1`, covering smooth large-field penalties in `𝒞(b)`). -/
def expPerturbedWeight {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (a : Site4D L → GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  perturbedWeight b (fun _ _ => (1 : ℝ)) a U

theorem expPerturbedWeight_eq_exp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (a : Site4D L → GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    expPerturbedWeight b a U = Real.exp (-wilsonAction b U - ∑ x : Site4D L, a x U) := by
  simp [expPerturbedWeight, perturbedWeight]

theorem expPerturbedWeight_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (a : Site4D L → GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    0 < expPerturbedWeight b a U := by
  rw [expPerturbedWeight_eq_exp]
  exact Real.exp_pos _

/-- Conditional block partition integral for smooth `(SSB)` exponential perturbations. -/
def expPerturbedBlockPartition (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (a : Site4D L → GaugeConfig N L → ℝ)
    (B : Finset (Link4D L)) (U : GaugeConfig N L) : ℝ :=
  ∫ W : GaugeConfig N L, expPerturbedWeight b a (spliceConfig B W U) ∂(configHaar N L)

theorem expPerturbedBlockPartition_pos (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {a : Site4D L → GaugeConfig N L → ℝ} (ha : ∀ x, Continuous (a x))
    (B : Finset (Link4D L)) (U : GaugeConfig N L) :
    0 < expPerturbedBlockPartition N b a B U := by
  unfold expPerturbedBlockPartition
  have hcW : Continuous (fun W : GaugeConfig N L => spliceConfig B W U) :=
    (continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous (fun W : GaugeConfig N L =>
      expPerturbedWeight b a (spliceConfig B W U)) :=
    (continuous_perturbedWeight b (fun _ => continuous_const) ha).comp hcW
  have hint : Integrable (fun W : GaugeConfig N L =>
      expPerturbedWeight b a (spliceConfig B W U)) (configHaar N L) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨W₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont.continuousOn
  have hpos₀ : 0 < expPerturbedWeight b a (spliceConfig B W₀ U) := expPerturbedWeight_pos b a _
  have hle := integral_mono (integrable_const (expPerturbedWeight b a (spliceConfig B W₀ U))) hint
    (fun W => hmin (mem_univ W))
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul] at hle
  exact lt_of_lt_of_le hpos₀ hle

theorem continuous_expPerturbedBlockPartition (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {a : Site4D L → GaugeConfig N L → ℝ} (ha : ∀ x, Continuous (a x))
    (B : Finset (Link4D L)) :
    Continuous (expPerturbedBlockPartition N b a B) := by
  unfold expPerturbedBlockPartition
  have hc : Continuous (fun p : GaugeConfig N L × GaugeConfig N L =>
      expPerturbedWeight b a (spliceConfig B p.2 p.1)) :=
    (continuous_perturbedWeight b (fun _ => continuous_const) ha).comp
      ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_fst))
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := configHaar N L) (s := Set.univ)
      hc isCompact_univ)

/-- Block conditional expectation (heat-bath operator) for a smooth `(SSB)` perturbed law. -/
def expPerturbedBlockHeatBath (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) (a : Site4D L → GaugeConfig N L → ℝ)
    (B : Finset (Link4D L)) (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  (∫ W : GaugeConfig N L,
      expPerturbedWeight b a (spliceConfig B W U) * F (spliceConfig B W U) ∂(configHaar N L)) /
    expPerturbedBlockPartition N b a B U

/-- Exact `L²` self-adjointness of `expPerturbedBlockHeatBath` under `perturbedWilsonMeasure`. -/
theorem integral_expPerturbedWilsonMeasure_blockHeatBath_mul
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {a : Site4D L → GaugeConfig N L → ℝ} (ha : ∀ x, Continuous (a x))
    (B : Finset (Link4D L)) {F G : GaugeConfig N L → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    let μ := perturbedWilsonMeasure N L b (fun _ _ => (1 : ℝ)) a
    ∫ U, expPerturbedBlockHeatBath N b a B F U * G U ∂μ =
      ∫ U, F U * expPerturbedBlockHeatBath N b a B G U ∂μ := by
  intro μ
  have h1c : ∀ p : Plaquette4D L, Continuous (fun _ : GaugeConfig N L => (1 : ℝ)) :=
    fun _ => continuous_const
  have h1nn : ∀ (p : Plaquette4D L) (U : GaugeConfig N L), 0 ≤ (1 : ℝ) :=
    fun _ _ => zero_le_one
  have h1p : ∀ p : Plaquette4D L, 0 < (1 : ℝ) := fun _ => zero_lt_one
  change ∫ U, expPerturbedBlockHeatBath N b a B F U * G U
      ∂(perturbedWilsonMeasure N L b (fun _ _ => (1 : ℝ)) a) =
    ∫ U, F U * expPerturbedBlockHeatBath N b a B G U
      ∂(perturbedWilsonMeasure N L b (fun _ _ => (1 : ℝ)) a)
  rw [integral_perturbedWilsonMeasure b h1c h1nn h1p ha,
    integral_perturbedWilsonMeasure b h1c h1nn h1p ha]
  congr 1
  let H : GaugeConfig N L → GaugeConfig N L → ℝ := fun X Y =>
    (expPerturbedWeight b a X * F X) *
      ((expPerturbedWeight b a Y * G Y) / expPerturbedBlockPartition N b a B Y)
  have hW_cont : Continuous (expPerturbedWeight b a) :=
    continuous_perturbedWeight b h1c ha
  have hH_cont : Continuous (Function.uncurry H) := by
    refine ((hW_cont.comp continuous_fst).mul (hF.comp continuous_fst)).mul
      (((hW_cont.comp continuous_snd).mul (hG.comp continuous_snd)).div
        ((continuous_expPerturbedBlockPartition N b ha B).comp continuous_snd) ?_)
    intro p
    exact (expPerturbedBlockPartition_pos N b ha B p.2).ne'
  have hL : (fun U : GaugeConfig N L =>
        perturbedWeight b (fun _ _ => (1 : ℝ)) a U *
          (expPerturbedBlockHeatBath N b a B F U * G U)) =
      fun U => ∫ W : GaugeConfig N L, H (spliceConfig B W U) U ∂(configHaar N L) := by
    funext U
    dsimp only [H, expPerturbedWeight]
    rw [integral_mul_const]
    unfold expPerturbedBlockHeatBath expPerturbedWeight
    ring
  have hR : (fun U : GaugeConfig N L =>
        perturbedWeight b (fun _ _ => (1 : ℝ)) a U *
          (F U * expPerturbedBlockHeatBath N b a B G U)) =
      fun U => ∫ W : GaugeConfig N L, H U (spliceConfig B W U) ∂(configHaar N L) := by
    funext U
    have hpart_eq : ∀ W : GaugeConfig N L,
        expPerturbedBlockPartition N b a B (spliceConfig B W U) =
          expPerturbedBlockPartition N b a B U := by
      intro W; simp [expPerturbedBlockPartition]
    have hint_eq : (∫ W : GaugeConfig N L, H U (spliceConfig B W U) ∂(configHaar N L)) =
        (expPerturbedWeight b a U * F U) *
          ((∫ W : GaugeConfig N L,
            expPerturbedWeight b a (spliceConfig B W U) *
              G (spliceConfig B W U) ∂(configHaar N L)) /
            expPerturbedBlockPartition N b a B U) := by
      dsimp only [H]
      simp_rw [hpart_eq]
      rw [integral_const_mul, integral_div]
    rw [hint_eq]
    unfold expPerturbedBlockHeatBath expPerturbedWeight
    ring
  rw [hL, hR]
  exact integral_configHaar_spliceConfig B hH_cont

/-- Exact DLR stationarity of `perturbedWilsonMeasure` under `expPerturbedBlockHeatBath`. -/
theorem integral_expPerturbedWilsonMeasure_blockHeatBath
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {a : Site4D L → GaugeConfig N L → ℝ} (ha : ∀ x, Continuous (a x))
    (B : Finset (Link4D L)) {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    let μ := perturbedWilsonMeasure N L b (fun _ _ => (1 : ℝ)) a
    ∫ U, expPerturbedBlockHeatBath N b a B F U ∂μ = ∫ U, F U ∂μ := by
  intro μ
  have h := integral_expPerturbedWilsonMeasure_blockHeatBath_mul N b ha B hF
    (continuous_const : Continuous (fun _ : GaugeConfig N L => (1 : ℝ)))
  have hconst : ∀ U : GaugeConfig N L,
      expPerturbedBlockHeatBath N b a B (fun _ => (1 : ℝ)) U = 1 := by
    intro U
    unfold expPerturbedBlockHeatBath
    simp only [mul_one]
    exact div_self (expPerturbedBlockPartition_pos N b ha B U).ne'
  dsimp only at h
  simpa only [mul_one, hconst] using h

/-- Pointwise multiplicative density comparison on `𝒞(b)` when `a` and `a'` differ by at most `ε`
on the admissible cutoff support `{ U | (∏ p, χ p U) ≠ 0 }` (keeping hard cutoffs `χ` fixed). -/
theorem perturbedWeight_truncation_bounds {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_nn : ∀ p U, 0 ≤ χ p U)
    {a a' : Site4D L → GaugeConfig N L → ℝ} {ε : ℝ}
    (h_err : ∀ U, (∏ p : Plaquette4D L, χ p U) ≠ 0 →
      |(∑ x : Site4D L, a x U) - (∑ x : Site4D L, a' x U)| ≤ ε)
    (U : GaugeConfig N L) :
    Real.exp (-ε) * perturbedWeight b χ a' U ≤ perturbedWeight b χ a U ∧
      perturbedWeight b χ a U ≤ Real.exp ε * perturbedWeight b χ a' U := by
  by_cases hzero : (∏ p : Plaquette4D L, χ p U) = 0
  · simp [perturbedWeight, hzero]
  · have hprod_nn : 0 ≤ ∏ p : Plaquette4D L, χ p U :=
      Finset.prod_nonneg fun p _ => hχ_nn p U
    have habs := abs_le.mp (h_err U hzero)
    unfold perturbedWeight
    have h1 : Real.exp (-ε) *
          ((∏ p : Plaquette4D L, χ p U) *
            Real.exp (-wilsonAction b U - ∑ x : Site4D L, a' x U)) =
        (∏ p : Plaquette4D L, χ p U) *
          Real.exp (-ε + (-wilsonAction b U - ∑ x : Site4D L, a' x U)) := by
      rw [Real.exp_add]; ring
    have h2 : Real.exp ε *
          ((∏ p : Plaquette4D L, χ p U) *
            Real.exp (-wilsonAction b U - ∑ x : Site4D L, a' x U)) =
        (∏ p : Plaquette4D L, χ p U) *
          Real.exp (ε + (-wilsonAction b U - ∑ x : Site4D L, a' x U)) := by
      rw [Real.exp_add]; ring
    rw [h1, h2]
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hprod_nn,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hprod_nn⟩

/-- Multiplicative partition-function stability under radius-`R` truncation of `(SSB)` perturbations. -/
theorem perturbedPartition_truncation_bounds
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_cont : ∀ p, Continuous (χ p)) (hχ_nn : ∀ p U, 0 ≤ χ p U)
    {a a' : Site4D L → GaugeConfig N L → ℝ}
    (ha_cont : ∀ x, Continuous (a x)) (ha'_cont : ∀ x, Continuous (a' x))
    {ε : ℝ}
    (h_err : ∀ U, (∏ p : Plaquette4D L, χ p U) ≠ 0 →
      |(∑ x : Site4D L, a x U) - (∑ x : Site4D L, a' x U)| ≤ ε) :
    Real.exp (-ε) * perturbedPartition N L b χ a' ≤ perturbedPartition N L b χ a ∧
      perturbedPartition N L b χ a ≤ Real.exp ε * perturbedPartition N L b χ a' := by
  unfold perturbedPartition
  have hi : Integrable (perturbedWeight b χ a) (configHaar N L) :=
    (continuous_perturbedWeight b hχ_cont ha_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (perturbedWeight b χ a') (configHaar N L) :=
    (continuous_perturbedWeight b hχ_cont ha'_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hi'.const_mul _) hi
      (fun U => (perturbedWeight_truncation_bounds b hχ_nn h_err U).1)
  · rw [← integral_const_mul]
    exact integral_mono hi (hi'.const_mul _)
      (fun U => (perturbedWeight_truncation_bounds b hχ_nn h_err U).2)

/-- Multiplicative expectation stability for **every** nonnegative observable `G ≥ 0` on `𝒞(b)`:
preserves exponentially small two-replica seam overlaps `μ₀ = 𝔼[g]` within `exp (±2 ε)`. -/
theorem integral_perturbedWilsonMeasure_truncation_bounds
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_cont : ∀ p, Continuous (χ p)) (hχ_nn : ∀ p U, 0 ≤ χ p U)
    (hχ_one : ∀ p, 0 < χ p 1)
    {a a' : Site4D L → GaugeConfig N L → ℝ}
    (ha_cont : ∀ x, Continuous (a x)) (ha'_cont : ∀ x, Continuous (a' x))
    {ε : ℝ}
    (h_err : ∀ U, (∏ p : Plaquette4D L, χ p U) ≠ 0 →
      |(∑ x : Site4D L, a x U) - (∑ x : Site4D L, a' x U)| ≤ ε)
    {G : GaugeConfig N L → ℝ} (hG_cont : Continuous G) (hG_nn : ∀ U, 0 ≤ G U) :
    Real.exp (-2 * ε) * ∫ U, G U ∂(perturbedWilsonMeasure N L b χ a') ≤
        ∫ U, G U ∂(perturbedWilsonMeasure N L b χ a) ∧
      ∫ U, G U ∂(perturbedWilsonMeasure N L b χ a) ≤
        Real.exp (2 * ε) * ∫ U, G U ∂(perturbedWilsonMeasure N L b χ a') := by
  rw [integral_perturbedWilsonMeasure b hχ_cont hχ_nn hχ_one ha_cont G,
    integral_perturbedWilsonMeasure b hχ_cont hχ_nn hχ_one ha'_cont G]
  have hZ : 0 < perturbedPartition N L b χ a :=
    perturbedPartition_pos N L b hχ_cont hχ_nn hχ_one ha_cont
  have hZ' : 0 < perturbedPartition N L b χ a' :=
    perturbedPartition_pos N L b hχ_cont hχ_nn hχ_one ha'_cont
  have hZ_bds := perturbedPartition_truncation_bounds N L b hχ_cont hχ_nn ha_cont ha'_cont h_err
  have hi : Integrable (fun U => perturbedWeight b χ a U * G U) (configHaar N L) :=
    ((continuous_perturbedWeight b hχ_cont ha_cont).mul hG_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun U => perturbedWeight b χ a' U * G U) (configHaar N L) :=
    ((continuous_perturbedWeight b hχ_cont ha'_cont).mul hG_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnum_low : Real.exp (-ε) * (∫ U, perturbedWeight b χ a' U * G U ∂(configHaar N L)) ≤
      ∫ U, perturbedWeight b χ a U * G U ∂(configHaar N L) := by
    rw [← integral_const_mul]
    refine integral_mono (hi'.const_mul _) hi fun U => ?_
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (perturbedWeight_truncation_bounds b hχ_nn h_err U).1 (hG_nn U)
  have hnum_high : ∫ U, perturbedWeight b χ a U * G U ∂(configHaar N L) ≤
      Real.exp ε * (∫ U, perturbedWeight b χ a' U * G U ∂(configHaar N L)) := by
    rw [← integral_const_mul]
    refine integral_mono hi (hi'.const_mul _) fun U => ?_
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (perturbedWeight_truncation_bounds b hχ_nn h_err U).2 (hG_nn U)
  have hnum'_nn : 0 ≤ ∫ U, perturbedWeight b χ a' U * G U ∂(configHaar N L) :=
    integral_nonneg fun U => mul_nonneg (perturbedWeight_nonneg b hχ_nn a' U) (hG_nn U)
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', div_le_div_iff₀ hZ' hZ]
    have hZ_inv : perturbedPartition N L b χ a ≤
        Real.exp ε * perturbedPartition N L b χ a' := hZ_bds.2
    have hZ_mul : Real.exp (-ε) * perturbedPartition N L b χ a ≤ perturbedPartition N L b χ a' := by
      calc
        Real.exp (-ε) * perturbedPartition N L b χ a
            ≤ Real.exp (-ε) * (Real.exp ε * perturbedPartition N L b χ a') :=
              mul_le_mul_of_nonneg_left hZ_inv (Real.exp_pos _).le
        _ = Real.exp (-ε + ε) * perturbedPartition N L b χ a' := by
              rw [Real.exp_add, mul_assoc]
        _ = perturbedPartition N L b χ a' := by simp
    calc
      (Real.exp (-2 * ε) * ∫ U, perturbedWeight b χ a' U * G U ∂(configHaar N L)) *
          perturbedPartition N L b χ a
        = (Real.exp (-ε) * ∫ U, perturbedWeight b χ a' U * G U ∂(configHaar N L)) *
            (Real.exp (-ε) * perturbedPartition N L b χ a) := by
          rw [show (-2 * ε : ℝ) = -ε + -ε by ring, Real.exp_add]; ring
      _ ≤ (∫ U, perturbedWeight b χ a U * G U ∂(configHaar N L)) *
            perturbedPartition N L b χ a' :=
          mul_le_mul hnum_low hZ_mul
            (mul_nonneg (Real.exp_pos _).le hZ.le)
            (integral_nonneg fun U => mul_nonneg (perturbedWeight_nonneg b hχ_nn a U) (hG_nn U))
  · rw [mul_div_assoc', div_le_div_iff₀ hZ hZ']
    have hZ_mul : perturbedPartition N L b χ a' ≤
        Real.exp ε * perturbedPartition N L b χ a := by
      calc
        perturbedPartition N L b χ a'
            = Real.exp (ε + -ε) * perturbedPartition N L b χ a' := by simp
        _ = Real.exp ε * (Real.exp (-ε) * perturbedPartition N L b χ a') := by
              rw [Real.exp_add, mul_assoc]
        _ ≤ Real.exp ε * perturbedPartition N L b χ a :=
              mul_le_mul_of_nonneg_left hZ_bds.1 (Real.exp_pos _).le
    calc
      (∫ U, perturbedWeight b χ a U * G U ∂(configHaar N L)) * perturbedPartition N L b χ a'
          ≤ (Real.exp ε * ∫ U, perturbedWeight b χ a' U * G U ∂(configHaar N L)) *
              (Real.exp ε * perturbedPartition N L b χ a) :=
            mul_le_mul hnum_high hZ_mul hZ'.le (mul_nonneg (Real.exp_pos _).le hnum'_nn)
      _ = (Real.exp (2 * ε) * ∫ U, perturbedWeight b χ a' U * G U ∂(configHaar N L)) *
            perturbedPartition N L b χ a := by
          rw [show (2 * ε : ℝ) = ε + ε by ring, Real.exp_add]; ring

/-- **Multiplicative Seam Correlation-Ratio Stability Under `(SSB)` Truncation**:
The normalized correlation ratio `𝔼[g₁ g₂] / (𝔼[g₁] 𝔼[g₂])` changes by at most a multiplicative
factor `exp (±6 ε)` under radius-`R` truncation of `a_x`, canceling the Bhattacharyya seam overlap
scale `μ₀² = 𝔼[g₁] 𝔼[g₂]` identically. -/
theorem seam_correlation_ratio_truncation_bounds
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_cont : ∀ p, Continuous (χ p)) (hχ_nn : ∀ p U, 0 ≤ χ p U)
    (hχ_one : ∀ p, 0 < χ p 1)
    {a a' : Site4D L → GaugeConfig N L → ℝ}
    (ha_cont : ∀ x, Continuous (a x)) (ha'_cont : ∀ x, Continuous (a' x))
    {ε : ℝ}
    (h_err : ∀ U, (∏ p : Plaquette4D L, χ p U) ≠ 0 →
      |(∑ x : Site4D L, a x U) - (∑ x : Site4D L, a' x U)| ≤ ε)
    {g₁ g₂ : GaugeConfig N L → ℝ}
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hg₁_nn : ∀ U, 0 ≤ g₁ U) (hg₂_nn : ∀ U, 0 ≤ g₂ U)
    (hu'_pos : 0 < ∫ U, g₁ U ∂(perturbedWilsonMeasure N L b χ a'))
    (hv'_pos : 0 < ∫ U, g₂ U ∂(perturbedWilsonMeasure N L b χ a')) :
    let μ := perturbedWilsonMeasure N L b χ a
    let μ' := perturbedWilsonMeasure N L b χ a'
    Real.exp (-6 * ε) *
        ((∫ U, g₁ U * g₂ U ∂μ') / ((∫ U, g₁ U ∂μ') * (∫ U, g₂ U ∂μ'))) ≤
      (∫ U, g₁ U * g₂ U ∂μ) / ((∫ U, g₁ U ∂μ) * (∫ U, g₂ U ∂μ)) ∧
    (∫ U, g₁ U * g₂ U ∂μ) / ((∫ U, g₁ U ∂μ) * (∫ U, g₂ U ∂μ)) ≤
      Real.exp (6 * ε) *
        ((∫ U, g₁ U * g₂ U ∂μ') / ((∫ U, g₁ U ∂μ') * (∫ U, g₂ U ∂μ'))) := by
  intro μ μ'
  have hb₁ := integral_perturbedWilsonMeasure_truncation_bounds N L b hχ_cont hχ_nn hχ_one
    ha_cont ha'_cont h_err hg₁_cont hg₁_nn
  have hb₂ := integral_perturbedWilsonMeasure_truncation_bounds N L b hχ_cont hχ_nn hχ_one
    ha_cont ha'_cont h_err hg₂_cont hg₂_nn
  have hprod_cont : Continuous (fun U => g₁ U * g₂ U) := hg₁_cont.mul hg₂_cont
  have hprod_nn : ∀ U, 0 ≤ g₁ U * g₂ U := fun U => mul_nonneg (hg₁_nn U) (hg₂_nn U)
  have hb₁₂ := integral_perturbedWilsonMeasure_truncation_bounds N L b hχ_cont hχ_nn hχ_one
    ha_cont ha'_cont h_err hprod_cont hprod_nn
  set u := ∫ U, g₁ U ∂μ
  set v := ∫ U, g₂ U ∂μ
  set t := ∫ U, g₁ U * g₂ U ∂μ
  set u' := ∫ U, g₁ U ∂μ'
  set v' := ∫ U, g₂ U ∂μ'
  set t' := ∫ U, g₁ U * g₂ U ∂μ'
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hu'_pos) hb₁.1
  have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hv'_pos) hb₂.1
  have ht'_nn : 0 ≤ t' := integral_nonneg hprod_nn
  have ht_nn : 0 ≤ t := integral_nonneg hprod_nn
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have huv'_pos : 0 < u' * v' := mul_pos hu'_pos hv'_pos
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', div_le_div_iff₀ huv'_pos huv_pos]
    have hden : Real.exp (-4 * ε) * (u * v) ≤ u' * v' := by
      have hm : u * v ≤ (Real.exp (2 * ε) * u') * (Real.exp (2 * ε) * v') :=
        mul_le_mul hb₁.2 hb₂.2 hv_pos.le (mul_nonneg (Real.exp_pos _).le hu'_pos.le)
      calc
        Real.exp (-4 * ε) * (u * v)
            ≤ Real.exp (-4 * ε) * ((Real.exp (2 * ε) * u') * (Real.exp (2 * ε) * v')) :=
              mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
        _ = Real.exp (-4 * ε + (2 * ε + 2 * ε)) * (u' * v') := by
              rw [Real.exp_add, Real.exp_add]; ring
        _ = u' * v' := by
              rw [show (-4 * ε + (2 * ε + 2 * ε) : ℝ) = 0 by ring, Real.exp_zero, one_mul]
    calc
      Real.exp (-6 * ε) * t' * (u * v)
          = (Real.exp (-2 * ε) * t') * (Real.exp (-4 * ε) * (u * v)) := by
              rw [show (-6 * ε : ℝ) = -2 * ε + -4 * ε by ring, Real.exp_add]; ring
      _ ≤ t * (u' * v') :=
          mul_le_mul hb₁₂.1 hden (mul_nonneg (Real.exp_pos _).le huv_pos.le) ht_nn
  · rw [mul_div_assoc', div_le_div_iff₀ huv_pos huv'_pos]
    have hden : u' * v' ≤ Real.exp (4 * ε) * (u * v) := by
      have hm : (Real.exp (-2 * ε) * u') * (Real.exp (-2 * ε) * v') ≤ u * v :=
        mul_le_mul hb₁.1 hb₂.1 (mul_nonneg (Real.exp_pos _).le hv'_pos.le) hu_pos.le
      calc
        u' * v' = Real.exp (4 * ε + (-2 * ε + -2 * ε)) * (u' * v') := by
              rw [show (4 * ε + (-2 * ε + -2 * ε) : ℝ) = 0 by ring, Real.exp_zero, one_mul]
        _ = Real.exp (4 * ε) * ((Real.exp (-2 * ε) * u') * (Real.exp (-2 * ε) * v')) := by
              rw [Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.exp (4 * ε) * (u * v) :=
              mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    calc
      t * (u' * v') ≤ (Real.exp (2 * ε) * t') * (Real.exp (4 * ε) * (u * v)) :=
          mul_le_mul hb₁₂.2 hden huv'_pos.le (mul_nonneg (Real.exp_pos _).le ht'_nn)
      _ = Real.exp (6 * ε) * t' * (u * v) := by
          rw [show (6 * ε : ℝ) = 2 * ε + 4 * ε by ring, Real.exp_add]; ring

/-! ## Section 3: Seam-Conditioned Multiplicative Decorrelation & `RT-11` Doubling Ratio Bound -/

/-- **Multiplicative Two-Replica Seam Ratio Bound (`RT-11` Bhattacharyya Cancellation)**:
Given two-replica matched single and double seam moments `r * u' = u`, `r * v' = v`, `r * t' = t`
(`r = B / A = Z_{2n} / Z_n²`, `u, v > 0`) satisfying multiplicative seam decorrelation
`|t - u * v| ≤ δ₀ * (u * v)` (`δ₀ < 1`) and `|t' - u' * v'| ≤ δ₁ * (u' * v')`, the exponentially
small Bhattacharyya seam overlap `u * v = μ₀² ~ exp (-2 σ M³)` cancels identically without any
`1 / c²` blowup or `r ≤ 2` assumption:
`|1 - r| ≤ (δ₀ + δ₁) / (1 - δ₀)`. -/
theorem multiplicative_seam_ratio_bound {u v t u' v' t' r δ₀ δ₁ : ℝ}
    (hu : r * u' = u) (hv : r * v' = v) (ht : r * t' = t)
    (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hδ₀ : δ₀ < 1)
    (ha : |t - u * v| ≤ δ₀ * (u * v))
    (hb : |t' - u' * v'| ≤ δ₁ * (u' * v')) :
    |1 - r| ≤ (δ₀ + δ₁) / (1 - δ₀) := by
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have hcov_id : (1 - r) * t = (t - u * v) - r ^ 2 * (t' - u' * v') := by
    rw [← hu, ← hv, ← ht]; ring
  have hr2_uv : r ^ 2 * (u' * v') = u * v := by
    rw [← hu, ← hv]; ring
  have ht_low : (1 - δ₀) * (u * v) ≤ t := by
    have h1 := (abs_le.mp ha).1
    linarith
  have h1mδ₀_pos : 0 < 1 - δ₀ := sub_pos.mpr hδ₀
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos h1mδ₀_pos huv_pos) ht_low
  have hr2_bound : |r ^ 2 * (t' - u' * v')| ≤ δ₁ * (u * v) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc
      r ^ 2 * |t' - u' * v'| ≤ r ^ 2 * (δ₁ * (u' * v')) :=
          mul_le_mul_of_nonneg_left hb (sq_nonneg r)
      _ = δ₁ * (r ^ 2 * (u' * v')) := by ring
      _ = δ₁ * (u * v) := by rw [hr2_uv]
  have hnum : |1 - r| * t ≤ (δ₀ + δ₁) * (u * v) := by
    calc
      |1 - r| * t = |1 - r| * |t| := by rw [abs_of_pos ht_pos]
      _ = |(1 - r) * t| := (abs_mul (1 - r) t).symm
      _ = |(t - u * v) - r ^ 2 * (t' - u' * v')| := by rw [hcov_id]
      _ ≤ |t - u * v| + |r ^ 2 * (t' - u' * v')| := abs_sub _ _
      _ ≤ δ₀ * (u * v) + δ₁ * (u * v) := add_le_add ha hr2_bound
      _ = (δ₀ + δ₁) * (u * v) := by ring
  have hmul : |1 - r| * ((1 - δ₀) * (u * v)) ≤ (δ₀ + δ₁) * (u * v) :=
    (mul_le_mul_of_nonneg_left ht_low (abs_nonneg (1 - r))).trans hnum
  have hcancel : |1 - r| * (1 - δ₀) ≤ δ₀ + δ₁ :=
    le_of_mul_le_mul_right (by simpa only [mul_assoc] using hmul) huv_pos
  exact (le_div_iff₀ h1mδ₀_pos).mpr hcancel

/-- Direct partition-doubling bound `A ≤ (1 + (δ₀ + δ₁) / (1 - 2 δ₀ - δ₁)) * B` (`Z_n² ≤ (1 + ε) Z_{2n}`)
for `WilsonSeamGap.wilson_gap` and `one-shape-exit.md` from multiplicative seam decorrelation. -/
theorem seam_doubling_bound_of_multiplicative_decorrelation
    {A B u v t u' v' t' r δ₀ δ₁ : ℝ}
    (hA_pos : 0 < A) (hB : B = r * A)
    (hu : r * u' = u) (hv : r * v' = v) (ht : r * t' = t)
    (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hsmall : 2 * δ₀ + δ₁ < 1)
    (ha : |t - u * v| ≤ δ₀ * (u * v))
    (hb : |t' - u' * v'| ≤ δ₁ * (u' * v')) :
    A ≤ (1 + (δ₀ + δ₁) / (1 - 2 * δ₀ - δ₁)) * B := by
  have hδ₀_nn : 0 ≤ δ₀ := by
    have h0 : 0 ≤ δ₀ * (u * v) := (abs_nonneg _).trans ha
    exact nonneg_of_mul_nonneg_left h0 (mul_pos hu_pos hv_pos)
  have hu'v'_pos : 0 < u' * v' := by
    have hr2 : r ^ 2 * (u' * v') = u * v := by rw [← hu, ← hv]; ring
    have hr_ne : r ≠ 0 := fun hr0 => by rw [hr0, zero_mul] at hu; linarith
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    nlinarith [mul_pos hu_pos hv_pos]
  have hδ₁_nn : 0 ≤ δ₁ := by
    have h0 : 0 ≤ δ₁ * (u' * v') := (abs_nonneg _).trans hb
    exact nonneg_of_mul_nonneg_left h0 hu'v'_pos
  have hδ₀_lt1 : δ₀ < 1 := by linarith
  have h1mδ₀_pos : 0 < 1 - δ₀ := sub_pos.mpr hδ₀_lt1
  have hden_pos : 0 < 1 - 2 * δ₀ - δ₁ := by linarith
  have hrat := multiplicative_seam_ratio_bound hu hv ht hu_pos hv_pos hδ₀_lt1 ha hb
  have h1mr : 1 - r ≤ (δ₀ + δ₁) / (1 - δ₀) := (le_abs_self (1 - r)).trans hrat
  have hr_low : (1 - 2 * δ₀ - δ₁) / (1 - δ₀) ≤ r := by
    have hmul := (le_div_iff₀ h1mδ₀_pos).mp h1mr
    rw [div_le_iff₀ h1mδ₀_pos]
    linarith
  rw [hB, ← mul_assoc]
  have hcoeff : 1 ≤ (1 + (δ₀ + δ₁) / (1 - 2 * δ₀ - δ₁)) * r := by
    have hsum_eq : 1 + (δ₀ + δ₁) / (1 - 2 * δ₀ - δ₁) =
        (1 - δ₀) / (1 - 2 * δ₀ - δ₁) := by
      rw [one_add_div hden_pos.ne']
      congr 1
      ring
    rw [hsum_eq]
    have hprod_ge : ((1 - δ₀) / (1 - 2 * δ₀ - δ₁)) *
        ((1 - 2 * δ₀ - δ₁) / (1 - δ₀)) ≤
        ((1 - δ₀) / (1 - 2 * δ₀ - δ₁)) * r :=
      mul_le_mul_of_nonneg_left hr_low (div_nonneg h1mδ₀_pos.le hden_pos.le)
    have hcancel : ((1 - δ₀) / (1 - 2 * δ₀ - δ₁)) *
        ((1 - 2 * δ₀ - δ₁) / (1 - δ₀)) = 1 := by
      rw [div_mul_div_comm, mul_comm (1 - δ₀),
        div_self (mul_ne_zero hden_pos.ne' h1mδ₀_pos.ne')]
    rwa [hcancel] at hprod_ge
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff hA_pos.le

/-- **Mid-Cut Conditional Log-Oscillation Criterion for Multiplicative Seam Decorrelation**:
Suppose two nonnegative seam observables `g₁, g₂` factorize conditionally across an intermediate
separating collar `Ξ : Ω → Y` (`∫ g₁ * g₂ ∂μ = ∫ A(Ξ) * B(Ξ) ∂μ` with `∫ g₁ ∂μ = ∫ A(Ξ) ∂μ` and
`∫ g₂ ∂μ = ∫ B(Ξ) ∂μ`), where `A ≥ 0`, `B ≥ 0`, and `A` has uniform multiplicative oscillation
`∀ y y', A y ≤ exp η * A y'` (`η ≥ 0`). Then
`|∫ g₁ * g₂ ∂μ - (∫ g₁ ∂μ) * (∫ g₂ ∂μ)| ≤ (exp η - 1) * ((∫ g₁ ∂μ) * (∫ g₂ ∂μ))`. -/
theorem abs_cov_le_mul_means_of_conditional_log_osc
    {Ω Y : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Ξ : Ω → Y) {g₁ g₂ : Ω → ℝ} {A B : Y → ℝ} {η : ℝ} (_hη : 0 ≤ η)
    (hA_nn : ∀ y, 0 ≤ A y) (hB_nn : ∀ y, 0 ≤ B y)
    (hA_int : Integrable (fun ω => A (Ξ ω)) μ)
    (hB_int : Integrable (fun ω => B (Ξ ω)) μ)
    (hAB_int : Integrable (fun ω => A (Ξ ω) * B (Ξ ω)) μ)
    (hg₁_mean : ∫ ω, g₁ ω ∂μ = ∫ ω, A (Ξ ω) ∂μ)
    (hg₂_mean : ∫ ω, g₂ ω ∂μ = ∫ ω, B (Ξ ω) ∂μ)
    (hcond_indep : ∫ ω, g₁ ω * g₂ ω ∂μ = ∫ ω, A (Ξ ω) * B (Ξ ω) ∂μ)
    (hosc : ∀ y y' : Y, A y ≤ Real.exp η * A y') :
    |∫ ω, g₁ ω * g₂ ω ∂μ - (∫ ω, g₁ ω ∂μ) * (∫ ω, g₂ ω ∂μ)| ≤
      (Real.exp η - 1) * ((∫ ω, g₁ ω ∂μ) * (∫ ω, g₂ ω ∂μ)) := by
  set mA : ℝ := ∫ ω, A (Ξ ω) ∂μ
  set mB : ℝ := ∫ ω, B (Ξ ω) ∂μ
  have hmA_nn : 0 ≤ mA := integral_nonneg fun ω => hA_nn (Ξ ω)
  have hmB_nn : 0 ≤ mB := integral_nonneg fun ω => hB_nn (Ξ ω)
  have hA_upper : ∀ y : Y, A y ≤ Real.exp η * mA := by
    intro y
    have hle : ∫ ω', A y ∂μ ≤ ∫ ω', Real.exp η * A (Ξ ω') ∂μ :=
      integral_mono (integrable_const (A y)) (hA_int.const_mul (Real.exp η))
        (fun ω' => hosc y (Ξ ω'))
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul, integral_const_mul] at hle
    exact hle
  have hA_lower : ∀ y' : Y, Real.exp (-η) * mA ≤ A y' := by
    intro y'
    have hle : ∫ ω, A (Ξ ω) ∂μ ≤ ∫ ω, Real.exp η * A y' ∂μ :=
      integral_mono hA_int (integrable_const _) (fun ω => hosc (Ξ ω) y')
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] at hle
    calc
      Real.exp (-η) * mA ≤ Real.exp (-η) * (Real.exp η * A y') :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = Real.exp (-η + η) * A y' := by rw [Real.exp_add, mul_assoc]
      _ = A y' := by simp
  have hAB_upper : ∫ ω, A (Ξ ω) * B (Ξ ω) ∂μ ≤ Real.exp η * (mA * mB) := by
    have h1 : ∫ ω, A (Ξ ω) * B (Ξ ω) ∂μ ≤ ∫ ω, (Real.exp η * mA) * B (Ξ ω) ∂μ :=
      integral_mono hAB_int (hB_int.const_mul _) fun ω =>
        mul_le_mul_of_nonneg_right (hA_upper (Ξ ω)) (hB_nn (Ξ ω))
    rwa [integral_const_mul, mul_assoc] at h1
  have hAB_lower : Real.exp (-η) * (mA * mB) ≤ ∫ ω, A (Ξ ω) * B (Ξ ω) ∂μ := by
    have h1 : ∫ ω, (Real.exp (-η) * mA) * B (Ξ ω) ∂μ ≤ ∫ ω, A (Ξ ω) * B (Ξ ω) ∂μ :=
      integral_mono (hB_int.const_mul _) hAB_int fun ω =>
        mul_le_mul_of_nonneg_right (hA_lower (Ξ ω)) (hB_nn (Ξ ω))
    rwa [integral_const_mul, mul_assoc] at h1
  have hexp_inv_le : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
    have hcosh : 2 ≤ Real.exp η + Real.exp (-η) := by
      have hprod : Real.exp η * Real.exp (-η) = 1 := by
        rw [← Real.exp_add]; simp
      have hsq : 0 ≤ (Real.exp η - 1) ^ 2 := sq_nonneg _
      have hpos : 0 < Real.exp η := Real.exp_pos η
      nlinarith
    linarith
  rw [hg₁_mean, hg₂_mean, hcond_indep]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlow2 : -(Real.exp η - 1) * (mA * mB) ≤ (Real.exp (-η) - 1) * (mA * mB) := by
      have hcoef : -(Real.exp η - 1) ≤ Real.exp (-η) - 1 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg hmA_nn hmB_nn)
    linarith
  · linarith

/-- **Untruncated `(SSB)` Multiplicative Seam Decorrelation from Truncated Log-Oscillation**:
If the radius-`R` truncated law `μ' ∈ 𝒞(b)` (`|(∑ a_x) - (∑ a'_x)| ≤ ε` on `{ ∏ χ_p ≠ 0 }`, `ε ≥ 0`)
has multiplicative seam decorrelation `|𝔼_{μ'}[g₁ g₂] - 𝔼_{μ'}[g₁] 𝔼_{μ'}[g₂]| ≤ (exp η - 1) 𝔼_{μ'}[g₁] 𝔼_{μ'}[g₂]`
(`η ≥ 0`), then the untruncated `(SSB)` law `μ` satisfies
`|𝔼_μ[g₁ g₂] - 𝔼_μ[g₁] 𝔼_μ[g₂]| ≤ (exp (η + 6 ε) - 1) 𝔼_μ[g₁] 𝔼_μ[g₂]`. -/
theorem abs_cov_perturbedWilsonMeasure_le_mul_means_of_truncation
    (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (b : ℝ) {χ : Plaquette4D L → GaugeConfig N L → ℝ}
    (hχ_cont : ∀ p, Continuous (χ p)) (hχ_nn : ∀ p U, 0 ≤ χ p U)
    (hχ_one : ∀ p, 0 < χ p 1)
    {a a' : Site4D L → GaugeConfig N L → ℝ}
    (ha_cont : ∀ x, Continuous (a x)) (ha'_cont : ∀ x, Continuous (a' x))
    {ε η : ℝ} (_hε : 0 ≤ ε) (_hη : 0 ≤ η)
    (h_err : ∀ U, (∏ p : Plaquette4D L, χ p U) ≠ 0 →
      |(∑ x : Site4D L, a x U) - (∑ x : Site4D L, a' x U)| ≤ ε)
    {g₁ g₂ : GaugeConfig N L → ℝ}
    (hg₁_cont : Continuous g₁) (hg₂_cont : Continuous g₂)
    (hg₁_nn : ∀ U, 0 ≤ g₁ U) (hg₂_nn : ∀ U, 0 ≤ g₂ U)
    (hu'_pos : 0 < ∫ U, g₁ U ∂(perturbedWilsonMeasure N L b χ a'))
    (hv'_pos : 0 < ∫ U, g₂ U ∂(perturbedWilsonMeasure N L b χ a'))
    (h_trunc_mult :
      let μ' := perturbedWilsonMeasure N L b χ a'
      Real.exp (-η) * ((∫ U, g₁ U ∂μ') * (∫ U, g₂ U ∂μ')) ≤ ∫ U, g₁ U * g₂ U ∂μ' ∧
        ∫ U, g₁ U * g₂ U ∂μ' ≤ Real.exp η * ((∫ U, g₁ U ∂μ') * (∫ U, g₂ U ∂μ'))) :
    let μ := perturbedWilsonMeasure N L b χ a
    |∫ U, g₁ U * g₂ U ∂μ - (∫ U, g₁ U ∂μ) * (∫ U, g₂ U ∂μ)| ≤
      (Real.exp (η + 6 * ε) - 1) * ((∫ U, g₁ U ∂μ) * (∫ U, g₂ U ∂μ)) := by
  intro μ
  let μ' := perturbedWilsonMeasure N L b χ a'
  have hrat := seam_correlation_ratio_truncation_bounds N L b hχ_cont hχ_nn hχ_one
    ha_cont ha'_cont h_err hg₁_cont hg₂_cont hg₁_nn hg₂_nn hu'_pos hv'_pos
  dsimp only at hrat h_trunc_mult
  have hb₁ := integral_perturbedWilsonMeasure_truncation_bounds N L b hχ_cont hχ_nn hχ_one
    ha_cont ha'_cont h_err hg₁_cont hg₁_nn
  have hb₂ := integral_perturbedWilsonMeasure_truncation_bounds N L b hχ_cont hχ_nn hχ_one
    ha_cont ha'_cont h_err hg₂_cont hg₂_nn
  set u := ∫ U, g₁ U ∂μ
  set v := ∫ U, g₂ U ∂μ
  set t := ∫ U, g₁ U * g₂ U ∂μ
  set u' := ∫ U, g₁ U ∂μ'
  set v' := ∫ U, g₂ U ∂μ'
  set t' := ∫ U, g₁ U * g₂ U ∂μ'
  have hu_pos : 0 < u := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hu'_pos) hb₁.1
  have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hv'_pos) hb₂.1
  have huv_pos : 0 < u * v := mul_pos hu_pos hv_pos
  have huv'_pos : 0 < u' * v' := mul_pos hu'_pos hv'_pos
  have hrat'_low : Real.exp (-η) ≤ t' / (u' * v') := (le_div_iff₀ huv'_pos).mpr h_trunc_mult.1
  have hrat'_high : t' / (u' * v') ≤ Real.exp η := (div_le_iff₀ huv'_pos).mpr h_trunc_mult.2
  have hup : t ≤ Real.exp (η + 6 * ε) * (u * v) := by
    apply (div_le_iff₀ huv_pos).mp
    calc
      t / (u * v) ≤ Real.exp (6 * ε) * (t' / (u' * v')) := hrat.2
      _ ≤ Real.exp (6 * ε) * Real.exp η :=
          mul_le_mul_of_nonneg_left hrat'_high (Real.exp_pos _).le
      _ = Real.exp (η + 6 * ε) := by rw [← Real.exp_add, add_comm]
  have hlow : Real.exp (-(η + 6 * ε)) * (u * v) ≤ t := by
    apply (le_div_iff₀ huv_pos).mp
    calc
      Real.exp (-(η + 6 * ε)) = Real.exp (-6 * ε) * Real.exp (-η) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-6 * ε) * (t' / (u' * v')) :=
          mul_le_mul_of_nonneg_left hrat'_low (Real.exp_pos _).le
      _ ≤ t / (u * v) := hrat.1
  have hcosh : 1 - Real.exp (-(η + 6 * ε)) ≤ Real.exp (η + 6 * ε) - 1 := by
    have hprod : Real.exp (η + 6 * ε) * Real.exp (-(η + 6 * ε)) = 1 := by
      rw [← Real.exp_add]; simp
    have hmul_eq : Real.exp (η + 6 * ε) *
        ((Real.exp (η + 6 * ε) - 1) - (1 - Real.exp (-(η + 6 * ε)))) =
        (Real.exp (η + 6 * ε) - 1) ^ 2 := by
      calc
        Real.exp (η + 6 * ε) *
            ((Real.exp (η + 6 * ε) - 1) - (1 - Real.exp (-(η + 6 * ε))))
          = Real.exp (η + 6 * ε) ^ 2 - 2 * Real.exp (η + 6 * ε) +
              Real.exp (η + 6 * ε) * Real.exp (-(η + 6 * ε)) := by ring
        _ = (Real.exp (η + 6 * ε) - 1) ^ 2 := by rw [hprod]; ring
    have hdiff_nn : 0 ≤ (Real.exp (η + 6 * ε) - 1) - (1 - Real.exp (-(η + 6 * ε))) := by
      refine nonneg_of_mul_nonneg_right ?_ (Real.exp_pos (η + 6 * ε))
      rw [hmul_eq]
      exact sq_nonneg _
    linarith
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  have hcoef : -(Real.exp (η + 6 * ε) - 1) ≤ Real.exp (-(η + 6 * ε)) - 1 := by linarith
  have hm := mul_le_mul_of_nonneg_right hcoef huv_pos.le
  linarith

/-! ## Section 4: Boundary-Free Periodic Temporal Thick-Slab Geometry -/

/-- Two temporal slice sets `I₁, I₂ ⊆ ZMod T` are separated by at least one frozen spatial slice
if no `t₁ ∈ I₁` and `t₂ ∈ I₂` are equal or adjacent in circular time `ZMod T`. -/
def TimeSeparated {T : ℕ} (I₁ I₂ : Finset (ZMod T)) : Prop :=
  ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, t₁ ≠ t₂ ∧ t₁ + 1 ≠ t₂ ∧ t₂ + 1 ≠ t₁

/-- Boundary-free full-spatial periodic temporal vertex-star block `Star({ x | x₀ ∈ I })`:
wraps all three spatial torus directions `∏_{j=1}^3 (ℤ / L_j ℤ)` without lateral spatial walls. -/
def temporalStarBlock {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (I : Finset (ZMod (L 0))) : Finset (Link4D L) :=
  starLinks (Finset.univ.filter fun x : Site4D L => x 0 ∈ I)

/-- Exact interior `SU(N)` gauge invariance of `blockHeatBath` on `temporalStarBlock I`. -/
theorem blockHeatBath_temporalStarBlock_interior_gauge
    (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (I : Finset (ZMod (L 0))) {g : Site4D L → SUN N}
    (hg : ∀ x : Site4D L, x 0 ∉ I → g x = 1)
    (F : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    blockHeatBath N β (temporalStarBlock I) (fun X => F (gaugeTransform g X)) U =
      blockHeatBath N β (temporalStarBlock I) F U := by
  refine blockHeatBath_starLinks_interior_gauge N β _ (fun x hx => hg x ?_) F U
  intro hxI
  exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxI⟩)

private theorem shiftSite_apply_zero {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    shiftSite x μ 0 = if μ = 0 then x 0 + 1 else x 0 := by
  unfold shiftSite
  by_cases hμ : μ = 0
  · subst hμ; simp
  · simp [Function.update_of_ne (Ne.symm hμ), hμ]

private theorem mem_temporalStarBlock_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {I : Finset (ZMod (L 0))} {e : Link4D L} :
    e ∈ temporalStarBlock I ↔
      e.1 0 ∈ I ∨ (if e.2 = 0 then e.1 0 + 1 else e.1 0) ∈ I := by
  simp only [temporalStarBlock, starLinks, Finset.mem_filter, Finset.mem_univ, true_and,
    shiftSite_apply_zero]

private theorem plaquetteEdge_mem_temporalStarBlock_time
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {I : Finset (ZMod (L 0))} {p : Plaquette4D L} {e : Link4D L}
    (hep : e ∈ plaquetteEdgeSet p) (heI : e ∈ temporalStarBlock I) :
    p.1.1 0 ∈ I ∨ p.1.1 0 + 1 ∈ I := by
  have hν_ne : p.1.2.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) p.2)
  rw [mem_temporalStarBlock_iff] at heI
  simp only [plaquetteEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hep
  rcases hep with rfl | rfl | rfl | rfl
  · by_cases hμ : p.1.2.1 = 0
    · simpa [hμ] using heI
    · exact Or.inl (by simpa [hμ] using heI)
  · simp only [hν_ne, ↓reduceIte, shiftSite_apply_zero, or_self] at heI
    by_cases hμ : p.1.2.1 = 0
    · exact Or.inr (by simpa [hμ] using heI)
    · exact Or.inl (by simpa [hμ] using heI)
  · simp only [shiftSite_apply_zero, hν_ne, ↓reduceIte] at heI
    by_cases hμ : p.1.2.1 = 0
    · simpa [hμ] using heI
    · exact Or.inl (by simpa [hμ] using heI)
  · simp only [hν_ne, ↓reduceIte, or_self] at heI
    exact Or.inl heI

/-- Whenever `TimeSeparated I₁ I₂` holds (at least one frozen spatial slice between `I₁` and `I₂`),
the boundary-free temporal thick slabs `temporalStarBlock I₁` and `temporalStarBlock I₂` are
`PlaquetteSeparated` (so their block heat-bath operators commute and factorize products). -/
theorem plaquetteSeparated_temporalStarBlock {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {I₁ I₂ : Finset (ZMod (L 0))} (hsep : TimeSeparated I₁ I₂) :
    PlaquetteSeparated (temporalStarBlock I₁) (temporalStarBlock I₂) := by
  have hno_both : ∀ t : ZMod (L 0),
      ¬((t ∈ I₁ ∨ t + 1 ∈ I₁) ∧ (t ∈ I₂ ∨ t + 1 ∈ I₂)) := by
    rintro t ⟨h1, h2⟩
    rcases h1 with ht1 | ht1 <;> rcases h2 with ht2 | ht2
    · exact (hsep t ht1 t ht2).1 rfl
    · exact (hsep t ht1 (t + 1) ht2).2.1 rfl
    · exact (hsep (t + 1) ht1 t ht2).2.2 rfl
    · exact (hsep (t + 1) ht1 (t + 1) ht2).1 rfl
  refine ⟨Finset.disjoint_left.mpr fun e he1 he2 => ?_, fun p => ?_⟩
  · rw [mem_temporalStarBlock_iff] at he1 he2
    apply hno_both (e.1 0)
    by_cases hμ : e.2 = 0 <;> simp_all
  · by_cases h1 : Disjoint (plaquetteEdgeSet p) (temporalStarBlock I₁)
    · exact Or.inl h1
    · refine Or.inr (Finset.disjoint_left.mpr fun e2 hep2 he2 => ?_)
      obtain ⟨e1, hep1, he1⟩ := Finset.not_disjoint_iff.mp h1
      exact hno_both (p.1.1 0)
        ⟨plaquetteEdge_mem_temporalStarBlock_time hep1 he1,
          plaquetteEdge_mem_temporalStarBlock_time hep2 he2⟩

/-- Every exterior collar link of `temporalStarBlock I` is purely a spatial link (`e.2 ≠ 0`) lying
on the two adjacent spatial boundary slices (`e.1 0 ∉ I` with `e.1 0 + 1 ∈ I` or `e.1 0 - 1 ∈ I`). -/
theorem collarLinks_temporalStarBlock_spatial {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (I : Finset (ZMod (L 0))) {e : Link4D L} (he : e ∈ collarLinks (temporalStarBlock I)) :
    e.2 ≠ 0 ∧ e.1 0 ∉ I ∧ (e.1 0 + 1 ∈ I ∨ e.1 0 - 1 ∈ I) := by
  simp only [collarLinks, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  rcases he with ⟨⟨p, hnot_disj, hep⟩, he_not⟩
  obtain ⟨e₀, hep₀, he₀I⟩ := Finset.not_disjoint_iff.mp hnot_disj
  have hp_time := plaquetteEdge_mem_temporalStarBlock_time hep₀ he₀I
  rw [mem_temporalStarBlock_iff, not_or] at he_not
  have hν_ne : p.1.2.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) p.2)
  simp only [plaquetteEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hep
  rcases hep with rfl | rfl | rfl | rfl
  · have hμ_ne : p.1.2.1 ≠ 0 := by
      intro hμ0
      simp only [hμ0, ↓reduceIte] at he_not
      exact hp_time.elim he_not.1 he_not.2
    refine ⟨hμ_ne, he_not.1, Or.inl ?_⟩
    exact hp_time.resolve_left he_not.1
  · refine ⟨hν_ne, he_not.1, ?_⟩
    simp only [shiftSite_apply_zero] at he_not ⊢
    by_cases hμ0 : p.1.2.1 = 0
    · simp only [hμ0, ↓reduceIte] at he_not ⊢
      refine Or.inr ?_
      have hsub : p.1.1 0 + 1 - 1 = p.1.1 0 := add_sub_cancel_right _ _
      rw [hsub]
      exact hp_time.resolve_right he_not.1
    · simp only [hμ0, ↓reduceIte] at he_not ⊢
      exact Or.inl (hp_time.resolve_left he_not.1)
  · have hμ_ne : p.1.2.1 ≠ 0 := by
      intro hμ0
      simp only [shiftSite_apply_zero, hν_ne, ↓reduceIte, hμ0] at he_not
      exact hp_time.elim he_not.1 he_not.2
    simp only [shiftSite_apply_zero, hν_ne, ↓reduceIte] at he_not ⊢
    exact ⟨hμ_ne, he_not.1, Or.inl (hp_time.resolve_left he_not.1)⟩
  · exact ⟨hν_ne, he_not.1, Or.inl (hp_time.resolve_left he_not.1)⟩

end TruthMines.Core.MeasureTheory.GaugeTheory
