module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.GaussianMomentsAndWick

/-!
# Finite-Dimensional Relaxed Gaussian Quadratic-Transport Coupling (`2 Ent + 1`) via Knothe–Rosenblatt Rearrangement

Constructs an exact-marginal quadratic transport coupling against `stdNormalPi ι` (`[Fintype ι]`)
with a **relaxed `2 Ent + 1` cost bound** for continuous non-negative compactly supported densities:

1. **Parametric 1D Monotone Quantile Map on Strictly Positive Bounded Densities** (`transport1D`,
   `map_transport1D_stdNormalMeasure`, `integral_sq_transport1D_sub_le`, proving the exact `2 Ent`
   bound under `0 < c₁ ≤ g x ≤ c₂`);
2. **Knothe–Rosenblatt Multivariate Induction on Strictly Positive Bounded Densities**
   (`knotheTransport`, `map_knotheTransport_stdNormalPi`, `integral_normSq_knotheTransport_sub_le`,
   proving the additive-constant-free `2 Ent` bound only when `f` is continuous and bounded strictly
   away from zero and above, `0 < c₁ ≤ f x ≤ c₂`);
3. **Relaxed `2 Ent + 1` Exact-Marginal Rejection-Split Coupling on Compactly Supported Densities**
   (`stdNormalFin_relaxed_T2_coupling`, `stdNormalPi_relaxed_T2_coupling`): for continuous
   non-negative compactly supported probability densities `f` (`∀ x, R² < ∑ i, x_i² → f x = 0`),
   regularizes `f` away from zero via a single-`ε` mixture and establishes the relaxed transport
   bound `E[‖W - Z‖²] ≤ 2 Ent_γ(f) + 1` (carrying an additive `+ 1` slack, unlike the standard
   general Talagrand `T₂(1)` inequality without an additive constant). The downstream tile-entropy
   estimate in `TileTreeGaugeAndEntropy` explicitly accounts for this `+ 1` term.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped BigOperators ENNReal NNReal

/-! ## Section 1: Parametric 1D Monotone Quantile Map on Strictly Positive Bounded Densities -/

/-- Standard normal Lebesgue density `φ(x) = (2π)^(-1/2) exp(-x² / 2)`. -/
noncomputable abbrev stdNormalPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

private theorem stdNormalPDF_eq (x : ℝ) :
    stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [stdNormalPDF, gaussianPDFReal]

private theorem continuous_stdNormalPDF : Continuous stdNormalPDF := by
  have hfn : stdNormalPDF = fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) :=
    funext stdNormalPDF_eq
  rw [hfn]
  exact continuous_const.mul (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2))

private theorem stdNormalPDF_pos (x : ℝ) : 0 < stdNormalPDF x :=
  gaussianPDFReal_pos 0 1 x (by norm_num)

private theorem stdNormalPDF_nonneg (x : ℝ) : 0 ≤ stdNormalPDF x :=
  le_of_lt (stdNormalPDF_pos x)

private theorem integrable_stdNormalPDF : Integrable stdNormalPDF volume :=
  integrable_gaussianPDFReal 0 1

private theorem hasDerivAt_stdNormalPDF (x : ℝ) :
    HasDerivAt stdNormalPDF (-x * stdNormalPDF x) x := by
  have hfn : stdNormalPDF = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
    funext stdNormalPDF_eq
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      (-x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))) x := by
    convert (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
    ring
  rw [← hfn, ← stdNormalPDF_eq x] at h2
  exact h2

private theorem integral_stdNormalMeasure_eq (h : ℝ → ℝ) :
    (∫ x : ℝ, h x ∂stdNormalMeasure) = ∫ x : ℝ, h x * stdNormalPDF x := by
  rw [stdNormalMeasure, gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hmeas : AEMeasurable (gaussianPDF 0 1) volume := (measurable_gaussianPDF 0 1).aemeasurable
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), gaussianPDF 0 1 x < ∞ :=
    Eventually.of_forall fun _ => gaussianPDF_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [gaussianPDF, ENNReal.toReal_ofReal (stdNormalPDF_nonneg x), smul_eq_mul]
  exact mul_comm _ _

private theorem withDensity_stdNormalMeasure_Iic {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) {c₂ : ℝ} (hg_hi : ∀ x, g x ≤ c₂) (y : ℝ) :
    (stdNormalMeasure.withDensity (fun x => ENNReal.ofReal (g x))) (Set.Iic y) =
      ENNReal.ofReal (∫ t in Set.Iic y, g t * stdNormalPDF t) := by
  have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
  rw [stdNormalMeasure, gaussianReal_of_var_ne_zero 0 hv]
  have hwd : (volume.withDensity (gaussianPDF 0 1)).withDensity (fun x => ENNReal.ofReal (g x)) =
      volume.withDensity (fun x => gaussianPDF 0 1 x * ENNReal.ofReal (g x)) :=
    (withDensity_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
      (ENNReal.continuous_ofReal.comp hg_cont).aemeasurable).symm
  rw [hwd, withDensity_apply _ measurableSet_Iic]
  have hint : IntegrableOn (fun t => g t * stdNormalPDF t) (Set.Iic y) volume := by
    refine ((integrable_stdNormalPDF.const_mul (max 0 c₂)).mono
      (hg_cont.mul continuous_stdNormalPDF).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)).integrableOn
    dsimp only [Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t)),
      Real.norm_of_nonneg (mul_nonneg (le_max_left 0 c₂) (stdNormalPDF_nonneg t))]
    exact mul_le_mul_of_nonneg_right (le_trans (hg_hi t) (le_max_right 0 c₂)) (stdNormalPDF_nonneg t)
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun t => mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t))]
  refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [gaussianPDF, stdNormalPDF, ENNReal.ofReal_mul (hg_nn t), mul_comm]

/-- Weighted Gaussian CDF `F_g(y) = ∫_{-∞}^y g(t) φ(t) dt`. -/
noncomputable def weightedCDF (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in Set.Iic y, g t * stdNormalPDF t

private theorem integrable_mul_stdNormalPDF {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) {c₂ : ℝ} (hg_hi : ∀ x, g x ≤ c₂) :
    Integrable (fun t => g t * stdNormalPDF t) volume := by
  refine (integrable_stdNormalPDF.const_mul (max 0 c₂)).mono
    (hg_cont.mul continuous_stdNormalPDF).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t)),
    Real.norm_of_nonneg (mul_nonneg (le_max_left 0 c₂) (stdNormalPDF_nonneg t))]
  exact mul_le_mul_of_nonneg_right (le_trans (hg_hi t) (le_max_right 0 c₂)) (stdNormalPDF_nonneg t)

private theorem weightedCDF_eq_add_intervalIntegral {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) {c₂ : ℝ} (hg_hi : ∀ x, g x ≤ c₂) (y : ℝ) :
    weightedCDF g y = weightedCDF g 0 + ∫ t in (0 : ℝ)..y, g t * stdNormalPDF t := by
  have hint := integrable_mul_stdNormalPDF hg_cont hg_nn hg_hi
  unfold weightedCDF
  rcases le_total 0 y with hy | hy
  · rw [intervalIntegral.integral_of_le hy]
    have hunion : Set.Iic y = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 y := (Iic_union_Ioc_eq_Iic hy).symm
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 y) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1 ht2.1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
  · rw [intervalIntegral.integral_of_ge hy]
    have hunion : Set.Iic (0 : ℝ) = Set.Iic y ∪ Set.Ioc y 0 := (Iic_union_Ioc_eq_Iic hy).symm
    have hdisj : Disjoint (Set.Iic y) (Set.Ioc y 0) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1 ht2.1
    have h0 : (∫ t in Set.Iic (0 : ℝ), g t * stdNormalPDF t) =
        (∫ t in Set.Iic y, g t * stdNormalPDF t) + (∫ t in Set.Ioc y 0, g t * stdNormalPDF t) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn
    linarith

private theorem hasDerivAt_weightedCDF {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) {c₂ : ℝ} (hg_hi : ∀ x, g x ≤ c₂) (y : ℝ) :
    HasDerivAt (weightedCDF g) (g y * stdNormalPDF y) y := by
  have hfn : weightedCDF g = fun x => weightedCDF g 0 + ∫ t in (0 : ℝ)..x, g t * stdNormalPDF t :=
    funext (weightedCDF_eq_add_intervalIntegral hg_cont hg_nn hg_hi)
  rw [hfn]
  have hc : Continuous (fun t => g t * stdNormalPDF t) := hg_cont.mul continuous_stdNormalPDF
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right
    (hc.intervalIntegrable 0 y) (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt).hasDerivAt
  exact hd.const_add (weightedCDF g 0)

private theorem continuous_weightedCDF {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) {c₂ : ℝ} (hg_hi : ∀ x, g x ≤ c₂) :
    Continuous (weightedCDF g) :=
  continuous_iff_continuousAt.mpr fun y =>
    (hasDerivAt_weightedCDF hg_cont hg_nn hg_hi y).differentiableAt.continuousAt

private theorem strictMono_weightedCDF {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂) :
    StrictMono (weightedCDF g) := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  refine strictMonoOn_univ.mp (strictMonoOn_of_deriv_pos convex_univ
    (continuous_weightedCDF hg_cont hg_nn hg_hi).continuousOn fun y _ => ?_)
  rw [(hasDerivAt_weightedCDF hg_cont hg_nn hg_hi y).deriv]
  exact mul_pos (lt_of_lt_of_le hc₁ (hg_low y)) (stdNormalPDF_pos y)

private theorem weightedCDF_mem_Ioo {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) (y : ℝ) :
    weightedCDF g y ∈ Set.Ioo (0 : ℝ) 1 := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  have hsm := strictMono_weightedCDF hg_cont hc₁ hg_low hg_hi
  have hint := integrable_mul_stdNormalPDF hg_cont hg_nn hg_hi
  have h0 : 0 ≤ weightedCDF g (y - 1) :=
    setIntegral_nonneg measurableSet_Iic fun t _ => mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t)
  have h1 : weightedCDF g (y + 1) ≤ 1 := by
    have hle : weightedCDF g (y + 1) ≤ ∫ t : ℝ, g t * stdNormalPDF t := by
      unfold weightedCDF
      have hsub := setIntegral_mono_set hint.integrableOn
        (Eventually.of_forall fun t => mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t))
        (Eventually.of_forall fun t (_ : t ∈ Set.Iic (y + 1)) => Set.mem_univ t)
      rwa [Measure.restrict_univ] at hsub
    rwa [← integral_stdNormalMeasure_eq, hg_int] at hle
  exact ⟨lt_of_le_of_lt h0 (hsm (by linarith)), lt_of_lt_of_le (hsm (by linarith)) h1⟩

private theorem tendsto_weightedCDF_atBot {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂) :
    Tendsto (weightedCDF g) atBot (𝓝 0) := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  have hint := integrable_mul_stdNormalPDF hg_cont hg_nn hg_hi
  have hfn : weightedCDF g = fun y : ℝ =>
      ∫ t : ℝ, (Set.Iic y).indicator (fun s => g s * stdNormalPDF s) t := by
    funext y; unfold weightedCDF; exact (integral_indicator measurableSet_Iic).symm
  rw [hfn]
  have hlim : (0 : ℝ) = ∫ _t : ℝ, (0 : ℝ) := by simp
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => g t * stdNormalPDF t)
    (Eventually.of_forall fun y =>
      (hg_cont.mul continuous_stdNormalPDF).aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun y => Eventually.of_forall fun t => ?_)
    hint (Eventually.of_forall fun t => ?_)
  · by_cases ht : t ∈ Set.Iic y
    · rw [Set.indicator_of_mem ht,
        Real.norm_of_nonneg (mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t))]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t)
  · refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atBot]
    refine ⟨t - 1, fun y hy => ?_⟩
    have hnot : t ∉ Set.Iic y := by simp; linarith
    simp [Set.indicator_of_notMem hnot]

private theorem tendsto_weightedCDF_atTop {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) :
    Tendsto (weightedCDF g) atTop (𝓝 1) := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  have hint := integrable_mul_stdNormalPDF hg_cont hg_nn hg_hi
  have hfn : weightedCDF g = fun y : ℝ =>
      ∫ t : ℝ, (Set.Iic y).indicator (fun s => g s * stdNormalPDF s) t := by
    funext y; unfold weightedCDF; exact (integral_indicator measurableSet_Iic).symm
  rw [hfn]
  have hlim : (1 : ℝ) = ∫ t : ℝ, g t * stdNormalPDF t := by
    rw [← integral_stdNormalMeasure_eq, hg_int]
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => g t * stdNormalPDF t)
    (Eventually.of_forall fun y =>
      (hg_cont.mul continuous_stdNormalPDF).aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun y => Eventually.of_forall fun t => ?_)
    hint (Eventually.of_forall fun t => ?_)
  · by_cases ht : t ∈ Set.Iic y
    · rw [Set.indicator_of_mem ht,
        Real.norm_of_nonneg (mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t))]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (hg_nn t) (stdNormalPDF_nonneg t)
  · refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨t, fun y hy => ?_⟩
    have hmem : t ∈ Set.Iic y := hy
    simp [Set.indicator_of_mem hmem]

private theorem exists_weightedCDF_eq {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ y : ℝ, weightedCDF g y = p := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  have hcont := continuous_weightedCDF hg_cont hg_nn hg_hi
  have hbot := (tendsto_weightedCDF_atBot hg_cont hc₁ hg_low hg_hi).eventually (gt_mem_nhds hp.1)
  have htop := (tendsto_weightedCDF_atTop hg_cont hc₁ hg_low hg_hi hg_int).eventually
    (lt_mem_nhds hp.2)
  rw [eventually_atBot] at hbot
  rw [eventually_atTop] at htop
  rcases hbot with ⟨a, ha⟩
  rcases htop with ⟨b, hb⟩
  let L : ℝ := min a b
  let R : ℝ := max a b
  have hLR : L ≤ R := le_trans (min_le_left a b) (le_max_left a b)
  have hFL : weightedCDF g L < p := ha L (min_le_left a b)
  have hFR : p < weightedCDF g R := hb R (le_max_right a b)
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc hLR hcont.continuousOn ⟨le_of_lt hFL, le_of_lt hFR⟩
  exact ⟨y, hy⟩

/-- Standard normal CDF `Φ(z) = ∫_{-∞}^z φ(t) dt`. -/
noncomputable abbrev stdNormalCDF (z : ℝ) : ℝ :=
  weightedCDF (fun _ => (1 : ℝ)) z

private theorem stdNormal_one_int : (∫ _x : ℝ, (1 : ℝ) ∂stdNormalMeasure) = 1 := by
  simp

private theorem stdNormalCDF_mem_Ioo (z : ℝ) : stdNormalCDF z ∈ Set.Ioo (0 : ℝ) 1 :=
  weightedCDF_mem_Ioo continuous_const zero_lt_one (fun _ => le_rfl) (fun _ => le_rfl)
    stdNormal_one_int z

/-- Totalized 1D quantile `F_g⁻¹(p)` (defined by `Classical.choose` when `∃ y, F_g(y) = p`, else `0`). -/
noncomputable def quantile1D (g : ℝ → ℝ) (p : ℝ) : ℝ :=
  open Classical in
  if h : ∃ y : ℝ, weightedCDF g y = p then Classical.choose h else 0

private theorem weightedCDF_quantile1D {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    weightedCDF g (quantile1D g p) = p := by
  have hex := exists_weightedCDF_eq hg_cont hc₁ hg_low hg_hi hg_int hp
  unfold quantile1D
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- 1D monotone Gaussian transport map `T_g(z) = F_g⁻¹(Φ(z))`. -/
noncomputable def transport1D (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  quantile1D g (stdNormalCDF z)

private theorem weightedCDF_transport1D {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) (z : ℝ) :
    weightedCDF g (transport1D g z) = stdNormalCDF z :=
  weightedCDF_quantile1D hg_cont hc₁ hg_low hg_hi hg_int (stdNormalCDF_mem_Ioo z)

private theorem strictMono_transport1D {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) :
    StrictMono (transport1D g) := by
  have hsm_g := strictMono_weightedCDF hg_cont hc₁ hg_low hg_hi
  have hsm_0 := strictMono_weightedCDF continuous_const zero_lt_one
    (fun _ => le_rfl) (fun _ => le_rfl)
  intro z₁ z₂ hz
  by_contra hnot
  have hle : transport1D g z₂ ≤ transport1D g z₁ := not_lt.mp hnot
  have hfle : weightedCDF g (transport1D g z₂) ≤ weightedCDF g (transport1D g z₁) :=
    hsm_g.monotone hle
  rw [weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int,
    weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int] at hfle
  exact not_lt_of_ge hfle (hsm_0 hz)

/-- Joint continuity of the parametric 1D monotone quantile map `(θ, z) ↦ transport1D (g θ) z`. -/
private theorem continuous_parametric_transport1D {Θ : Type*} [TopologicalSpace Θ]
    [FirstCountableTopology Θ]
    {g : Θ → ℝ → ℝ} (hg_cont : Continuous (fun p : Θ × ℝ => g p.1 p.2))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ θ x, c₁ ≤ g θ x) (hg_hi : ∀ θ x, g θ x ≤ c₂)
    (hg_int : ∀ θ, (∫ x, g θ x ∂stdNormalMeasure) = 1) :
    Continuous (fun p : Θ × ℝ => transport1D (g p.1) p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨θ₀, z₀⟩ => ?_
  have hgθ_cont : ∀ θ : Θ, Continuous (g θ) :=
    fun θ => hg_cont.comp (continuous_const.prodMk continuous_id)
  have hg_nn : ∀ θ x, 0 ≤ g θ x := fun θ x => le_trans (le_of_lt hc₁) (hg_low θ x)
  have hparam_cdf : ∀ y : ℝ, Continuous (fun θ : Θ => weightedCDF (g θ) y) := by
    intro y
    unfold weightedCDF
    refine MeasureTheory.continuous_of_dominated
      (bound := fun t => c₂ * stdNormalPDF t)
      (fun θ => ((hgθ_cont θ).mul continuous_stdNormalPDF).aestronglyMeasurable)
      (fun θ => Eventually.of_forall fun t => ?_)
      ((integrable_stdNormalPDF.const_mul c₂).integrableOn)
      (Eventually.of_forall fun t =>
        (hg_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn θ t) (stdNormalPDF_nonneg t))]
    exact mul_le_mul_of_nonneg_right (hg_hi θ t) (stdNormalPDF_nonneg t)
  have hΦ_cont : Continuous stdNormalCDF :=
    continuous_weightedCDF continuous_const (fun _ => zero_le_one) (fun _ => le_rfl)
  let y₀ : ℝ := transport1D (g θ₀) z₀
  have hy₀_eq : weightedCDF (g θ₀) y₀ = stdNormalCDF z₀ :=
    weightedCDF_transport1D (hgθ_cont θ₀) hc₁ (hg_low θ₀) (hg_hi θ₀) (hg_int θ₀) z₀
  have hsm₀ := strictMono_weightedCDF (hgθ_cont θ₀) hc₁ (hg_low θ₀) (hg_hi θ₀)
  change Tendsto (fun p : Θ × ℝ => transport1D (g p.1) p.2) (𝓝 (θ₀, z₀)) (𝓝 y₀)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt_low : weightedCDF (g θ₀) (y₀ - ε) < stdNormalCDF z₀ := by
    rw [← hy₀_eq]; exact hsm₀ (by linarith)
  have hlt_hi : stdNormalCDF z₀ < weightedCDF (g θ₀) (y₀ + ε) := by
    rw [← hy₀_eq]; exact hsm₀ (by linarith)
  let η : ℝ := min (stdNormalCDF z₀ - weightedCDF (g θ₀) (y₀ - ε))
    (weightedCDF (g θ₀) (y₀ + ε) - stdNormalCDF z₀) / 3
  have hη1 : η ≤ (stdNormalCDF z₀ - weightedCDF (g θ₀) (y₀ - ε)) / 3 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hη2 : η ≤ (weightedCDF (g θ₀) (y₀ + ε) - stdNormalCDF z₀) / 3 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hη_pos : 0 < η := by
    dsimp only [η]
    have : 0 < min (stdNormalCDF z₀ - weightedCDF (g θ₀) (y₀ - ε))
        (weightedCDF (g θ₀) (y₀ + ε) - stdNormalCDF z₀) :=
      lt_min (by linarith) (by linarith)
    linarith
  have hc_low : Continuous (fun p : Θ × ℝ => weightedCDF (g p.1) (y₀ - ε)) :=
    (hparam_cdf (y₀ - ε)).comp continuous_fst
  have hc_hi : Continuous (fun p : Θ × ℝ => weightedCDF (g p.1) (y₀ + ε)) :=
    (hparam_cdf (y₀ + ε)).comp continuous_fst
  have hc_Φ : Continuous (fun p : Θ × ℝ => stdNormalCDF p.2) :=
    hΦ_cont.comp continuous_snd
  have hev_low : ∀ᶠ p : Θ × ℝ in 𝓝 (θ₀, z₀),
      weightedCDF (g p.1) (y₀ - ε) < weightedCDF (g θ₀) (y₀ - ε) + η :=
    hc_low.continuousAt.eventually (gt_mem_nhds (by dsimp; linarith))
  have hev_hi : ∀ᶠ p : Θ × ℝ in 𝓝 (θ₀, z₀),
      weightedCDF (g θ₀) (y₀ + ε) - η < weightedCDF (g p.1) (y₀ + ε) :=
    hc_hi.continuousAt.eventually (lt_mem_nhds (by dsimp; linarith))
  have hev_Φ1 : ∀ᶠ p : Θ × ℝ in 𝓝 (θ₀, z₀),
      stdNormalCDF z₀ - η < stdNormalCDF p.2 :=
    hc_Φ.continuousAt.eventually (lt_mem_nhds (by dsimp; linarith))
  have hev_Φ2 : ∀ᶠ p : Θ × ℝ in 𝓝 (θ₀, z₀),
      stdNormalCDF p.2 < stdNormalCDF z₀ + η :=
    hc_Φ.continuousAt.eventually (gt_mem_nhds (by dsimp; linarith))
  refine (hev_low.and (hev_hi.and (hev_Φ1.and hev_Φ2))).mono ?_
  rintro ⟨θ, z⟩ ⟨hlow_p, hhi_p, hΦ1_p, hΦ2_p⟩
  have hsm_θ := strictMono_weightedCDF (hgθ_cont θ) hc₁ (hg_low θ) (hg_hi θ)
  have hTz_eq : weightedCDF (g θ) (transport1D (g θ) z) = stdNormalCDF z :=
    weightedCDF_transport1D (hgθ_cont θ) hc₁ (hg_low θ) (hg_hi θ) (hg_int θ) z
  have h1 : y₀ - ε < transport1D (g θ) z := by
    by_contra hnot
    have hle : weightedCDF (g θ) (transport1D (g θ) z) ≤ weightedCDF (g θ) (y₀ - ε) :=
      hsm_θ.monotone (not_lt.mp hnot)
    rw [hTz_eq] at hle
    linarith
  have h2 : transport1D (g θ) z < y₀ + ε := by
    by_contra hnot
    have hle : weightedCDF (g θ) (y₀ + ε) ≤ weightedCDF (g θ) (transport1D (g θ) z) :=
      hsm_θ.monotone (not_lt.mp hnot)
    rw [hTz_eq] at hle
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem continuous_transport1D {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) :
    Continuous (transport1D g) := by
  have hp := continuous_parametric_transport1D (Θ := Unit) (g := fun _ => g)
    (hg_cont.comp continuous_snd) hc₁ (fun _ => hg_low) (fun _ => hg_hi) (fun _ => hg_int)
  exact hp.comp ((continuous_const (y := ())).prodMk continuous_id)

private theorem hasDerivAt_transport1D {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) (z₀ : ℝ) :
    HasDerivAt (transport1D g)
      (stdNormalPDF z₀ / (g (transport1D g z₀) * stdNormalPDF (transport1D g z₀))) z₀ := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  let T := transport1D g
  let y₀ := T z₀
  have hT_cont := continuous_transport1D hg_cont hc₁ hg_low hg_hi hg_int
  have hT_sm := strictMono_transport1D hg_cont hc₁ hg_low hg_hi hg_int
  have hF_deriv : HasDerivAt (weightedCDF g) (g y₀ * stdNormalPDF y₀) y₀ :=
    hasDerivAt_weightedCDF hg_cont hg_nn hg_hi y₀
  have hΦ_deriv : HasDerivAt stdNormalCDF (stdNormalPDF z₀) z₀ := by
    simpa [one_mul] using hasDerivAt_weightedCDF continuous_const
      (fun _ => zero_le_one) (fun _ => le_rfl) z₀
  have hdenom_pos : 0 < g y₀ * stdNormalPDF y₀ :=
    mul_pos (lt_of_lt_of_le hc₁ (hg_low y₀)) (stdNormalPDF_pos y₀)
  rw [hasDerivAt_iff_tendsto_slope]
  have hT_nhds : Tendsto T (𝓝[≠] z₀) (𝓝[≠] y₀) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hT_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => hT_sm.injective.ne hz⟩
  have hF_slope : Tendsto (fun z => slope (weightedCDF g) y₀ (T z)) (𝓝[≠] z₀)
      (𝓝 (g y₀ * stdNormalPDF y₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hF_deriv).comp hT_nhds
  have hΦ_slope : Tendsto (slope stdNormalCDF z₀) (𝓝[≠] z₀) (𝓝 (stdNormalPDF z₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hΦ_deriv
  have hquot := hΦ_slope.div hF_slope (ne_of_gt hdenom_pos)
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hTz_ne : T z - y₀ ≠ 0 := sub_ne_zero.mpr (hT_sm.injective.ne hz)
  have hz_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  have hCDF_ne : stdNormalCDF z - stdNormalCDF z₀ ≠ 0 :=
    sub_ne_zero.mpr ((strictMono_weightedCDF continuous_const zero_lt_one
      (fun _ => le_rfl) (fun _ => le_rfl)).injective.ne hz)
  dsimp only [Pi.div_apply, y₀, T]
  rw [slope_def_field, slope_def_field, slope_def_field,
    weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z,
    weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z₀]
  field_simp [hTz_ne, hz_ne, hCDF_ne]

/-- **1D Pushforward Identity**: `transport1D g` pushes `stdNormalMeasure` to
`stdNormalMeasure.withDensity (ENNReal.ofReal ∘ g)`. -/
private theorem map_transport1D_stdNormalMeasure {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) :
    stdNormalMeasure.map (transport1D g) =
      stdNormalMeasure.withDensity (fun y => ENNReal.ofReal (g y)) := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  have hT_cont := continuous_transport1D hg_cont hc₁ hg_low hg_hi hg_int
  have hsm_g := strictMono_weightedCDF hg_cont hc₁ hg_low hg_hi
  have hsm_0 := strictMono_weightedCDF continuous_const zero_lt_one
    (fun _ => le_rfl) (fun _ => le_rfl)
  have : IsFiniteMeasure (stdNormalMeasure.map (transport1D g)) :=
    ⟨by rw [Measure.map_apply hT_cont.measurable MeasurableSet.univ]; simp⟩
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hT_cont.measurable measurableSet_Iic]
  let zy : ℝ := quantile1D (fun _ => (1 : ℝ)) (weightedCDF g y)
  have hzy_eq : stdNormalCDF zy = weightedCDF g y :=
    weightedCDF_quantile1D continuous_const zero_lt_one (fun _ => le_rfl) (fun _ => le_rfl)
      stdNormal_one_int (weightedCDF_mem_Ioo hg_cont hc₁ hg_low hg_hi hg_int y)
  have hpre : transport1D g ⁻¹' Set.Iic y = Set.Iic zy := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor
    · intro hle
      have hf : weightedCDF g (transport1D g z) ≤ weightedCDF g y := hsm_g.monotone hle
      rw [weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z, ← hzy_eq] at hf
      by_contra hnot
      exact not_lt_of_ge hf (hsm_0 (not_le.mp hnot))
    · intro hle
      have hf : stdNormalCDF z ≤ stdNormalCDF zy := hsm_0.monotone hle
      rw [← weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z, hzy_eq] at hf
      by_contra hnot
      exact not_lt_of_ge hf (hsm_g (not_le.mp hnot))
  rw [hpre]
  have h1 := withDensity_stdNormalMeasure_Iic continuous_const (fun _ => zero_le_one)
    (fun _ => le_rfl) zy
  have hwd1 : (stdNormalMeasure.withDensity fun _ : ℝ => ENNReal.ofReal (1 : ℝ)) =
      stdNormalMeasure := by simp
  rw [hwd1] at h1
  rw [h1, show (∫ t in Set.Iic zy, (1 : ℝ) * stdNormalPDF t) = stdNormalCDF zy from rfl,
    hzy_eq, withDensity_stdNormalMeasure_Iic hg_cont hg_nn hg_hi y]
  rfl

private theorem weightedCDF_add_Ioi_eq_one {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) {c₂ : ℝ} (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) (y : ℝ) :
    weightedCDF g y + (∫ t in Set.Ioi y, g t * stdNormalPDF t) = 1 := by
  have hint := integrable_mul_stdNormalPDF hg_cont hg_nn hg_hi
  unfold weightedCDF
  have hunion : Set.Iic y ∪ Set.Ioi y = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic y) (Set.Ioi y) := Set.Iic_disjoint_Ioi le_rfl
  rw [← setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn,
    hunion, setIntegral_univ, ← integral_stdNormalMeasure_eq, hg_int]

private theorem setIntegral_Ioi_shift (f : ℝ → ℝ) (a c : ℝ) :
    (∫ t in Set.Ioi (a + c), f t) = ∫ u in Set.Ioi a, f (u + c) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun t => (Set.Ioi (a + c)).indicator f t) c]
  congr 1; funext u
  by_cases hu : u ∈ Set.Ioi a
  · have huc : u + c ∈ Set.Ioi (a + c) := by simp at hu ⊢; linarith
    rw [Set.indicator_of_mem huc, Set.indicator_of_mem hu]
  · have huc : u + c ∉ Set.Ioi (a + c) := by simp at hu ⊢; linarith
    rw [Set.indicator_of_notMem huc, Set.indicator_of_notMem hu]

private theorem setIntegral_Iic_shift (f : ℝ → ℝ) (a c : ℝ) :
    (∫ t in Set.Iic (a + c), f t) = ∫ u in Set.Iic a, f (u + c) := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self (fun t => (Set.Iic (a + c)).indicator f t) c]
  congr 1; funext u
  by_cases hu : u ∈ Set.Iic a
  · have huc : u + c ∈ Set.Iic (a + c) := by simp at hu ⊢; linarith
    rw [Set.indicator_of_mem huc, Set.indicator_of_mem hu]
  · have huc : u + c ∉ Set.Iic (a + c) := by simp at hu ⊢; linarith
    rw [Set.indicator_of_notMem huc, Set.indicator_of_notMem hu]

/-- **Uniform 1D Gaussian Tail-Shift Displacement Bound**:
For `0 < c₁ ≤ g x ≤ c₂` with `∫ g ∂γ₁ = 1`, `|transport1D g z - z| ≤ 2 K` globally on `ℝ`. -/
noncomputable def transportBound1D (c₁ c₂ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * max (-Real.log c₁) (max (Real.log c₂) 1))

private theorem transportBound1D_nonneg (c₁ c₂ : ℝ) : 0 ≤ transportBound1D c₁ c₂ := by
  unfold transportBound1D; positivity

private theorem abs_transport1D_sub_le {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) (z : ℝ) :
    |transport1D g z - z| ≤ transportBound1D c₁ c₂ := by
  have hg_nn : ∀ x, 0 ≤ g x := fun x => le_trans (le_of_lt hc₁) (hg_low x)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ (le_trans (hg_low 0) (hg_hi 0))
  let M : ℝ := max (-Real.log c₁) (max (Real.log c₂) 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
    (le_trans (le_max_right _ _) (le_max_right _ _))
  let K : ℝ := Real.sqrt (2 * M)
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hK_sq : K ^ 2 / 2 = M := by
    dsimp only [K]; rw [Real.sq_sqrt (by positivity)]; ring
  have hexp_c1 : c₁⁻¹ ≤ Real.exp (K ^ 2 / 2) := by
    rw [hK_sq, ← Real.exp_log hc₁, ← Real.exp_neg, Real.exp_le_exp]
    exact le_max_left _ _
  have hexp_c2 : Real.exp (-K ^ 2 / 2) ≤ c₂⁻¹ := by
    have h1 : -K ^ 2 / 2 = -(K ^ 2 / 2) := by ring
    rw [h1, hK_sq, ← Real.exp_log hc₂_pos, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hsm_g := strictMono_weightedCDF hg_cont hc₁ hg_low hg_hi
  have hint_g := integrable_mul_stdNormalPDF hg_cont hg_nn hg_hi
  -- Case 1: z ≥ 0 → T z ≤ z + K
  have h_up_nonneg : ∀ z : ℝ, 0 ≤ z → transport1D g z ≤ z + K := by
    intro z hz
    have h1 : 1 - weightedCDF g (z + K) ≤ 1 - stdNormalCDF z := by
      have eq1 := weightedCDF_add_Ioi_eq_one hg_cont hg_nn hg_hi hg_int (z + K)
      have eq0 := weightedCDF_add_Ioi_eq_one continuous_const (fun _ => zero_le_one)
        (fun _ => le_rfl) stdNormal_one_int z
      have hsub1 : 1 - weightedCDF g (z + K) = ∫ t in Set.Ioi (z + K), g t * stdNormalPDF t := by
        linarith
      have hsub0 : 1 - stdNormalCDF z = ∫ u in Set.Ioi z, stdNormalPDF u := by
        simp only [one_mul] at eq0; linarith
      rw [hsub1, hsub0]
      have hle1 : (∫ t in Set.Ioi (z + K), g t * stdNormalPDF t) ≤
          ∫ t in Set.Ioi (z + K), c₂ * stdNormalPDF t :=
        setIntegral_mono_on hint_g.integrableOn
          (integrable_stdNormalPDF.const_mul c₂).integrableOn measurableSet_Ioi
          fun t _ => mul_le_mul_of_nonneg_right (hg_hi t) (stdNormalPDF_nonneg t)
      rw [integral_const_mul, setIntegral_Ioi_shift stdNormalPDF z K] at hle1
      have hshift_int : Integrable (fun u => stdNormalPDF (u + K)) volume :=
        integrable_stdNormalPDF.comp_add_right K
      have hle2 : (∫ u in Set.Ioi z, stdNormalPDF (u + K)) ≤
          ∫ u in Set.Ioi z, c₂⁻¹ * stdNormalPDF u := by
        refine setIntegral_mono_on hshift_int.integrableOn
          (integrable_stdNormalPDF.const_mul c₂⁻¹).integrableOn measurableSet_Ioi fun u hu => ?_
        have hu_nn : 0 ≤ u := le_trans hz (le_of_lt hu)
        rw [stdNormalPDF_eq (u + K), stdNormalPDF_eq u]
        have hexp_le : Real.exp (-(u + K) ^ 2 / 2) ≤
            Real.exp (-K ^ 2 / 2) * Real.exp (-u ^ 2 / 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
        calc
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u + K) ^ 2 / 2)
              ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
                (Real.exp (-K ^ 2 / 2) * Real.exp (-u ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = Real.exp (-K ^ 2 / 2) *
                ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by ring
          _ ≤ c₂⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right hexp_c2 (by positivity)
      rw [integral_const_mul] at hle2
      have hm := mul_le_mul_of_nonneg_left hle2 (le_of_lt hc₂_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc₂_pos), one_mul] at hm
      exact le_trans hle1 hm
    have hF : weightedCDF g (transport1D g z) ≤ weightedCDF g (z + K) := by
      rw [weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z]; linarith
    by_contra hnot
    exact not_lt_of_ge hF (hsm_g (not_le.mp hnot))
  -- Case 2: z ≥ K → z - K ≤ T z
  have h_low_ge_K : ∀ z : ℝ, K ≤ z → z - K ≤ transport1D g z := by
    intro z hz
    have h1 : 1 - stdNormalCDF z ≤ 1 - weightedCDF g (z - K) := by
      have eq1 := weightedCDF_add_Ioi_eq_one hg_cont hg_nn hg_hi hg_int (z - K)
      have eq0 := weightedCDF_add_Ioi_eq_one continuous_const (fun _ => zero_le_one)
        (fun _ => le_rfl) stdNormal_one_int z
      have hsub1 : 1 - weightedCDF g (z - K) = ∫ t in Set.Ioi (z - K), g t * stdNormalPDF t := by
        linarith
      have hsub0 : 1 - stdNormalCDF z = ∫ u in Set.Ioi z, stdNormalPDF u := by
        simp only [one_mul] at eq0; linarith
      rw [hsub1, hsub0]
      have hge1 : (∫ t in Set.Ioi (z - K), c₁ * stdNormalPDF t) ≤
          ∫ t in Set.Ioi (z - K), g t * stdNormalPDF t :=
        setIntegral_mono_on (integrable_stdNormalPDF.const_mul c₁).integrableOn
          hint_g.integrableOn measurableSet_Ioi
          fun t _ => mul_le_mul_of_nonneg_right (hg_low t) (stdNormalPDF_nonneg t)
      have hsub_eq : z - K = z + (-K) := by ring
      rw [integral_const_mul, hsub_eq, setIntegral_Ioi_shift stdNormalPDF z (-K)] at hge1
      have hshift_int : Integrable (fun u => stdNormalPDF (u + -K)) volume :=
        integrable_stdNormalPDF.comp_add_right (-K)
      have hge2 : (∫ u in Set.Ioi z, c₁⁻¹ * stdNormalPDF u) ≤
          ∫ u in Set.Ioi z, stdNormalPDF (u + -K) := by
        refine setIntegral_mono_on (integrable_stdNormalPDF.const_mul c₁⁻¹).integrableOn
          hshift_int.integrableOn measurableSet_Ioi fun u hu => ?_
        have hu_ge : K ≤ u := le_trans hz (le_of_lt hu)
        rw [stdNormalPDF_eq (u + -K), stdNormalPDF_eq u]
        have hexp_ge : c₁⁻¹ * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(u + -K) ^ 2 / 2) := by
          calc
            c₁⁻¹ * Real.exp (-u ^ 2 / 2)
                ≤ Real.exp (K ^ 2 / 2) * Real.exp (-u ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_right hexp_c1 (le_of_lt (Real.exp_pos _))
            _ = Real.exp (K ^ 2 / 2 + (-u ^ 2 / 2)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(u + -K) ^ 2 / 2) := by
                  apply Real.exp_le_exp.mpr
                  nlinarith
        calc
          c₁⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
              = (Real.sqrt (2 * Real.pi))⁻¹ * (c₁⁻¹ * Real.exp (-u ^ 2 / 2)) := by ring
          _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u + -K) ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      rw [integral_const_mul] at hge2
      have hm := mul_le_mul_of_nonneg_left hge2 (le_of_lt hc₁)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc₁), one_mul] at hm
      rw [← hsub_eq] at hge1
      exact le_trans hm hge1
    have hF : weightedCDF g (z - K) ≤ weightedCDF g (transport1D g z) := by
      rw [weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z]; linarith
    by_contra hnot
    exact not_lt_of_ge hF (hsm_g (not_le.mp hnot))
  -- Case 3: z ≤ 0 → z - K ≤ T z
  have h_low_nonpos : ∀ z : ℝ, z ≤ 0 → z - K ≤ transport1D g z := by
    intro z hz
    have h1 : weightedCDF g (z - K) ≤ stdNormalCDF z := by
      unfold weightedCDF stdNormalCDF
      have hle1 : (∫ t in Set.Iic (z - K), g t * stdNormalPDF t) ≤
          ∫ t in Set.Iic (z - K), c₂ * stdNormalPDF t :=
        setIntegral_mono_on hint_g.integrableOn
          (integrable_stdNormalPDF.const_mul c₂).integrableOn measurableSet_Iic
          fun t _ => mul_le_mul_of_nonneg_right (hg_hi t) (stdNormalPDF_nonneg t)
      have hsub_eq : z - K = z + (-K) := by ring
      rw [integral_const_mul, hsub_eq, setIntegral_Iic_shift stdNormalPDF z (-K)] at hle1
      have hshift_int : Integrable (fun u => stdNormalPDF (u + -K)) volume :=
        integrable_stdNormalPDF.comp_add_right (-K)
      have hle2 : (∫ u in Set.Iic z, stdNormalPDF (u + -K)) ≤
          ∫ u in Set.Iic z, c₂⁻¹ * stdNormalPDF u := by
        refine setIntegral_mono_on hshift_int.integrableOn
          (integrable_stdNormalPDF.const_mul c₂⁻¹).integrableOn measurableSet_Iic fun u hu => ?_
        have hu_le : u ≤ 0 := le_trans hu hz
        rw [stdNormalPDF_eq (u + -K), stdNormalPDF_eq u]
        have hexp_le : Real.exp (-(u + -K) ^ 2 / 2) ≤
            Real.exp (-K ^ 2 / 2) * Real.exp (-u ^ 2 / 2) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
        calc
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u + -K) ^ 2 / 2)
              ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
                (Real.exp (-K ^ 2 / 2) * Real.exp (-u ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
          _ = Real.exp (-K ^ 2 / 2) *
                ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by ring
          _ ≤ c₂⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right hexp_c2 (by positivity)
      rw [integral_const_mul] at hle2
      have hm := mul_le_mul_of_nonneg_left hle2 (le_of_lt hc₂_pos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc₂_pos), one_mul] at hm
      rw [← hsub_eq] at hle1
      simpa [weightedCDF, one_mul] using le_trans hle1 hm
    rw [← weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z] at h1
    by_contra hnot
    exact not_lt_of_ge h1 (hsm_g (not_le.mp hnot))
  -- Case 4: z ≤ -K → T z ≤ z + K
  have h_up_le_negK : ∀ z : ℝ, z ≤ -K → transport1D g z ≤ z + K := by
    intro z hz
    have h1 : stdNormalCDF z ≤ weightedCDF g (z + K) := by
      unfold weightedCDF stdNormalCDF
      have hge1 : (∫ t in Set.Iic (z + K), c₁ * stdNormalPDF t) ≤
          ∫ t in Set.Iic (z + K), g t * stdNormalPDF t :=
        setIntegral_mono_on (integrable_stdNormalPDF.const_mul c₁).integrableOn
          hint_g.integrableOn measurableSet_Iic
          fun t _ => mul_le_mul_of_nonneg_right (hg_low t) (stdNormalPDF_nonneg t)
      rw [integral_const_mul, setIntegral_Iic_shift stdNormalPDF z K] at hge1
      have hshift_int : Integrable (fun u => stdNormalPDF (u + K)) volume :=
        integrable_stdNormalPDF.comp_add_right K
      have hge2 : (∫ u in Set.Iic z, c₁⁻¹ * stdNormalPDF u) ≤
          ∫ u in Set.Iic z, stdNormalPDF (u + K) := by
        refine setIntegral_mono_on (integrable_stdNormalPDF.const_mul c₁⁻¹).integrableOn
          hshift_int.integrableOn measurableSet_Iic fun u hu => ?_
        have hu_le : u ≤ -K := le_trans hu hz
        rw [stdNormalPDF_eq (u + K), stdNormalPDF_eq u]
        have hexp_ge : c₁⁻¹ * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(u + K) ^ 2 / 2) := by
          calc
            c₁⁻¹ * Real.exp (-u ^ 2 / 2)
                ≤ Real.exp (K ^ 2 / 2) * Real.exp (-u ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_right hexp_c1 (le_of_lt (Real.exp_pos _))
            _ = Real.exp (K ^ 2 / 2 + (-u ^ 2 / 2)) := (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(u + K) ^ 2 / 2) := by
                  apply Real.exp_le_exp.mpr; nlinarith
        calc
          c₁⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))
              = (Real.sqrt (2 * Real.pi))⁻¹ * (c₁⁻¹ * Real.exp (-u ^ 2 / 2)) := by ring
          _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u + K) ^ 2 / 2) :=
                mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      rw [integral_const_mul] at hge2
      have hm := mul_le_mul_of_nonneg_left hge2 (le_of_lt hc₁)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc₁), one_mul] at hm
      simpa [weightedCDF, one_mul] using le_trans hm hge1
    rw [← weightedCDF_transport1D hg_cont hc₁ hg_low hg_hi hg_int z] at h1
    by_contra hnot
    exact not_lt_of_ge h1 (hsm_g (not_le.mp hnot))
  have hT_mono := (strictMono_transport1D hg_cont hc₁ hg_low hg_hi hg_int).monotone
  have hT0_low : -K ≤ transport1D g 0 := by simpa using h_low_nonpos 0 le_rfl
  have hT0_up : transport1D g 0 ≤ K := by simpa using h_up_nonneg 0 le_rfl
  change |transport1D g z - z| ≤ 2 * K
  rw [abs_le]
  rcases le_total 0 z with hz | hz
  · refine ⟨?_, ?_⟩
    · rcases le_total K z with hKz | hKz
      · have := h_low_ge_K z hKz; linarith
      · have := hT_mono hz; linarith
    · have := h_up_nonneg z hz; linarith
  · refine ⟨?_, ?_⟩
    · have := h_low_nonpos z hz; linarith
    · rcases le_total z (-K) with hKz | hKz
      · have := h_up_le_negK z hKz; linarith
      · have := hT_mono hz; linarith

/-- **1D Gaussian Quadratic-Transport Bound for Strictly Positive Bounded Continuous Densities**:
For continuous `g : ℝ → [c₁, c₂]` bounded strictly away from zero (`0 < c₁`),
`∫ (T_g(z) - z)² ∂γ₁(z) ≤ 2 ∫ g(y) log g(y) ∂γ₁(y)`. -/
private theorem integral_sq_transport1D_sub_le {g : ℝ → ℝ} (hg_cont : Continuous g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hg_low : ∀ x, c₁ ≤ g x) (hg_hi : ∀ x, g x ≤ c₂)
    (hg_int : (∫ x, g x ∂stdNormalMeasure) = 1) :
    (∫ z : ℝ, (transport1D g z - z) ^ 2 ∂stdNormalMeasure) ≤
      2 * ∫ y : ℝ, g y * Real.log (g y) ∂stdNormalMeasure := by
  let T := transport1D g
  have hT_cont := continuous_transport1D hg_cont hc₁ hg_low hg_hi hg_int
  let B : ℝ := transportBound1D c₁ c₂
  have hB_nn : 0 ≤ B := transportBound1D_nonneg c₁ c₂
  have hB_bd : ∀ z : ℝ, |transport1D g z - z| ≤ B :=
    abs_transport1D_sub_le hg_cont hc₁ hg_low hg_hi hg_int
  -- Pointwise differential inequality: (T z - z)² / 2 ≤ log(g(T z)) - (z*(T z - z) - (T'(z) - 1))
  let T' : ℝ → ℝ := fun z => stdNormalPDF z / (g (T z) * stdNormalPDF (T z))
  have hT'_pos : ∀ z, 0 < T' z := fun z =>
    div_pos (stdNormalPDF_pos z)
      (mul_pos (lt_of_lt_of_le hc₁ (hg_low (T z))) (stdNormalPDF_pos (T z)))
  have hT'_cont : Continuous T' :=
    continuous_stdNormalPDF.div
      ((hg_cont.comp hT_cont).mul (continuous_stdNormalPDF.comp hT_cont))
      fun z => ne_of_gt (mul_pos (lt_of_lt_of_le hc₁ (hg_low (T z))) (stdNormalPDF_pos (T z)))
  have hlog_id : ∀ z : ℝ,
      Real.log (g (T z)) = (T z - z) ^ 2 / 2 + z * (T z - z) - Real.log (T' z) := by
    intro z
    have hgz_pos : 0 < g (T z) := lt_of_lt_of_le hc₁ (hg_low (T z))
    have hT'eq : T' z = (g (T z))⁻¹ * Real.exp (((T z) ^ 2 - z ^ 2) / 2) := by
      dsimp only [T']
      rw [stdNormalPDF_eq z, stdNormalPDF_eq (T z)]
      have hsqrt_ne : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
        inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by have := Real.two_le_pi; positivity)))
      have hrat : ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)) /
          (g (T z) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(T z) ^ 2 / 2))) =
          (g (T z))⁻¹ * (Real.exp (-z ^ 2 / 2) / Real.exp (-(T z) ^ 2 / 2)) := by
        field_simp [ne_of_gt hgz_pos, hsqrt_ne, ne_of_gt (Real.exp_pos _)]
      rw [hrat, ← Real.exp_sub]
      congr 2; ring
    rw [hT'eq, Real.log_mul (inv_ne_zero (ne_of_gt hgz_pos)) (ne_of_gt (Real.exp_pos _)),
      Real.log_inv, Real.log_exp]
    ring
  have hpt : ∀ z : ℝ,
      ((T z - z) ^ 2 / 2) * stdNormalPDF z ≤
        Real.log (g (T z)) * stdNormalPDF z -
          (z * (T z - z) - (T' z - 1)) * stdNormalPDF z := by
    intro z
    have hlog_le := Real.log_le_sub_one_of_pos (hT'_pos z)
    have h1 : (T z - z) ^ 2 / 2 ≤ Real.log (g (T z)) - (z * (T z - z) - (T' z - 1)) := by
      rw [hlog_id z]; linarith
    have hm := mul_le_mul_of_nonneg_right h1 (stdNormalPDF_nonneg z)
    linarith
  -- Antiderivative H(z) = -(T z - z) * φ(z) has H'(z) = (z * (T z - z) - (T' z - 1)) * φ(z)
  let H : ℝ → ℝ := fun z => -(T z - z) * stdNormalPDF z
  have hH_deriv : ∀ z : ℝ,
      HasDerivAt H ((z * (T z - z) - (T' z - 1)) * stdNormalPDF z) z := by
    intro z
    have hd1 : HasDerivAt (fun x => -(T x - x)) (-(T' z - 1)) z :=
      ((hasDerivAt_transport1D hg_cont hc₁ hg_low hg_hi hg_int z).sub (hasDerivAt_id z)).neg
    have hd := hd1.mul (hasDerivAt_stdNormalPDF z)
    convert hd using 1
    ring
  -- Integrate over [-R, R] for R ≥ 0 and pass to R → +∞
  have hsq_int_vol : Integrable (fun z => ((T z - z) ^ 2 / 2) * stdNormalPDF z) volume := by
    refine (integrable_stdNormalPDF.const_mul (B ^ 2 / 2)).mono
      (((hT_cont.sub continuous_id).pow 2).div_const 2 |>.mul
        continuous_stdNormalPDF).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (stdNormalPDF_nonneg z)),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (stdNormalPDF_nonneg z))]
    refine mul_le_mul_of_nonneg_right ?_ (stdNormalPDF_nonneg z)
    have hsq : (T z - z) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (T z - z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB_bd z) 2
    linarith
  have hlog_bd : ∃ L_bd : ℝ, 0 ≤ L_bd ∧ ∀ y : ℝ, |Real.log (g y)| ≤ L_bd := by
    refine ⟨max (|Real.log c₁|) (|Real.log c₂|), by positivity, fun y => ?_⟩
    have hgy_pos : 0 < g y := lt_of_lt_of_le hc₁ (hg_low y)
    have hl1 : Real.log c₁ ≤ Real.log (g y) := (Real.log_le_log_iff hc₁ hgy_pos).mpr (hg_low y)
    have hl2 : Real.log (g y) ≤ Real.log c₂ :=
      (Real.log_le_log_iff hgy_pos (lt_of_lt_of_le hgy_pos (hg_hi y))).mpr (hg_hi y)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have := neg_abs_le (Real.log c₁); have := le_max_left (|Real.log c₁|) (|Real.log c₂|)
      linarith
    · have := le_abs_self (Real.log c₂); have := le_max_right (|Real.log c₁|) (|Real.log c₂|)
      linarith
  rcases hlog_bd with ⟨L_bd, hL_nn, hL_bd⟩
  have hlog_int_vol : Integrable (fun z => Real.log (g (T z)) * stdNormalPDF z) volume := by
    refine (integrable_stdNormalPDF.const_mul L_bd).mono
      ((Real.continuousOn_log.comp_continuous (hg_cont.comp hT_cont) fun z =>
        ne_of_gt (lt_of_lt_of_le hc₁ (hg_low (T z)))).mul
        continuous_stdNormalPDF).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (stdNormalPDF_nonneg z),
      Real.norm_of_nonneg (mul_nonneg hL_nn (stdNormalPDF_nonneg z))]
    exact mul_le_mul_of_nonneg_right (hL_bd (T z)) (stdNormalPDF_nonneg z)
  have hR_ineq : ∀ R : ℝ, 0 ≤ R →
      (∫ z in Set.Ioc (-R) R, ((T z - z) ^ 2 / 2) * stdNormalPDF z) ≤
        (∫ z in Set.Ioc (-R) R, Real.log (g (T z)) * stdNormalPDF z) +
          2 * B * stdNormalPDF R := by
    intro R hR
    have hnegR : -R ≤ R := by linarith
    have hftc : (∫ z in (-R)..R, (z * (T z - z) - (T' z - 1)) * stdNormalPDF z) =
        H R - H (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => hH_deriv z)
        ((((continuous_id.mul (hT_cont.sub continuous_id)).sub
          (hT'_cont.sub continuous_const)).mul continuous_stdNormalPDF).intervalIntegrable (-R) R)
    rw [intervalIntegral.integral_of_le hnegR] at hftc
    have hH_int : IntegrableOn (fun z => (z * (T z - z) - (T' z - 1)) * stdNormalPDF z)
        (Set.Ioc (-R) R) volume :=
      ((((continuous_id.mul (hT_cont.sub continuous_id)).sub
        (hT'_cont.sub continuous_const)).mul continuous_stdNormalPDF).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hmono := setIntegral_mono_on hsq_int_vol.integrableOn
      (hlog_int_vol.integrableOn.sub hH_int) measurableSet_Ioc fun z _ => hpt z
    have hsub_int := integral_sub hlog_int_vol.integrableOn hH_int
    have hmono' : (∫ z in Set.Ioc (-R) R, ((T z - z) ^ 2 / 2) * stdNormalPDF z) ≤
        (∫ z in Set.Ioc (-R) R, Real.log (g (T z)) * stdNormalPDF z) - (H R - H (-R)) := by
      refine le_trans hmono ?_
      dsimp only [Pi.sub_apply]
      rw [hsub_int, hftc]
    clear hmono
    have hsym_pdf : stdNormalPDF (-R) = stdNormalPDF R := by
      rw [stdNormalPDF_eq, stdNormalPDF_eq]; ring_nf
    have hHR : -(H R - H (-R)) ≤ 2 * B * stdNormalPDF R := by
      dsimp only [H]
      rw [hsym_pdf]
      have h1 : |T R - R| ≤ B := hB_bd R
      have h2 : |T (-R) - (-R)| ≤ B := hB_bd (-R)
      rw [abs_le] at h1 h2
      have hsum : (T R - R) - (T (-R) - -R) ≤ 2 * B := by linarith
      have hm := mul_le_mul_of_nonneg_right hsum (stdNormalPDF_nonneg R)
      linarith
    linarith [hmono']
  -- Let R → +∞ along ℕ
  have htend_lhs : Tendsto (fun k : ℕ =>
      ∫ z in Set.Ioc (-(k : ℝ)) (k : ℝ), ((T z - z) ^ 2 / 2) * stdNormalPDF z)
      atTop (𝓝 (∫ z : ℝ, ((T z - z) ^ 2 / 2) * stdNormalPDF z)) := by
    have hfn : (fun k : ℕ =>
        ∫ z in Set.Ioc (-(k : ℝ)) (k : ℝ), ((T z - z) ^ 2 / 2) * stdNormalPDF z) =
        fun k : ℕ => ∫ z : ℝ, (Set.Ioc (-(k : ℝ)) (k : ℝ)).indicator
          (fun s => ((T s - s) ^ 2 / 2) * stdNormalPDF s) z := by
      funext k; exact (integral_indicator measurableSet_Ioc).symm
    rw [hfn]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ((T z - z) ^ 2 / 2) * stdNormalPDF z)
      (Eventually.of_forall fun k =>
        hsq_int_vol.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun k => Eventually.of_forall fun z => ?_)
      hsq_int_vol (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ Set.Ioc (-(k : ℝ)) (k : ℝ)
      · rw [Set.indicator_of_mem hz,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (stdNormalPDF_nonneg z))]
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact mul_nonneg (by positivity) (stdNormalPDF_nonneg z)
    · refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨⌈|z|⌉₊ + 1, fun k hk => ?_⟩
      have hkz : |z| < (k : ℝ) := by
        have h1 : |z| ≤ (⌈|z|⌉₊ : ℝ) := Nat.le_ceil |z|
        have h2 : (⌈|z|⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [abs_lt] at hkz
      have hmem : z ∈ Set.Ioc (-(k : ℝ)) (k : ℝ) := ⟨hkz.1, le_of_lt hkz.2⟩
      simp [Set.indicator_of_mem hmem]
  have htend_log : Tendsto (fun k : ℕ =>
      ∫ z in Set.Ioc (-(k : ℝ)) (k : ℝ), Real.log (g (T z)) * stdNormalPDF z)
      atTop (𝓝 (∫ z : ℝ, Real.log (g (T z)) * stdNormalPDF z)) := by
    have hfn : (fun k : ℕ =>
        ∫ z in Set.Ioc (-(k : ℝ)) (k : ℝ), Real.log (g (T z)) * stdNormalPDF z) =
        fun k : ℕ => ∫ z : ℝ, (Set.Ioc (-(k : ℝ)) (k : ℝ)).indicator
          (fun s => Real.log (g (T s)) * stdNormalPDF s) z := by
      funext k; exact (integral_indicator measurableSet_Ioc).symm
    rw [hfn]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => L_bd * stdNormalPDF z)
      (Eventually.of_forall fun k =>
        hlog_int_vol.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun k => Eventually.of_forall fun z => ?_)
      (integrable_stdNormalPDF.const_mul L_bd)
      (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ Set.Ioc (-(k : ℝ)) (k : ℝ)
      · rw [Set.indicator_of_mem hz, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (stdNormalPDF_nonneg z)]
        exact mul_le_mul_of_nonneg_right (hL_bd (T z)) (stdNormalPDF_nonneg z)
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact mul_nonneg hL_nn (stdNormalPDF_nonneg z)
    · refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      refine ⟨⌈|z|⌉₊ + 1, fun k hk => ?_⟩
      have hkz : |z| < (k : ℝ) := by
        have h1 : |z| ≤ (⌈|z|⌉₊ : ℝ) := Nat.le_ceil |z|
        have h2 : (⌈|z|⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [abs_lt] at hkz
      have hmem : z ∈ Set.Ioc (-(k : ℝ)) (k : ℝ) := ⟨hkz.1, le_of_lt hkz.2⟩
      simp [Set.indicator_of_mem hmem]
  have htend_bdry : Tendsto (fun k : ℕ => 2 * B * stdNormalPDF (k : ℝ)) atTop (𝓝 0) := by
    have hpdf0 : Tendsto (fun k : ℕ => stdNormalPDF (k : ℝ)) atTop (𝓝 0) := by
      have hfn : (fun k : ℕ => stdNormalPDF (k : ℝ)) =
          fun k : ℕ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(k : ℝ) ^ 2 / 2) := by
        funext k; exact stdNormalPDF_eq (k : ℝ)
      rw [hfn, show (0 : ℝ) = (Real.sqrt (2 * Real.pi))⁻¹ * 0 by ring]
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      rw [tendsto_atBot]
      intro b
      refine eventually_atTop.mpr ⟨⌈max 0 (-2 * b)⌉₊ + 1, fun k hk => ?_⟩
      have hk1 : max 0 (-2 * b) + 1 ≤ (k : ℝ) := by
        have h1 : max 0 (-2 * b) ≤ (⌈max 0 (-2 * b)⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈max 0 (-2 * b)⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
        have := le_max_left 0 (-2 * b); linarith
      have hk_ge_b : -2 * b ≤ (k : ℝ) := by
        have := le_max_right 0 (-2 * b); linarith
      have hsq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      linarith
    simpa [mul_zero] using hpdf0.const_mul (2 * B)
  have htend_rhs : Tendsto (fun k : ℕ =>
      (∫ z in Set.Ioc (-(k : ℝ)) (k : ℝ), Real.log (g (T z)) * stdNormalPDF z) +
        2 * B * stdNormalPDF (k : ℝ))
      atTop (𝓝 (∫ z : ℝ, Real.log (g (T z)) * stdNormalPDF z)) := by
    simpa [add_zero] using htend_log.add htend_bdry
  have hlim_le : (∫ z : ℝ, ((T z - z) ^ 2 / 2) * stdNormalPDF z) ≤
      ∫ z : ℝ, Real.log (g (T z)) * stdNormalPDF z :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs
      (Eventually.of_forall fun k => hR_ineq (k : ℝ) (Nat.cast_nonneg k))
  -- Rewrite both integrals back to stdNormalMeasure and push T forward to g · stdNormalMeasure
  have hlhs_eq : (∫ z : ℝ, (T z - z) ^ 2 ∂stdNormalMeasure) =
      2 * ∫ z : ℝ, ((T z - z) ^ 2 / 2) * stdNormalPDF z := by
    rw [integral_stdNormalMeasure_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => by ring)
  have hrhs_eq : (∫ z : ℝ, Real.log (g (T z)) * stdNormalPDF z) =
      ∫ y : ℝ, g y * Real.log (g y) ∂stdNormalMeasure := by
    rw [← integral_stdNormalMeasure_eq]
    have hmap := map_transport1D_stdNormalMeasure hg_cont hc₁ hg_low hg_hi hg_int
    have hlog_cont : Continuous (fun y : ℝ => Real.log (g y)) :=
      Real.continuousOn_log.comp_continuous hg_cont fun y =>
        ne_of_gt (lt_of_lt_of_le hc₁ (hg_low y))
    have hm1 : (∫ z : ℝ, Real.log (g (T z)) ∂stdNormalMeasure) =
        ∫ y : ℝ, Real.log (g y) ∂(stdNormalMeasure.map T) :=
      (integral_map hT_cont.aemeasurable hlog_cont.aestronglyMeasurable).symm
    rw [hm1, hmap]
    have hg_nn : ∀ y, 0 ≤ g y := fun y => le_trans (le_of_lt hc₁) (hg_low y)
    have hwd := integral_withDensity_eq_integral_toReal_smul₀
      (μ := stdNormalMeasure) (f := fun y : ℝ => ENNReal.ofReal (g y))
      (ENNReal.continuous_ofReal.comp hg_cont).aemeasurable
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      (fun y : ℝ => Real.log (g y))
    rw [hwd]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (hg_nn y), smul_eq_mul]
  linarith

/-! ## Section 2: Knothe–Rosenblatt Multivariate Induction on `Fin m → ℝ` -/

noncomputable abbrev finSplit (m : ℕ) : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0

private theorem continuous_finSplit (m : ℕ) : Continuous (finSplit m) := by
  refine Continuous.prodMk (continuous_apply 0) (continuous_pi fun j => ?_)
  change Continuous (fun z : Fin (m + 1) → ℝ => z ((0 : Fin (m + 1)).succAbove j))
  exact continuous_apply _

private theorem finSplit_symm_zero (m : ℕ) (x₀ : ℝ) (x' : Fin m → ℝ) :
    (finSplit m).symm (x₀, x') 0 = x₀ := by
  simp [finSplit]

private theorem finSplit_symm_succ (m : ℕ) (x₀ : ℝ) (x' : Fin m → ℝ) (j : Fin m) :
    (finSplit m).symm (x₀, x') j.succ = x' j := by
  simp [finSplit]

private theorem continuous_finSplit_symm (m : ℕ) : Continuous (finSplit m).symm := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ ?_ i
  · change Continuous (fun p : ℝ × (Fin m → ℝ) => (finSplit m).symm p 0)
    have h0 : (fun p : ℝ × (Fin m → ℝ) => (finSplit m).symm p 0) = Prod.fst := by
      funext ⟨x₀, x'⟩; exact finSplit_symm_zero m x₀ x'
    rw [h0]; exact continuous_fst
  · intro j
    change Continuous (fun p : ℝ × (Fin m → ℝ) => (finSplit m).symm p j.succ)
    have hj : (fun p : ℝ × (Fin m → ℝ) => (finSplit m).symm p j.succ) =
        fun p => p.2 j := by
      funext ⟨x₀, x'⟩; exact finSplit_symm_succ m x₀ x' j
    rw [hj]; exact (continuous_apply j).comp continuous_snd

private theorem measurePreserving_finSplit (m : ℕ) :
    MeasurePreserving (finSplit m) (stdNormalPi (Fin (m + 1)))
      (stdNormalMeasure.prod (stdNormalPi (Fin m))) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdNormalMeasure) 0

private theorem measurePreserving_finSplit_symm (m : ℕ) :
    MeasurePreserving (finSplit m).symm
      (stdNormalMeasure.prod (stdNormalPi (Fin m))) (stdNormalPi (Fin (m + 1))) :=
  (measurePreserving_finSplit m).symm

/-- Recursive Knothe–Rosenblatt transport map `ℝ^m → ℝ^m` pushing `stdNormalPi (Fin m)` to
`f · stdNormalPi (Fin m)`. -/
noncomputable def knotheTransport :
    (m : ℕ) → ((Fin m → ℝ) → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)
  | 0, _, z => z
  | m + 1, f, z =>
      let g₁ : ℝ → ℝ := fun x₀ =>
        ∫ x' : Fin m → ℝ, f ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
      let y₀ : ℝ := transport1D g₁ (z 0)
      let h : (Fin m → ℝ) → ℝ := fun x' => f ((finSplit m).symm (y₀, x')) / g₁ y₀
      (finSplit m).symm (y₀, knotheTransport m h ((finSplit m z).2))

private theorem knotheTransport_succ (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℝ)
    (z : Fin (m + 1) → ℝ) :
    knotheTransport (m + 1) f z =
      let g₁ : ℝ → ℝ := fun x₀ =>
        ∫ x' : Fin m → ℝ, f ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
      let y₀ : ℝ := transport1D g₁ (z 0)
      let h : (Fin m → ℝ) → ℝ := fun x' => f ((finSplit m).symm (y₀, x')) / g₁ y₀
      (finSplit m).symm (y₀, knotheTransport m h ((finSplit m z).2)) := rfl

/-- Uniform coordinatewise displacement bound for `knotheTransport m`. -/
noncomputable def knotheBound : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | m + 1, c₁, c₂ => max (transportBound1D c₁ c₂) (knotheBound m (c₁ / c₂) (c₂ / c₁))

private theorem knotheBound_nonneg : ∀ (m : ℕ) (c₁ c₂ : ℝ), 0 ≤ knotheBound m c₁ c₂
  | 0, _, _ => le_rfl
  | _ + 1, c₁, c₂ => le_trans (transportBound1D_nonneg c₁ c₂) (le_max_left _ _)

private theorem knotheFirstMarginal_props {m : ℕ}
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf_cont : Continuous f)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hf_low : ∀ x, c₁ ≤ f x) (hf_hi : ∀ x, f x ≤ c₂)
    (hf_int : (∫ x, f x ∂(stdNormalPi (Fin (m + 1)))) = 1) :
    let g₁ : ℝ → ℝ := fun x₀ =>
      ∫ x' : Fin m → ℝ, f ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
    Continuous g₁ ∧ (∀ x₀, c₁ ≤ g₁ x₀) ∧ (∀ x₀, g₁ x₀ ≤ c₂) ∧
      (∫ x₀, g₁ x₀ ∂stdNormalMeasure) = 1 := by
  intro g₁
  have hf_nn : ∀ x, 0 ≤ f x := fun x => le_trans (le_of_lt hc₁) (hf_low x)
  have hf_pair_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => f ((finSplit m).symm p)) :=
    hf_cont.comp (continuous_finSplit_symm m)
  have hg₁_cont : Continuous g₁ := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : Fin m → ℝ => c₂)
      (fun x₀ => (hf_pair_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun x₀ => Eventually.of_forall fun x' => ?_)
      (integrable_const c₂)
      (Eventually.of_forall fun x' =>
        hf_pair_cont.comp (continuous_id.prodMk continuous_const))
    rw [Real.norm_of_nonneg (hf_nn _)]
    exact hf_hi _
  have hg₁_low : ∀ x₀, c₁ ≤ g₁ x₀ := by
    intro x₀
    have hc : c₁ = ∫ _x' : Fin m → ℝ, c₁ ∂(stdNormalPi (Fin m)) := by simp
    rw [hc]
    refine integral_mono (integrable_const c₁) ?_ (fun x' => hf_low _)
    refine (integrable_const c₂).mono
      (hf_pair_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x' => ?_)
    have hc₂_nn : 0 ≤ c₂ := le_trans (hf_nn _) (hf_hi ((finSplit m).symm (x₀, x')))
    rw [Real.norm_of_nonneg (hf_nn _), Real.norm_of_nonneg hc₂_nn]
    exact hf_hi _
  have hg₁_hi : ∀ x₀, g₁ x₀ ≤ c₂ := by
    intro x₀
    have hc : c₂ = ∫ _x' : Fin m → ℝ, c₂ ∂(stdNormalPi (Fin m)) := by simp
    rw [hc]
    refine integral_mono ?_ (integrable_const c₂) (fun x' => hf_hi _)
    refine (integrable_const c₂).mono
      (hf_pair_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x' => ?_)
    have hc₂_nn : 0 ≤ c₂ := le_trans (hf_nn _) (hf_hi ((finSplit m).symm (x₀, x')))
    rw [Real.norm_of_nonneg (hf_nn _), Real.norm_of_nonneg hc₂_nn]
    exact hf_hi _
  have hg₁_int : (∫ x₀, g₁ x₀ ∂stdNormalMeasure) = 1 := by
    have hpair_int : Integrable (fun p : ℝ × (Fin m → ℝ) => f ((finSplit m).symm p))
        (stdNormalMeasure.prod (stdNormalPi (Fin m))) := by
      refine (integrable_const c₂).mono hf_pair_cont.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      have hc₂_nn : 0 ≤ c₂ := le_trans (hf_nn _) (hf_hi ((finSplit m).symm p))
      rw [Real.norm_of_nonneg (hf_nn _), Real.norm_of_nonneg hc₂_nn]
      exact hf_hi _
    rw [← integral_prod _ hpair_int]
    have hmp := measurePreserving_finSplit_symm m
    rw [← hmp.map_eq] at hf_int
    rw [integral_map hmp.aemeasurable hf_cont.aestronglyMeasurable] at hf_int
    exact hf_int
  exact ⟨hg₁_cont, hg₁_low, hg₁_hi, hg₁_int⟩

private theorem continuous_parametric_knotheTransport :
    ∀ (m : ℕ) {Θ : Type*} [TopologicalSpace Θ] [FirstCountableTopology Θ]
      {f : Θ → (Fin m → ℝ) → ℝ}, Continuous (fun p : Θ × (Fin m → ℝ) => f p.1 p.2) →
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → (∀ θ x, c₁ ≤ f θ x) → (∀ θ x, f θ x ≤ c₂) →
      (∀ θ, (∫ x, f θ x ∂(stdNormalPi (Fin m))) = 1) →
      Continuous (fun p : Θ × (Fin m → ℝ) => knotheTransport m (f p.1) p.2)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => continuous_snd
  | m + 1, Θ, _, _, f, hf_cont, c₁, c₂, hc₁, hf_low, hf_hi, hf_int => by
      have hfθ_cont : ∀ θ : Θ, Continuous (f θ) :=
        fun θ => hf_cont.comp (continuous_const.prodMk continuous_id)
      let g₁ : Θ → ℝ → ℝ := fun θ x₀ =>
        ∫ x' : Fin m → ℝ, f θ ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
      have hg₁_props : ∀ θ : Θ,
          Continuous (g₁ θ) ∧ (∀ x₀, c₁ ≤ g₁ θ x₀) ∧ (∀ x₀, g₁ θ x₀ ≤ c₂) ∧
            (∫ x₀, g₁ θ x₀ ∂stdNormalMeasure) = 1 :=
        fun θ => knotheFirstMarginal_props (hfθ_cont θ) hc₁ (hf_low θ) (hf_hi θ) (hf_int θ)
      have hg₁_joint : Continuous (fun q : Θ × ℝ => g₁ q.1 q.2) := by
        refine MeasureTheory.continuous_of_dominated
          (bound := fun _ : Fin m → ℝ => c₂)
          (fun q => (hf_cont.comp (continuous_const.prodMk
            ((continuous_finSplit_symm m).comp
              (continuous_const.prodMk continuous_id)))).aestronglyMeasurable)
          (fun q => Eventually.of_forall fun x' => ?_)
          (integrable_const c₂)
          (Eventually.of_forall fun x' =>
            hf_cont.comp (continuous_fst.prodMk
              ((continuous_finSplit_symm m).comp (continuous_snd.prodMk continuous_const))))
        have hnn : 0 ≤ f q.1 ((finSplit m).symm (q.2, x')) :=
          le_trans (le_of_lt hc₁) (hf_low q.1 _)
        rw [Real.norm_of_nonneg hnn]
        exact hf_hi q.1 _
      have hy₀_cont : Continuous (fun p : Θ × (Fin (m + 1) → ℝ) =>
          transport1D (g₁ p.1) (p.2 0)) := by
        have hT1 := continuous_parametric_transport1D hg₁_joint hc₁
          (fun θ x₀ => (hg₁_props θ).2.1 x₀)
          (fun θ x₀ => (hg₁_props θ).2.2.1 x₀)
          (fun θ => (hg₁_props θ).2.2.2)
        exact hT1.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
      -- Conditional density family on Θ' = Θ × ℝ
      let h : (Θ × ℝ) → (Fin m → ℝ) → ℝ := fun q x' =>
        f q.1 ((finSplit m).symm (q.2, x')) / g₁ q.1 q.2
      have hc₂_pos : ∀ θ : Θ, 0 < c₂ :=
        fun θ => lt_of_lt_of_le hc₁ (le_trans (hf_low θ 0) (hf_hi θ 0))
      -- Handle empty Θ gracefully via continuous_iff_continuousAt
      refine continuous_iff_continuousAt.mpr fun ⟨θ₀, z₀⟩ => ?_
      have hc₂0 : 0 < c₂ := hc₂_pos θ₀
      have hh_cont : Continuous (fun r : (Θ × ℝ) × (Fin m → ℝ) => h r.1 r.2) := by
        refine (hf_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_finSplit_symm m).comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))).div
          (hg₁_joint.comp continuous_fst) fun r =>
            ne_of_gt (lt_of_lt_of_le hc₁ ((hg₁_props r.1.1).2.1 r.1.2))
      have hh_low : ∀ (q : Θ × ℝ) (x' : Fin m → ℝ), c₁ / c₂ ≤ h q x' := by
        intro q x'
        dsimp only [h]
        have hg_pos : 0 < g₁ q.1 q.2 := lt_of_lt_of_le hc₁ ((hg₁_props q.1).2.1 q.2)
        exact div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low q.1 _))
          (hf_low q.1 _) hg_pos ((hg₁_props q.1).2.2.1 q.2)
      have hh_hi : ∀ (q : Θ × ℝ) (x' : Fin m → ℝ), h q x' ≤ c₂ / c₁ := by
        intro q x'
        dsimp only [h]
        exact div_le_div₀ (le_of_lt hc₂0) (hf_hi q.1 _) hc₁ ((hg₁_props q.1).2.1 q.2)
      have hh_int : ∀ q : Θ × ℝ, (∫ x', h q x' ∂(stdNormalPi (Fin m))) = 1 := by
        intro q
        dsimp only [h]
        rw [integral_div]
        exact div_self (ne_of_gt (lt_of_lt_of_le hc₁ ((hg₁_props q.1).2.1 q.2)))
      have hih := continuous_parametric_knotheTransport m hh_cont (div_pos hc₁ hc₂0)
        hh_low hh_hi hh_int
      have hfull : Continuous (fun p : Θ × (Fin (m + 1) → ℝ) =>
          (finSplit m).symm (transport1D (g₁ p.1) (p.2 0),
            knotheTransport m (h (p.1, transport1D (g₁ p.1) (p.2 0)))
              ((finSplit m p.2).2))) :=
        (continuous_finSplit_symm m).comp (hy₀_cont.prodMk
          (hih.comp ((continuous_fst.prodMk hy₀_cont).prodMk
            (continuous_snd.comp ((continuous_finSplit m).comp continuous_snd)))))
      exact hfull.continuousAt

private theorem continuous_knotheTransport (m : ℕ) {f : (Fin m → ℝ) → ℝ} (hf_cont : Continuous f)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hf_low : ∀ x, c₁ ≤ f x) (hf_hi : ∀ x, f x ≤ c₂)
    (hf_int : (∫ x, f x ∂(stdNormalPi (Fin m))) = 1) :
    Continuous (knotheTransport m f) := by
  have hp := continuous_parametric_knotheTransport m (Θ := Unit) (f := fun _ => f)
    (hf_cont.comp continuous_snd) hc₁ (fun _ => hf_low) (fun _ => hf_hi) (fun _ => hf_int)
  exact hp.comp ((continuous_const (y := ())).prodMk continuous_id)

private theorem abs_knotheTransport_sub_le :
    ∀ (m : ℕ) {f : (Fin m → ℝ) → ℝ}, Continuous f →
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → (∀ x, c₁ ≤ f x) → (∀ x, f x ≤ c₂) →
      ((∫ x, f x ∂(stdNormalPi (Fin m))) = 1) → ∀ (z : Fin m → ℝ) (i : Fin m),
      |knotheTransport m f z i - z i| ≤ knotheBound m c₁ c₂
  | 0, _, _, _, _, _, _, _, _, _, i => Fin.elim0 i
  | m + 1, f, hf_cont, c₁, c₂, hc₁, hf_low, hf_hi, hf_int, z, i => by
      rcases knotheFirstMarginal_props hf_cont hc₁ hf_low hf_hi hf_int with
        ⟨hg₁_cont, hg₁_low, hg₁_hi, hg₁_int⟩
      let g₁ : ℝ → ℝ := fun x₀ =>
        ∫ x' : Fin m → ℝ, f ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
      let y₀ : ℝ := transport1D g₁ (z 0)
      let h : (Fin m → ℝ) → ℝ := fun x' => f ((finSplit m).symm (y₀, x')) / g₁ y₀
      have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ (le_trans (hf_low 0) (hf_hi 0))
      have hy₀_pos : 0 < g₁ y₀ := lt_of_lt_of_le hc₁ (hg₁_low y₀)
      have hh_cont : Continuous h :=
        (hf_cont.comp ((continuous_finSplit_symm m).comp
          (continuous_const.prodMk continuous_id))).div_const _
      have hh_low : ∀ x', c₁ / c₂ ≤ h x' :=
        fun x' => div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low _)) (hf_low _) hy₀_pos (hg₁_hi y₀)
      have hh_hi : ∀ x', h x' ≤ c₂ / c₁ :=
        fun x' => div_le_div₀ (le_of_lt hc₂_pos) (hf_hi _) hc₁ (hg₁_low y₀)
      have hh_int : (∫ x', h x' ∂(stdNormalPi (Fin m))) = 1 := by
        dsimp only [h]; rw [integral_div]; exact div_self (ne_of_gt hy₀_pos)
      refine Fin.cases ?_ ?_ i
      · change |((finSplit m).symm (y₀, knotheTransport m h ((finSplit m z).2))) 0 - z 0| ≤
          max (transportBound1D c₁ c₂) (knotheBound m (c₁ / c₂) (c₂ / c₁))
        have h0 : ((finSplit m).symm (y₀, knotheTransport m h ((finSplit m z).2))) 0 = y₀ := by
          simp [finSplit]
        rw [h0]
        exact le_trans (abs_transport1D_sub_le hg₁_cont hc₁ hg₁_low hg₁_hi hg₁_int (z 0))
          (le_max_left _ _)
      · intro j
        change |((finSplit m).symm (y₀, knotheTransport m h ((finSplit m z).2))) j.succ -
          z j.succ| ≤ max (transportBound1D c₁ c₂) (knotheBound m (c₁ / c₂) (c₂ / c₁))
        have hj : ((finSplit m).symm (y₀, knotheTransport m h ((finSplit m z).2))) j.succ =
            knotheTransport m h ((finSplit m z).2) j :=
          finSplit_symm_succ m y₀ _ j
        have hzj : ((finSplit m z).2) j = z j.succ := rfl
        rw [hj, ← hzj]
        exact le_trans (abs_knotheTransport_sub_le m hh_cont (div_pos hc₁ hc₂_pos)
          hh_low hh_hi hh_int ((finSplit m z).2) j) (le_max_right _ _)

private theorem lintegral_knotheTransport_comp :
    ∀ (m : ℕ) {f : (Fin m → ℝ) → ℝ}, Continuous f →
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → (∀ x, c₁ ≤ f x) → (∀ x, f x ≤ c₂) →
      ((∫ x, f x ∂(stdNormalPi (Fin m))) = 1) →
      ∀ {ψ : (Fin m → ℝ) → ℝ≥0∞}, Measurable ψ →
      (∫⁻ z, ψ (knotheTransport m f z) ∂(stdNormalPi (Fin m))) =
        ∫⁻ x, ENNReal.ofReal (f x) * ψ x ∂(stdNormalPi (Fin m))
  | 0, f, _, _, _, _, _, _, hf_int, ψ, _ => by
      have hsub : ∀ z : Fin 0 → ℝ, z = 0 := fun z => Subsingleton.elim z 0
      have hf0 : f 0 = 1 := by
        have h1 : (∫ x : Fin 0 → ℝ, f x ∂(stdNormalPi (Fin 0))) = f 0 := by
          have hfn : (fun x : Fin 0 → ℝ => f x) = fun _ => f 0 :=
            funext fun x => congrArg f (hsub x)
          rw [hfn, integral_const, probReal_univ, one_smul]
        linarith
      have hcongr : (fun x : Fin 0 → ℝ => ENNReal.ofReal (f x) * ψ x) =
          fun z : Fin 0 → ℝ => ψ (knotheTransport 0 f z) := by
        funext z
        change ENNReal.ofReal (f z) * ψ z = ψ z
        rw [hsub z, hf0, ENNReal.ofReal_one, one_mul]
      rw [hcongr]
  | m + 1, f, hf_cont, c₁, c₂, hc₁, hf_low, hf_hi, hf_int, ψ, hψ => by
      rcases knotheFirstMarginal_props hf_cont hc₁ hf_low hf_hi hf_int with
        ⟨hg₁_cont, hg₁_low, hg₁_hi, hg₁_int⟩
      let g₁ : ℝ → ℝ := fun x₀ =>
        ∫ x' : Fin m → ℝ, f ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
      have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ (le_trans (hf_low 0) (hf_hi 0))
      have hT_cont := continuous_knotheTransport (m + 1) hf_cont hc₁ hf_low hf_hi hf_int
      have hmp := measurePreserving_finSplit_symm m
      -- Rewrite both sides on stdNormalMeasure.prod (stdNormalPi (Fin m))
      have hlhs : (∫⁻ z, ψ (knotheTransport (m + 1) f z) ∂(stdNormalPi (Fin (m + 1)))) =
          ∫⁻ p : ℝ × (Fin m → ℝ),
            ψ (knotheTransport (m + 1) f ((finSplit m).symm p))
              ∂(stdNormalMeasure.prod (stdNormalPi (Fin m))) := by
        rw [← hmp.map_eq]
        exact lintegral_map (f := fun z => ψ (knotheTransport (m + 1) f z))
          (hψ.comp hT_cont.measurable) hmp.measurable
      have hrhs : (∫⁻ x, ENNReal.ofReal (f x) * ψ x ∂(stdNormalPi (Fin (m + 1)))) =
          ∫⁻ p : ℝ × (Fin m → ℝ),
            ENNReal.ofReal (f ((finSplit m).symm p)) * ψ ((finSplit m).symm p)
              ∂(stdNormalMeasure.prod (stdNormalPi (Fin m))) := by
        rw [← hmp.map_eq]
        exact lintegral_map (f := fun x => ENNReal.ofReal (f x) * ψ x)
          ((ENNReal.continuous_ofReal.comp hf_cont).measurable.mul hψ) hmp.measurable
      have hlhs_fub : (∫⁻ p : ℝ × (Fin m → ℝ),
            ψ (knotheTransport (m + 1) f ((finSplit m).symm p))
              ∂(stdNormalMeasure.prod (stdNormalPi (Fin m)))) =
          ∫⁻ z₀ : ℝ, ∫⁻ z' : Fin m → ℝ,
            ψ (knotheTransport (m + 1) f ((finSplit m).symm (z₀, z')))
              ∂(stdNormalPi (Fin m)) ∂stdNormalMeasure :=
        lintegral_prod (fun p => ψ (knotheTransport (m + 1) f ((finSplit m).symm p)))
          ((hψ.comp hT_cont.measurable).comp hmp.measurable).aemeasurable
      have hrhs_fub : (∫⁻ p : ℝ × (Fin m → ℝ),
            ENNReal.ofReal (f ((finSplit m).symm p)) * ψ ((finSplit m).symm p)
              ∂(stdNormalMeasure.prod (stdNormalPi (Fin m)))) =
          ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin m → ℝ,
            ENNReal.ofReal (f ((finSplit m).symm (x₀, x'))) * ψ ((finSplit m).symm (x₀, x'))
              ∂(stdNormalPi (Fin m)) ∂stdNormalMeasure :=
        lintegral_prod (fun p => ENNReal.ofReal (f ((finSplit m).symm p)) * ψ ((finSplit m).symm p))
          (((ENNReal.continuous_ofReal.comp hf_cont).measurable.mul hψ).comp
            hmp.measurable).aemeasurable
      rw [hlhs, hrhs, hlhs_fub, hrhs_fub]
      have hinner : ∀ z₀ : ℝ,
          (∫⁻ z' : Fin m → ℝ,
            ψ (knotheTransport (m + 1) f ((finSplit m).symm (z₀, z')))
              ∂(stdNormalPi (Fin m))) =
          ∫⁻ x' : Fin m → ℝ,
            ENNReal.ofReal (f ((finSplit m).symm (transport1D g₁ z₀, x')) /
              g₁ (transport1D g₁ z₀)) *
              ψ ((finSplit m).symm (transport1D g₁ z₀, x')) ∂(stdNormalPi (Fin m)) := by
        intro z₀
        let y₀ := transport1D g₁ z₀
        let h : (Fin m → ℝ) → ℝ := fun x' => f ((finSplit m).symm (y₀, x')) / g₁ y₀
        have hy₀_pos : 0 < g₁ y₀ := lt_of_lt_of_le hc₁ (hg₁_low y₀)
        have hh_cont : Continuous h :=
          (hf_cont.comp ((continuous_finSplit_symm m).comp
            (continuous_const.prodMk continuous_id))).div_const _
        have hh_low : ∀ x', c₁ / c₂ ≤ h x' :=
          fun x' => div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low _))
            (hf_low _) hy₀_pos (hg₁_hi y₀)
        have hh_hi : ∀ x', h x' ≤ c₂ / c₁ :=
          fun x' => div_le_div₀ (le_of_lt hc₂_pos) (hf_hi _) hc₁ (hg₁_low y₀)
        have hh_int : (∫ x', h x' ∂(stdNormalPi (Fin m))) = 1 := by
          dsimp only [h]; rw [integral_div]; exact div_self (ne_of_gt hy₀_pos)
        have hstep_eq : ∀ z' : Fin m → ℝ,
            knotheTransport (m + 1) f ((finSplit m).symm (z₀, z')) =
              (finSplit m).symm (y₀, knotheTransport m h z') := by
          intro z'
          rw [knotheTransport_succ]
          have h0 : ((finSplit m).symm (z₀, z')) 0 = z₀ := finSplit_symm_zero m z₀ z'
          have h2 : (finSplit m ((finSplit m).symm (z₀, z'))).2 = z' := by
            rw [MeasurableEquiv.apply_symm_apply]
          dsimp only
          rw [h0, h2]
        simp_rw [hstep_eq]
        exact lintegral_knotheTransport_comp m hh_cont (div_pos hc₁ hc₂_pos)
          hh_low hh_hi hh_int (hψ.comp ((continuous_finSplit_symm m).comp
            (continuous_const.prodMk continuous_id)).measurable)
      simp_rw [hinner]
      let Φ_inner : ℝ → ℝ≥0∞ := fun x₀ =>
        ∫⁻ x' : Fin m → ℝ,
          ENNReal.ofReal (f ((finSplit m).symm (x₀, x')) / g₁ x₀) *
            ψ ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
      have hΦ_meas : Measurable Φ_inner := by
        have h1 : Measurable (fun p : ℝ × (Fin m → ℝ) =>
            f ((finSplit m).symm p) / g₁ p.1) :=
          ((hf_cont.comp (continuous_finSplit_symm m)).div
            (hg₁_cont.comp continuous_fst) fun p =>
              ne_of_gt (lt_of_lt_of_le hc₁ (hg₁_low p.1))).measurable
        have h2 : Measurable (fun p : ℝ × (Fin m → ℝ) =>
            ENNReal.ofReal (f ((finSplit m).symm p) / g₁ p.1) *
              ψ ((finSplit m).symm p)) :=
          (ENNReal.measurable_ofReal.comp h1).mul
            (hψ.comp (continuous_finSplit_symm m).measurable)
        exact h2.lintegral_prod_right'
      have hmap1 := map_transport1D_stdNormalMeasure hg₁_cont hc₁ hg₁_low hg₁_hi hg₁_int
      have hT1_cont := continuous_transport1D hg₁_cont hc₁ hg₁_low hg₁_hi hg₁_int
      calc
        (∫⁻ z₀ : ℝ, Φ_inner (transport1D g₁ z₀) ∂stdNormalMeasure)
            = ∫⁻ x₀ : ℝ, Φ_inner x₀ ∂(stdNormalMeasure.map (transport1D g₁)) :=
              (lintegral_map hΦ_meas hT1_cont.measurable).symm
        _ = ∫⁻ x₀ : ℝ, Φ_inner x₀ ∂(stdNormalMeasure.withDensity
              (fun x₀ => ENNReal.ofReal (g₁ x₀))) := by rw [hmap1]
        _ = ∫⁻ x₀ : ℝ, ENNReal.ofReal (g₁ x₀) * Φ_inner x₀ ∂stdNormalMeasure :=
              lintegral_withDensity_eq_lintegral_mul₀
                (ENNReal.continuous_ofReal.comp hg₁_cont).aemeasurable hΦ_meas.aemeasurable
        _ = ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin m → ℝ,
              ENNReal.ofReal (f ((finSplit m).symm (x₀, x'))) *
                ψ ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m)) ∂stdNormalMeasure := by
              refine lintegral_congr fun x₀ => ?_
              dsimp only [Φ_inner]
              have hm_fx : Measurable (fun x' : Fin m → ℝ =>
                  ENNReal.ofReal (f ((finSplit m).symm (x₀, x')) / g₁ x₀) *
                    ψ ((finSplit m).symm (x₀, x'))) :=
                ((ENNReal.measurable_ofReal.comp
                  (((hf_cont.comp ((continuous_finSplit_symm m).comp
                    (continuous_const.prodMk continuous_id)))).measurable.div_const _)).mul
                  (hψ.comp ((continuous_finSplit_symm m).comp
                    (continuous_const.prodMk continuous_id)).measurable))
              rw [← lintegral_const_mul (ENNReal.ofReal (g₁ x₀)) hm_fx]
              refine lintegral_congr fun x' => ?_
              have hg_pos : 0 < g₁ x₀ := lt_of_lt_of_le hc₁ (hg₁_low x₀)
              rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hg_pos),
                mul_div_cancel₀ _ (ne_of_gt hg_pos)]

private theorem map_knotheTransport_stdNormalPi (m : ℕ)
    {f : (Fin m → ℝ) → ℝ} (hf_cont : Continuous f)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hf_low : ∀ x, c₁ ≤ f x) (hf_hi : ∀ x, f x ≤ c₂)
    (hf_int : (∫ x, f x ∂(stdNormalPi (Fin m))) = 1) :
    (stdNormalPi (Fin m)).map (knotheTransport m f) =
      (stdNormalPi (Fin m)).withDensity (fun x => ENNReal.ofReal (f x)) := by
  have hT_cont := continuous_knotheTransport m hf_cont hc₁ hf_low hf_hi hf_int
  ext s hs
  rw [Measure.map_apply hT_cont.measurable hs, withDensity_apply _ hs]
  have hlin := lintegral_knotheTransport_comp m hf_cont hc₁ hf_low hf_hi hf_int
    (measurable_const.indicator hs) (ψ := s.indicator (fun _ => (1 : ℝ≥0∞)))
  have hl : (∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (knotheTransport m f z)
      ∂(stdNormalPi (Fin m))) = (stdNormalPi (Fin m)) (knotheTransport m f ⁻¹' s) := by
    have hfn : (fun z => s.indicator (fun _ => (1 : ℝ≥0∞)) (knotheTransport m f z)) =
        (knotheTransport m f ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) := rfl
    rw [hfn, lintegral_indicator (hT_cont.measurable hs), setLIntegral_one]
  have hr : (∫⁻ x, ENNReal.ofReal (f x) * s.indicator (fun _ => (1 : ℝ≥0∞)) x
      ∂(stdNormalPi (Fin m))) =
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂(stdNormalPi (Fin m)) := by
    rw [← lintegral_indicator hs]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [← hl, hlin, hr]

private theorem integrable_f_mul_log_stdNormalPi (m : ℕ)
    {f : (Fin m → ℝ) → ℝ} (hf_cont : Continuous f)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hf_low : ∀ x, c₁ ≤ f x) (hf_hi : ∀ x, f x ≤ c₂) :
    Integrable (fun x => f x * Real.log (f x)) (stdNormalPi (Fin m)) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ (le_trans (hf_low 0) (hf_hi 0))
  let L_bd : ℝ := max (|Real.log c₁|) (|Real.log c₂|)
  have hcont : Continuous (fun x => f x * Real.log (f x)) :=
    hf_cont.mul (Real.continuousOn_log.comp_continuous hf_cont fun x =>
      ne_of_gt (lt_of_lt_of_le hc₁ (hf_low x)))
  refine (integrable_const (c₂ * L_bd)).mono hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have hfx_pos : 0 < f x := lt_of_lt_of_le hc₁ (hf_low x)
  have hl1 : Real.log c₁ ≤ Real.log (f x) := (Real.log_le_log_iff hc₁ hfx_pos).mpr (hf_low x)
  have hl2 : Real.log (f x) ≤ Real.log c₂ := (Real.log_le_log_iff hfx_pos hc₂_pos).mpr (hf_hi x)
  have habs_log : |Real.log (f x)| ≤ L_bd := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have := neg_abs_le (Real.log c₁); have := le_max_left (|Real.log c₁|) (|Real.log c₂|)
      linarith
    · have := le_abs_self (Real.log c₂); have := le_max_right (|Real.log c₁|) (|Real.log c₂|)
      linarith
  rw [norm_mul, Real.norm_of_nonneg (le_of_lt hfx_pos), Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (le_of_lt hc₂_pos) (by positivity))]
  exact mul_le_mul (hf_hi x) habs_log (abs_nonneg _) (le_of_lt hc₂_pos)

/-- **Multivariate Knothe–Rosenblatt `2 Ent` Transport Bound for Strictly Positive Bounded Densities**:
For every continuous `f : (Fin m → ℝ) → [c₁, c₂]` bounded strictly away from zero (`0 < c₁`) with
`∫ f ∂γ_m = 1`, `∫ ∑ i, (T_f(z)_i - z_i)² ∂γ_m(z) ≤ 2 ∫ f(x) log f(x) ∂γ_m(x)`. -/
private theorem integral_normSq_knotheTransport_sub_le :
    ∀ (m : ℕ) {f : (Fin m → ℝ) → ℝ}, Continuous f →
      ∀ {c₁ c₂ : ℝ}, 0 < c₁ → (∀ x, c₁ ≤ f x) → (∀ x, f x ≤ c₂) →
      ((∫ x, f x ∂(stdNormalPi (Fin m))) = 1) →
      (∫ z, (∑ i : Fin m, (knotheTransport m f z i - z i) ^ 2) ∂(stdNormalPi (Fin m))) ≤
        2 * ∫ x, f x * Real.log (f x) ∂(stdNormalPi (Fin m))
  | 0, f, _, _, _, _, _, _, hf_int => by
      have hsub : ∀ z : Fin 0 → ℝ, z = 0 := fun z => Subsingleton.elim z 0
      have hf0 : f 0 = 1 := by
        have h1 : (∫ x : Fin 0 → ℝ, f x ∂(stdNormalPi (Fin 0))) = f 0 := by
          have hfn : (fun x : Fin 0 → ℝ => f x) = fun _ => f 0 :=
            funext fun x => congrArg f (hsub x)
          rw [hfn, integral_const, probReal_univ, one_smul]
        linarith
      have hr : (fun x : Fin 0 → ℝ => f x * Real.log (f x)) = fun _ => 0 := by
        funext x; rw [hsub x, hf0, Real.log_one, mul_zero]
      simp [hr]
  | m + 1, f, hf_cont, c₁, c₂, hc₁, hf_low, hf_hi, hf_int => by
      rcases knotheFirstMarginal_props hf_cont hc₁ hf_low hf_hi hf_int with
        ⟨hg₁_cont, hg₁_low, hg₁_hi, hg₁_int⟩
      let g₁ : ℝ → ℝ := fun x₀ =>
        ∫ x' : Fin m → ℝ, f ((finSplit m).symm (x₀, x')) ∂(stdNormalPi (Fin m))
      have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ (le_trans (hf_low 0) (hf_hi 0))
      have hT_cont := continuous_knotheTransport (m + 1) hf_cont hc₁ hf_low hf_hi hf_int
      have hmp := measurePreserving_finSplit_symm m
      let Bm : ℝ := knotheBound (m + 1) c₁ c₂
      have hBm_nn : 0 ≤ Bm := knotheBound_nonneg (m + 1) c₁ c₂
      let D_sq : (Fin (m + 1) → ℝ) → ℝ := fun z =>
        ∑ i : Fin (m + 1), (knotheTransport (m + 1) f z i - z i) ^ 2
      have hD_cont : Continuous D_sq :=
        continuous_finsetSum Finset.univ fun i _ =>
          (((continuous_apply i).comp hT_cont).sub (continuous_apply i)).pow 2
      have hD_bd : ∀ z, D_sq z ≤ ((m + 1 : ℕ) : ℝ) * Bm ^ 2 := by
        intro z
        calc
          D_sq z ≤ ∑ _i : Fin (m + 1), Bm ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_knotheTransport_sub_le (m + 1) hf_cont hc₁ hf_low hf_hi hf_int z i) 2
          _ = ((m + 1 : ℕ) : ℝ) * Bm ^ 2 := by simp
      have hD_pair_int : Integrable (fun p : ℝ × (Fin m → ℝ) => D_sq ((finSplit m).symm p))
          (stdNormalMeasure.prod (stdNormalPi (Fin m))) := by
        refine (integrable_const (((m + 1 : ℕ) : ℝ) * Bm ^ 2)).mono
          (hD_cont.comp (continuous_finSplit_symm m)).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        have hnn : 0 ≤ D_sq ((finSplit m).symm p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
        exact hD_bd _
      have hlhs : (∫ z, D_sq z ∂(stdNormalPi (Fin (m + 1)))) =
          ∫ z₀ : ℝ, (∫ z' : Fin m → ℝ, D_sq ((finSplit m).symm (z₀, z'))
            ∂(stdNormalPi (Fin m))) ∂stdNormalMeasure := by
        rw [← hmp.map_eq, integral_map hmp.aemeasurable hD_cont.aestronglyMeasurable,
          integral_prod _ hD_pair_int]
      -- Split D_sq((z₀, z')) = (T₁ z₀ - z₀)² + ∑ j : Fin m, (T_m(h_{T₁ z₀}) z' j - z' j)²
      have hinner_le : ∀ z₀ : ℝ,
          (∫ z' : Fin m → ℝ, D_sq ((finSplit m).symm (z₀, z')) ∂(stdNormalPi (Fin m))) ≤
            (transport1D g₁ z₀ - z₀) ^ 2 +
              2 * ∫ x' : Fin m → ℝ,
                (f ((finSplit m).symm (transport1D g₁ z₀, x')) / g₁ (transport1D g₁ z₀)) *
                  Real.log (f ((finSplit m).symm (transport1D g₁ z₀, x')) /
                    g₁ (transport1D g₁ z₀)) ∂(stdNormalPi (Fin m)) := by
        intro z₀
        let y₀ := transport1D g₁ z₀
        let h : (Fin m → ℝ) → ℝ := fun x' => f ((finSplit m).symm (y₀, x')) / g₁ y₀
        have hy₀_pos : 0 < g₁ y₀ := lt_of_lt_of_le hc₁ (hg₁_low y₀)
        have hh_cont : Continuous h :=
          (hf_cont.comp ((continuous_finSplit_symm m).comp
            (continuous_const.prodMk continuous_id))).div_const _
        have hh_low : ∀ x', c₁ / c₂ ≤ h x' :=
          fun x' => div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low _))
            (hf_low _) hy₀_pos (hg₁_hi y₀)
        have hh_hi : ∀ x', h x' ≤ c₂ / c₁ :=
          fun x' => div_le_div₀ (le_of_lt hc₂_pos) (hf_hi _) hc₁ (hg₁_low y₀)
        have hh_int : (∫ x', h x' ∂(stdNormalPi (Fin m))) = 1 := by
          dsimp only [h]; rw [integral_div]; exact div_self (ne_of_gt hy₀_pos)
        have hsplit_D : ∀ z' : Fin m → ℝ,
            D_sq ((finSplit m).symm (z₀, z')) =
              (y₀ - z₀) ^ 2 + ∑ j : Fin m, (knotheTransport m h z' j - z' j) ^ 2 := by
          intro z'
          dsimp only [D_sq]
          have hstep_eq : knotheTransport (m + 1) f ((finSplit m).symm (z₀, z')) =
              (finSplit m).symm (y₀, knotheTransport m h z') := by
            rw [knotheTransport_succ]
            have h0 : ((finSplit m).symm (z₀, z')) 0 = z₀ := finSplit_symm_zero m z₀ z'
            have h2 : (finSplit m ((finSplit m).symm (z₀, z'))).2 = z' := by
              rw [MeasurableEquiv.apply_symm_apply]
            dsimp only
            rw [h0, h2]
          rw [hstep_eq, Fin.sum_univ_succ, finSplit_symm_zero, finSplit_symm_zero]
          refine congrArg ((y₀ - z₀) ^ 2 + ·) (Finset.sum_congr rfl fun j _ => ?_)
          rw [finSplit_symm_succ, finSplit_symm_succ]
        simp_rw [hsplit_D]
        have htail_cont : Continuous (fun z' : Fin m → ℝ =>
            ∑ j : Fin m, (knotheTransport m h z' j - z' j) ^ 2) :=
          continuous_finsetSum Finset.univ fun j _ =>
            (((continuous_apply j).comp
              (continuous_knotheTransport m hh_cont (div_pos hc₁ hc₂_pos)
                hh_low hh_hi hh_int)).sub (continuous_apply j)).pow 2
        have htail_int : Integrable (fun z' : Fin m → ℝ =>
            ∑ j : Fin m, (knotheTransport m h z' j - z' j) ^ 2) (stdNormalPi (Fin m)) := by
          let B' := knotheBound m (c₁ / c₂) (c₂ / c₁)
          refine (integrable_const ((m : ℝ) * B' ^ 2)).mono htail_cont.aestronglyMeasurable
            (Eventually.of_forall fun z' => ?_)
          have hnn : 0 ≤ ∑ j : Fin m, (knotheTransport m h z' j - z' j) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hB'nn : 0 ≤ B' := knotheBound_nonneg m _ _
          rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
          calc
            ∑ j : Fin m, (knotheTransport m h z' j - z' j) ^ 2
                ≤ ∑ _j : Fin m, B' ^ 2 := Finset.sum_le_sum fun j _ => by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (abs_knotheTransport_sub_le m hh_cont (div_pos hc₁ hc₂_pos)
                      hh_low hh_hi hh_int z' j) 2
            _ = (m : ℝ) * B' ^ 2 := by simp
        rw [integral_add (integrable_const _) htail_int, integral_const, probReal_univ, one_smul]
        have hih := integral_normSq_knotheTransport_sub_le m hh_cont (div_pos hc₁ hc₂_pos)
          hh_low hh_hi hh_int
        linarith
      -- Integrate hinner_le over z₀ ~ stdNormalMeasure and apply chain rule of entropy
      let K_ent : ℝ → ℝ := fun x₀ =>
        ∫ x' : Fin m → ℝ,
          (f ((finSplit m).symm (x₀, x')) / g₁ x₀) *
            Real.log (f ((finSplit m).symm (x₀, x')) / g₁ x₀) ∂(stdNormalPi (Fin m))
      have hK_cont : Continuous K_ent := by
        let L_h : ℝ := max (|Real.log (c₁ / c₂)|) (|Real.log (c₂ / c₁)|)
        have hf_pair := hf_cont.comp (continuous_finSplit_symm m)
        have hquot_cont : Continuous (fun p : ℝ × (Fin m → ℝ) =>
            (f ((finSplit m).symm p) / g₁ p.1) *
              Real.log (f ((finSplit m).symm p) / g₁ p.1)) := by
          have hq : Continuous (fun p : ℝ × (Fin m → ℝ) => f ((finSplit m).symm p) / g₁ p.1) :=
            hf_pair.div (hg₁_cont.comp continuous_fst) fun p =>
              ne_of_gt (lt_of_lt_of_le hc₁ (hg₁_low p.1))
          exact hq.mul (Real.continuousOn_log.comp_continuous hq fun p =>
            ne_of_gt (div_pos (lt_of_lt_of_le hc₁ (hf_low _))
              (lt_of_lt_of_le hc₁ (hg₁_low p.1))))
        refine MeasureTheory.continuous_of_dominated
          (bound := fun _ : Fin m → ℝ => (c₂ / c₁) * L_h)
          (fun x₀ => (hquot_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun x₀ => Eventually.of_forall fun x' => ?_)
          (integrable_const _)
          (Eventually.of_forall fun x' =>
            hquot_cont.comp (continuous_id.prodMk continuous_const))
        set qv := f ((finSplit m).symm (x₀, x')) / g₁ x₀
        have hqv_low : c₁ / c₂ ≤ qv :=
          div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low _)) (hf_low _)
            (lt_of_lt_of_le hc₁ (hg₁_low x₀)) (hg₁_hi x₀)
        have hqv_hi : qv ≤ c₂ / c₁ :=
          div_le_div₀ (le_of_lt hc₂_pos) (hf_hi _) hc₁ (hg₁_low x₀)
        have hqv_pos : 0 < qv := lt_of_lt_of_le (div_pos hc₁ hc₂_pos) hqv_low
        have hl1 : Real.log (c₁ / c₂) ≤ Real.log qv :=
          (Real.log_le_log_iff (div_pos hc₁ hc₂_pos) hqv_pos).mpr hqv_low
        have hl2 : Real.log qv ≤ Real.log (c₂ / c₁) :=
          (Real.log_le_log_iff hqv_pos (div_pos hc₂_pos hc₁)).mpr hqv_hi
        have habs : |Real.log qv| ≤ L_h := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have := neg_abs_le (Real.log (c₁ / c₂))
            have := le_max_left (|Real.log (c₁ / c₂)|) (|Real.log (c₂ / c₁)|)
            linarith
          · have := le_abs_self (Real.log (c₂ / c₁))
            have := le_max_right (|Real.log (c₁ / c₂)|) (|Real.log (c₂ / c₁)|)
            linarith
        rw [norm_mul, Real.norm_of_nonneg (le_of_lt hqv_pos), Real.norm_eq_abs]
        exact mul_le_mul hqv_hi habs (abs_nonneg _) (le_of_lt (div_pos hc₂_pos hc₁))
      have hK_bd : ∃ M_K : ℝ, 0 ≤ M_K ∧ ∀ x₀, |K_ent x₀| ≤ M_K := by
        let L_h : ℝ := max (|Real.log (c₁ / c₂)|) (|Real.log (c₂ / c₁)|)
        refine ⟨(c₂ / c₁) * L_h, mul_nonneg (le_of_lt (div_pos hc₂_pos hc₁)) (by positivity),
          fun x₀ => ?_⟩
        calc
          |K_ent x₀| = ‖K_ent x₀‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x' : Fin m → ℝ,
                ‖(f ((finSplit m).symm (x₀, x')) / g₁ x₀) *
                  Real.log (f ((finSplit m).symm (x₀, x')) / g₁ x₀)‖
                  ∂(stdNormalPi (Fin m)) := norm_integral_le_integral_norm _
          _ ≤ ∫ _x' : Fin m → ℝ, (c₂ / c₁) * L_h ∂(stdNormalPi (Fin m)) := by
                refine integral_mono ?_ (integrable_const _) fun x' => ?_
                · have h_int := integrable_f_mul_log_stdNormalPi m
                    (f := fun x' => f ((finSplit m).symm (x₀, x')) / g₁ x₀)
                    ((hf_cont.comp ((continuous_finSplit_symm m).comp
                      (continuous_const.prodMk continuous_id))).div_const _)
                    (div_pos hc₁ hc₂_pos)
                    (fun x' => div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low _)) (hf_low _)
                      (lt_of_lt_of_le hc₁ (hg₁_low x₀)) (hg₁_hi x₀))
                    (fun x' => div_le_div₀ (le_of_lt hc₂_pos) (hf_hi _) hc₁ (hg₁_low x₀))
                  exact h_int.norm
                · set qv := f ((finSplit m).symm (x₀, x')) / g₁ x₀
                  have hqv_low : c₁ / c₂ ≤ qv :=
                    div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low _)) (hf_low _)
                      (lt_of_lt_of_le hc₁ (hg₁_low x₀)) (hg₁_hi x₀)
                  have hqv_hi : qv ≤ c₂ / c₁ :=
                    div_le_div₀ (le_of_lt hc₂_pos) (hf_hi _) hc₁ (hg₁_low x₀)
                  have hqv_pos : 0 < qv := lt_of_lt_of_le (div_pos hc₁ hc₂_pos) hqv_low
                  have hl1 : Real.log (c₁ / c₂) ≤ Real.log qv :=
                    (Real.log_le_log_iff (div_pos hc₁ hc₂_pos) hqv_pos).mpr hqv_low
                  have hl2 : Real.log qv ≤ Real.log (c₂ / c₁) :=
                    (Real.log_le_log_iff hqv_pos (div_pos hc₂_pos hc₁)).mpr hqv_hi
                  have habs : |Real.log qv| ≤ L_h := by
                    rw [abs_le]
                    refine ⟨?_, ?_⟩
                    · have := neg_abs_le (Real.log (c₁ / c₂))
                      have := le_max_left (|Real.log (c₁ / c₂)|) (|Real.log (c₂ / c₁)|)
                      linarith
                    · have := le_abs_self (Real.log (c₂ / c₁))
                      have := le_max_right (|Real.log (c₁ / c₂)|) (|Real.log (c₂ / c₁)|)
                      linarith
                  rw [norm_mul, Real.norm_of_nonneg (le_of_lt hqv_pos), Real.norm_eq_abs]
                  exact mul_le_mul hqv_hi habs (abs_nonneg _) (le_of_lt (div_pos hc₂_pos hc₁))
          _ = (c₂ / c₁) * L_h := by simp
      rcases hK_bd with ⟨M_K, hMK_nn, hMK_bd⟩
      have hT1_cont := continuous_transport1D hg₁_cont hc₁ hg₁_low hg₁_hi hg₁_int
      have hsq1_int : Integrable (fun z₀ : ℝ => (transport1D g₁ z₀ - z₀) ^ 2) stdNormalMeasure := by
        refine (integrable_const ((transportBound1D c₁ c₂) ^ 2)).mono
          (((hT1_cont.sub continuous_id).pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun z₀ => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_transport1D_sub_le hg₁_cont hc₁ hg₁_low hg₁_hi hg₁_int z₀) 2
      have hKT_int : Integrable (fun z₀ : ℝ => 2 * K_ent (transport1D g₁ z₀)) stdNormalMeasure := by
        refine (integrable_const (2 * M_K)).mono
          ((hK_cont.comp hT1_cont).const_mul 2).aestronglyMeasurable
          (Eventually.of_forall fun z₀ => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hMK_bd _) (by norm_num)
      have hlhs_int : Integrable (fun z₀ : ℝ =>
          ∫ z' : Fin m → ℝ, D_sq ((finSplit m).symm (z₀, z')) ∂(stdNormalPi (Fin m)))
          stdNormalMeasure := hD_pair_int.integral_prod_left
      have houter_mono : (∫ z, D_sq z ∂(stdNormalPi (Fin (m + 1)))) ≤
          ∫ z₀ : ℝ, ((transport1D g₁ z₀ - z₀) ^ 2 + 2 * K_ent (transport1D g₁ z₀))
            ∂stdNormalMeasure := by
        rw [hlhs]
        exact integral_mono hlhs_int (hsq1_int.add hKT_int) hinner_le
      rw [integral_add hsq1_int hKT_int, integral_const_mul] at houter_mono
      have h1d_t2 := integral_sq_transport1D_sub_le hg₁_cont hc₁ hg₁_low hg₁_hi hg₁_int
      -- Push K_ent(T₁ z₀) to ∫ g₁(x₀) K_ent(x₀) dγ₁(x₀)
      have hK_push : (∫ z₀ : ℝ, K_ent (transport1D g₁ z₀) ∂stdNormalMeasure) =
          ∫ x₀ : ℝ, g₁ x₀ * K_ent x₀ ∂stdNormalMeasure := by
        have hmap1 := map_transport1D_stdNormalMeasure hg₁_cont hc₁ hg₁_low hg₁_hi hg₁_int
        have hm1 : (∫ z₀ : ℝ, K_ent (transport1D g₁ z₀) ∂stdNormalMeasure) =
            ∫ x₀ : ℝ, K_ent x₀ ∂(stdNormalMeasure.map (transport1D g₁)) :=
          (integral_map hT1_cont.aemeasurable hK_cont.aestronglyMeasurable).symm
        rw [hm1, hmap1]
        have hg₁_nn : ∀ x₀, 0 ≤ g₁ x₀ := fun x₀ => le_trans (le_of_lt hc₁) (hg₁_low x₀)
        have hwd := integral_withDensity_eq_integral_toReal_smul₀
          (μ := stdNormalMeasure) (f := fun x₀ : ℝ => ENNReal.ofReal (g₁ x₀))
          (ENNReal.continuous_ofReal.comp hg₁_cont).aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) K_ent
        rw [hwd]
        refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
        simp [ENNReal.toReal_ofReal (hg₁_nn x₀), smul_eq_mul]
      rw [hK_push] at houter_mono
      -- Chain rule of relative entropy: ∫ g₁ log g₁ + ∫ g₁ K_ent = ∫ f log f
      have hchain : (∫ x₀ : ℝ, g₁ x₀ * Real.log (g₁ x₀) ∂stdNormalMeasure) +
          (∫ x₀ : ℝ, g₁ x₀ * K_ent x₀ ∂stdNormalMeasure) =
          ∫ x, f x * Real.log (f x) ∂(stdNormalPi (Fin (m + 1))) := by
        have hg1_int1 : Integrable (fun x₀ : ℝ => g₁ x₀ * Real.log (g₁ x₀)) stdNormalMeasure := by
          let L1 := max (|Real.log c₁|) (|Real.log c₂|)
          refine (integrable_const (c₂ * L1)).mono
            (hg₁_cont.mul (Real.continuousOn_log.comp_continuous hg₁_cont fun x₀ =>
              ne_of_gt (lt_of_lt_of_le hc₁ (hg₁_low x₀)))).aestronglyMeasurable
            (Eventually.of_forall fun x₀ => ?_)
          have hgx_pos : 0 < g₁ x₀ := lt_of_lt_of_le hc₁ (hg₁_low x₀)
          have hl1 : Real.log c₁ ≤ Real.log (g₁ x₀) :=
            (Real.log_le_log_iff hc₁ hgx_pos).mpr (hg₁_low x₀)
          have hl2 : Real.log (g₁ x₀) ≤ Real.log c₂ :=
            (Real.log_le_log_iff hgx_pos hc₂_pos).mpr (hg₁_hi x₀)
          have habs : |Real.log (g₁ x₀)| ≤ L1 := by
            rw [abs_le]
            refine ⟨?_, ?_⟩
            · have := neg_abs_le (Real.log c₁); have := le_max_left (|Real.log c₁|) (|Real.log c₂|)
              linarith
            · have := le_abs_self (Real.log c₂); have := le_max_right (|Real.log c₁|) (|Real.log c₂|)
              linarith
          rw [norm_mul, Real.norm_of_nonneg (le_of_lt hgx_pos), Real.norm_eq_abs,
            Real.norm_of_nonneg (mul_nonneg (le_of_lt hc₂_pos) (by positivity))]
          exact mul_le_mul (hg₁_hi x₀) habs (abs_nonneg _) (le_of_lt hc₂_pos)
        have hgK_int1 : Integrable (fun x₀ : ℝ => g₁ x₀ * K_ent x₀) stdNormalMeasure := by
          refine (integrable_const (c₂ * M_K)).mono (hg₁_cont.mul hK_cont).aestronglyMeasurable
            (Eventually.of_forall fun x₀ => ?_)
          have hgx_nn : 0 ≤ g₁ x₀ := le_trans (le_of_lt hc₁) (hg₁_low x₀)
          rw [norm_mul, Real.norm_of_nonneg hgx_nn, Real.norm_eq_abs,
            Real.norm_of_nonneg (mul_nonneg (le_of_lt hc₂_pos) hMK_nn)]
          exact mul_le_mul (hg₁_hi x₀) (hMK_bd x₀) (abs_nonneg _) (le_of_lt hc₂_pos)
        rw [← integral_add hg1_int1 hgK_int1]
        have hflog_int := integrable_f_mul_log_stdNormalPi (m + 1) hf_cont hc₁ hf_low hf_hi
        have hflog_pair_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
            f ((finSplit m).symm p) * Real.log (f ((finSplit m).symm p)))
            (stdNormalMeasure.prod (stdNormalPi (Fin m))) :=
          hmp.integrable_comp_of_integrable hflog_int
        have hrhs_fub : (∫ x, f x * Real.log (f x) ∂(stdNormalPi (Fin (m + 1)))) =
            ∫ x₀ : ℝ, (∫ x' : Fin m → ℝ,
              f ((finSplit m).symm (x₀, x')) * Real.log (f ((finSplit m).symm (x₀, x')))
                ∂(stdNormalPi (Fin m))) ∂stdNormalMeasure := by
          have hflog_cont : Continuous (fun x => f x * Real.log (f x)) :=
            hf_cont.mul (Real.continuousOn_log.comp_continuous hf_cont fun x =>
              ne_of_gt (lt_of_lt_of_le hc₁ (hf_low x)))
          rw [← hmp.map_eq, integral_map hmp.aemeasurable hflog_cont.aestronglyMeasurable,
            integral_prod _ hflog_pair_int]
        rw [hrhs_fub]
        refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
        dsimp only [K_ent]
        have hgx_pos : 0 < g₁ x₀ := lt_of_lt_of_le hc₁ (hg₁_low x₀)
        rw [← integral_const_mul]
        have hg_def : g₁ x₀ * Real.log (g₁ x₀) =
            ∫ x' : Fin m → ℝ, f ((finSplit m).symm (x₀, x')) * Real.log (g₁ x₀)
              ∂(stdNormalPi (Fin m)) := by
          dsimp only [g₁]
          rw [← integral_mul_const]
        rw [hg_def]
        have hint_a : Integrable (fun x' : Fin m → ℝ =>
            f ((finSplit m).symm (x₀, x')) * Real.log (g₁ x₀)) (stdNormalPi (Fin m)) := by
          refine ((integrable_const c₂).mono
            (hf_cont.comp ((continuous_finSplit_symm m).comp
              (continuous_const.prodMk continuous_id))).aestronglyMeasurable
            (Eventually.of_forall fun x' => ?_)).mul_const _
          change ‖f ((finSplit m).symm (x₀, x'))‖ ≤ ‖c₂‖
          rw [Real.norm_of_nonneg (le_trans (le_of_lt hc₁) (hf_low _)),
            Real.norm_of_nonneg (le_of_lt hc₂_pos)]
          exact hf_hi _
        have hint_b : Integrable (fun x' : Fin m → ℝ =>
            g₁ x₀ * ((f ((finSplit m).symm (x₀, x')) / g₁ x₀) *
              Real.log (f ((finSplit m).symm (x₀, x')) / g₁ x₀))) (stdNormalPi (Fin m)) :=
          (integrable_f_mul_log_stdNormalPi m
            (f := fun x' => f ((finSplit m).symm (x₀, x')) / g₁ x₀)
            ((hf_cont.comp ((continuous_finSplit_symm m).comp
              (continuous_const.prodMk continuous_id))).div_const _)
            (div_pos hc₁ hc₂_pos)
            (fun x' => div_le_div₀ (le_trans (le_of_lt hc₁) (hf_low _))
              (hf_low _) hgx_pos (hg₁_hi x₀))
            (fun x' => div_le_div₀ (le_of_lt hc₂_pos) (hf_hi _) hc₁ (hg₁_low x₀))).const_mul _
        rw [← integral_add hint_a hint_b]
        refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
        dsimp only
        have hfx_pos : 0 < f ((finSplit m).symm (x₀, x')) := lt_of_lt_of_le hc₁ (hf_low _)
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hgx_pos),
          Real.log_div (ne_of_gt hfx_pos) (ne_of_gt hgx_pos)]
        ring
      linarith

/-! ## Section 3: Exact-Marginal Single-`ε` Rejection-Split Coupling for Compactly Supported Densities -/

private theorem continuous_id_mul_log : Continuous (fun t : ℝ => t * Real.log t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    rw [ContinuousAt, zero_mul]
    have hbd : ∀ᶠ t : ℝ in 𝓝 0, ‖t * Real.log t‖ ≤ 2 * Real.sqrt (|t|) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      by_cases h0 : t = 0
      · subst h0; simp
      · have habs_pos : 0 < |t| := abs_pos.mpr h0
        have hsq_pos : 0 < Real.sqrt (|t|) := Real.sqrt_pos.mpr habs_pos
        have hinv_le : Real.log ((Real.sqrt (|t|))⁻¹) ≤ (Real.sqrt (|t|))⁻¹ :=
          le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)) (sub_le_self _ zero_le_one)
        have hlog_eq : Real.log (|t|) = -2 * Real.log ((Real.sqrt (|t|))⁻¹) := by
          have h1 : (Real.sqrt (|t|)) ^ 2 = |t| := Real.sq_sqrt (le_of_lt habs_pos)
          conv_lhs => rw [← h1, Real.log_pow]
          rw [Real.log_inv]
          ring
        have hlog_neg : Real.log (|t|) ≤ 0 := Real.log_nonpos (le_of_lt habs_pos) (le_of_lt ht)
        have habs_log : |Real.log t| ≤ 2 * (Real.sqrt (|t|))⁻¹ := by
          rw [Real.log_abs] at hlog_neg hlog_eq
          rw [abs_of_nonpos hlog_neg, hlog_eq]
          linarith
        calc
          ‖t * Real.log t‖ = |t| * |Real.log t| := by
            rw [Real.norm_eq_abs, abs_mul]
          _ ≤ |t| * (2 * (Real.sqrt (|t|))⁻¹) :=
            mul_le_mul_of_nonneg_left habs_log (le_of_lt habs_pos)
          _ = 2 * Real.sqrt (|t|) := by
            have h1 : |t| = Real.sqrt (|t|) * Real.sqrt (|t|) :=
              (Real.mul_self_sqrt (le_of_lt habs_pos)).symm
            conv_lhs => lhs; rw [h1]
            field_simp [ne_of_gt hsq_pos]
    refine squeeze_zero_norm' hbd ?_
    have hc : Continuous (fun t : ℝ => 2 * Real.sqrt (|t|)) :=
      continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  · exact continuousAt_id.mul (Real.continuousAt_log ht₀)

private theorem mixture_mul_log_le {u ε : ℝ} (hu : 0 ≤ u) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((1 - ε) * u + ε) * Real.log ((1 - ε) * u + ε) ≤ (1 - ε) * (u * Real.log u) := by
  have h1ε : 0 < 1 - ε := by linarith
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp only [mul_zero, zero_mul, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hε0) (Real.log_nonpos (le_of_lt hε0) (le_of_lt hε1))
  · set v : ℝ := (1 - ε) * u + ε
    have hv_pos : 0 < v := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
    rw [Real.log_div (ne_of_gt hv_pos) (ne_of_gt hu_pos)] at h1
    have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos h1ε hu_pos))
    have hsimp1 : ((1 - ε) * u) * (v / u - 1) = (1 - ε) * (v - u) := by
      field_simp [ne_of_gt hu_pos]
    rw [hsimp1] at hm1
    have h2 := Real.log_le_sub_one_of_pos hv_pos
    have hm2 := mul_le_mul_of_nonneg_left h2 (le_of_lt hε0)
    have hsum : ((1 - ε) * u) * (Real.log v - Real.log u) + ε * Real.log v =
        v * Real.log v - (1 - ε) * (u * Real.log u) := by dsimp [v]; ring
    have hrsum : (1 - ε) * (v - u) + ε * (v - 1) = 0 := by dsimp [v]; ring
    linarith

/-- Uniform probability measure on `[0, 1] ⊂ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitInterval : IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  unfold unitIntervalMeasure
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem unitIntervalMeasure_Iic {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitIntervalMeasure (Set.Iic p) = ENNReal.ofReal p := by
  unfold unitIntervalMeasure
  have hset : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, le_trans h.2 hp1⟩⟩
  rw [Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc, sub_zero]

theorem unitIntervalMeasure_Ioi {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    unitIntervalMeasure (Set.Ioi p) = ENNReal.ofReal (1 - p) := by
  unfold unitIntervalMeasure
  have hset : Set.Ioi p ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc p 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, le_trans hp0 (le_of_lt h.1), h.2⟩⟩
  rw [Measure.restrict_apply measurableSet_Ioi, hset, Real.volume_Ioc]

/-- **Relaxed `2 Ent + 1` Exact-Marginal Finite-Dimensional Gaussian Transport Coupling (`Fin m → ℝ`)**:
For any continuous non-negative compactly supported probability density `f : (Fin m → ℝ) → ℝ`
with respect to `γ_m = stdNormalPi (Fin m)` (`∀ x, R² < ∑ i, x_i² → f x = 0`, `∫ f ∂γ_m = 1`),
there exist a Borel probability space `(Ω_T, P_T)` and measurable maps `Z, W : Ω_T → (Fin m → ℝ)`
with **exact marginals** `MeasurePreserving Z P_T γ_m` and
`P_T.map W = γ_m.withDensity (ENNReal.ofReal ∘ f)` satisfying the relaxed quadratic transport bound
`∫ ω, ∑ i, (W ω i - Z ω i)² ∂P_T ≤ 2 * ∫ x, f x * log (f x) ∂γ_m + 1` (with additive slack `+ 1`,
in contrast to the standard unrelaxed `T₂(1)` bound without an additive constant). -/
theorem stdNormalFin_relaxed_T2_coupling (m : ℕ)
    {f : (Fin m → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {R : ℝ} (hR : 0 ≤ R)
    (hf_supp : ∀ x : Fin m → ℝ, R ^ 2 < (∑ i : Fin m, (x i) ^ 2) → f x = 0)
    (hf_int : (∫ x, f x ∂(stdNormalPi (Fin m))) = 1) :
    ∃ (Ω_T : Type) (_ : MeasurableSpace Ω_T) (P_T : Measure Ω_T) (_ : IsProbabilityMeasure P_T)
      (Z W : Ω_T → (Fin m → ℝ)),
      Measurable Z ∧ Measurable W ∧
      MeasurePreserving Z P_T (stdNormalPi (Fin m)) ∧
      P_T.map W = (stdNormalPi (Fin m)).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∫ ω, (∑ i : Fin m, (W ω i - Z ω i) ^ 2) ∂P_T) ≤
        2 * (∫ x, f x * Real.log (f x) ∂(stdNormalPi (Fin m))) + 1 := by
  let γ := stdNormalPi (Fin m)
  -- Compact ball {x | ∑ i, (x i)² ≤ R²} is contained in [-R, R]^m, so f is globally bounded!
  have hf_bdd : ∃ M_f : ℝ, 1 ≤ M_f ∧ ∀ x, f x ≤ M_f := by
    let box : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-R) R
    have hbox_compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨C, hC⟩ := hbox_compact.exists_bound_of_continuousOn hf_cont.continuousOn
    refine ⟨max 1 C, le_max_left 1 C, fun x => ?_⟩
    by_cases hball : (∑ i : Fin m, (x i) ^ 2) ≤ R ^ 2
    · have hx_box : x ∈ box := by
        intro i _
        have hi : (x i) ^ 2 ≤ R ^ 2 :=
          le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)) hball
        have habs : |x i| ≤ R := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR]
          exact Real.sqrt_le_sqrt hi
        exact abs_le.mp habs
      exact le_trans (le_trans (le_abs_self (f x)) (by simpa [Real.norm_eq_abs] using hC x hx_box))
        (le_max_right 1 C)
    · rw [hf_supp x (not_le.mp hball)]
      exact le_trans zero_le_one (le_max_left 1 C)
  rcases hf_bdd with ⟨M_f, hMf_ge1, hMf_bd⟩
  -- Pick explicit ε ∈ (0, 1/2] small enough that the rejection error is ≤ 1
  let ε : ℝ := min (1 / 2 : ℝ) (1 / (2 * R ^ 2 + 4 * (m : ℝ) + 4) ^ 2)
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt1 : ε < 1 := by linarith
  have hε_small : ε ≤ 1 / (2 * R ^ 2 + 4 * (m : ℝ) + 4) ^ 2 := min_le_right _ _
  -- Mixture density f_ε(x) = (1 - ε) * f(x) + ε ∈ [ε, M_f + 1]
  let f_ε : (Fin m → ℝ) → ℝ := fun x => (1 - ε) * f x + ε
  have hfε_cont : Continuous f_ε := (hf_cont.const_mul (1 - ε)).add continuous_const
  have hfε_low : ∀ x, ε ≤ f_ε x := fun x => by
    dsimp only [f_ε]; have := hf_nn x; nlinarith
  have hfε_hi : ∀ x, f_ε x ≤ M_f + 1 := fun x => by
    dsimp only [f_ε]; have := hMf_bd x; have := hf_nn x; nlinarith
  have hf_int_fn : Integrable f γ := by
    refine (integrable_const M_f).mono hf_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hf_nn x), Real.norm_of_nonneg (by linarith)]
    exact hMf_bd x
  have hfε_int : (∫ x, f_ε x ∂γ) = 1 := by
    dsimp only [f_ε]
    rw [integral_add (hf_int_fn.const_mul (1 - ε)) (integrable_const ε),
      integral_const_mul, hf_int, integral_const, probReal_univ, one_smul]
    ring
  let T_ε := knotheTransport m f_ε
  have hTε_cont := continuous_knotheTransport m hfε_cont hε_pos hfε_low hfε_hi hfε_int
  have hTε_map := map_knotheTransport_stdNormalPi m hfε_cont hε_pos hfε_low hfε_hi hfε_int
  have hTε_l2 := integral_normSq_knotheTransport_sub_le m hfε_cont hε_pos hfε_low hfε_hi hfε_int
  -- Construct exact probability measure ν_f = γ.withDensity (ENNReal.ofReal ∘ f)
  let ν_f : Measure (Fin m → ℝ) := γ.withDensity (fun x => ENNReal.ofReal (f x))
  have hν_prob : IsProbabilityMeasure ν_f := by
    constructor
    dsimp only [ν_f]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int_fn (Eventually.of_forall hf_nn),
      hf_int, ENNReal.ofReal_one]
  -- Sample space Ω_T = (Fin m → ℝ) × (ℝ × (Fin m → ℝ)) with P_T = γ ⊗ (Unif[0,1] ⊗ ν_f)
  let Ω_T : Type := (Fin m → ℝ) × (ℝ × (Fin m → ℝ))
  let P_T : Measure Ω_T := γ.prod (unitIntervalMeasure.prod ν_f)
  have hPT_prob : IsProbabilityMeasure P_T := by infer_instance
  let accProb : (Fin m → ℝ) → ℝ := fun x => ((1 - ε) * f x) / f_ε x
  have hacc_cont : Continuous accProb :=
    (hf_cont.const_mul (1 - ε)).div hfε_cont fun x =>
      ne_of_gt (lt_of_lt_of_le hε_pos (hfε_low x))
  have hacc_nn : ∀ x, 0 ≤ accProb x := fun x =>
    div_nonneg (mul_nonneg (by linarith) (hf_nn x)) (le_of_lt (lt_of_lt_of_le hε_pos (hfε_low x)))
  have hacc_le1 : ∀ x, accProb x ≤ 1 := fun x => by
    dsimp only [accProb, f_ε]
    rw [div_le_one (lt_of_lt_of_le hε_pos (hfε_low x))]
    linarith
  let Z : Ω_T → (Fin m → ℝ) := Prod.fst
  let W : Ω_T → (Fin m → ℝ) := fun ω =>
    if ω.2.1 ≤ accProb (T_ε ω.1) then T_ε ω.1 else ω.2.2
  have hZ_meas : Measurable Z := measurable_fst
  have hcond_meas : MeasurableSet {ω : Ω_T | ω.2.1 ≤ accProb (T_ε ω.1)} :=
    measurableSet_le (measurable_fst.comp measurable_snd)
      (hacc_cont.measurable.comp (hTε_cont.measurable.comp measurable_fst))
  have hW_meas : Measurable W :=
    Measurable.ite hcond_meas (hTε_cont.measurable.comp measurable_fst)
      (measurable_snd.comp measurable_snd)
  have hZ_mp : MeasurePreserving Z P_T γ := MeasureTheory.measurePreserving_fst
  -- Exact W marginal: P_T.map W = ν_f
  have hW_map : P_T.map W = ν_f := by
    ext E hE
    rw [Measure.map_apply hW_meas hE]
    have h1 : P_T (W ⁻¹' E) = ∫⁻ ω, (W ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P_T := by
      rw [lintegral_indicator (hW_meas hE), setLIntegral_one]
    rw [h1]
    dsimp only [P_T]
    rw [lintegral_prod _ (measurable_const.indicator (hW_meas hE)).aemeasurable]
    have hinner_z : ∀ z : Fin m → ℝ,
        (∫⁻ q : ℝ × (Fin m → ℝ), (W ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) (z, q)
          ∂(unitIntervalMeasure.prod ν_f)) =
        ENNReal.ofReal (accProb (T_ε z)) * E.indicator (fun _ => (1 : ℝ≥0∞)) (T_ε z) +
          ENNReal.ofReal (1 - accProb (T_ε z)) * ν_f E := by
      intro z
      have hqm : Measurable (fun q : ℝ × (Fin m → ℝ) =>
          (W ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) (z, q)) :=
        (measurable_const.indicator (hW_meas hE)).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hqm.aemeasurable]
      have hu_eval : ∀ u : ℝ,
          (∫⁻ y : Fin m → ℝ, (W ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) (z, (u, y)) ∂ν_f) =
          (Set.Iic (accProb (T_ε z))).indicator
            (fun _ => E.indicator (fun _ => (1 : ℝ≥0∞)) (T_ε z)) u +
          (Set.Ioi (accProb (T_ε z))).indicator (fun _ => ν_f E) u := by
        intro u
        by_cases hu : u ≤ accProb (T_ε z)
        · have hnot : u ∉ Set.Ioi (accProb (T_ε z)) := not_lt.mpr hu
          have hmem : u ∈ Set.Iic (accProb (T_ε z)) := hu
          rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
          have hfn : (fun y : Fin m → ℝ =>
              (W ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) (z, (u, y))) =
              fun _ => E.indicator (fun _ => (1 : ℝ≥0∞)) (T_ε z) := by
            funext y
            by_cases hTz : T_ε z ∈ E <;> simp [W, hu, hTz]
          rw [hfn, lintegral_const, measure_univ, mul_one]
        · have hmem : u ∈ Set.Ioi (accProb (T_ε z)) := not_le.mp hu
          have hnot : u ∉ Set.Iic (accProb (T_ε z)) := hu
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hmem, zero_add]
          have hfn : (fun y : Fin m → ℝ =>
              (W ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) (z, (u, y))) =
              E.indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext y
            by_cases hy : y ∈ E <;> simp [W, hu, hy]
          rw [hfn, lintegral_indicator hE, setLIntegral_one]
      simp_rw [hu_eval]
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic),
        lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Ioi,
        setLIntegral_const, setLIntegral_const,
        unitIntervalMeasure_Iic (hacc_nn _) (hacc_le1 _),
        unitIntervalMeasure_Ioi (hacc_nn _) (hacc_le1 _)]
      ring
    simp_rw [hinner_z]
    have hm_a : Measurable (fun x : Fin m → ℝ =>
        ENNReal.ofReal (accProb x) * E.indicator (fun _ => (1 : ℝ≥0∞)) x) :=
      (ENNReal.continuous_ofReal.comp hacc_cont).measurable.mul (measurable_const.indicator hE)
    have hm_b : Measurable (fun x : Fin m → ℝ => ENNReal.ofReal (1 - accProb x) * ν_f E) :=
      ((ENNReal.continuous_ofReal.comp (continuous_const.sub hacc_cont)).measurable).mul_const _
    rw [lintegral_add_left
      (f := fun x => ENNReal.ofReal (accProb (T_ε x)) * E.indicator (fun _ => (1 : ℝ≥0∞)) (T_ε x))
      (hm_a.comp hTε_cont.measurable)]
    have hterm1 : (∫⁻ z, ENNReal.ofReal (accProb (T_ε z)) *
        E.indicator (fun _ => (1 : ℝ≥0∞)) (T_ε z) ∂γ) =
        ENNReal.ofReal (1 - ε) * ν_f E := by
      calc
        (∫⁻ z, (fun x => ENNReal.ofReal (accProb x) * E.indicator (fun _ => (1 : ℝ≥0∞)) x)
            (T_ε z) ∂γ)
            = ∫⁻ x, ENNReal.ofReal (accProb x) * E.indicator (fun _ => (1 : ℝ≥0∞)) x
                ∂(γ.map T_ε) := (lintegral_map hm_a hTε_cont.measurable).symm
        _ = ∫⁻ x, ENNReal.ofReal (f_ε x) *
              (ENNReal.ofReal (accProb x) * E.indicator (fun _ => (1 : ℝ≥0∞)) x) ∂γ := by
              rw [hTε_map]
              exact lintegral_withDensity_eq_lintegral_mul₀
                (ENNReal.continuous_ofReal.comp hfε_cont).aemeasurable hm_a.aemeasurable
        _ = ∫⁻ x, ENNReal.ofReal (1 - ε) *
              (ENNReal.ofReal (f x) * E.indicator (fun _ => (1 : ℝ≥0∞)) x) ∂γ := by
              refine lintegral_congr fun x => ?_
              have hfε_pos : 0 < f_ε x := lt_of_lt_of_le hε_pos (hfε_low x)
              rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hfε_pos)]
              have hcanc : f_ε x * accProb x = (1 - ε) * f x :=
                mul_div_cancel₀ _ (ne_of_gt hfε_pos)
              rw [hcanc, ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - ε), mul_assoc]
        _ = ENNReal.ofReal (1 - ε) * ν_f E := by
              have hm_fE : Measurable (fun x : Fin m → ℝ =>
                  ENNReal.ofReal (f x) * E.indicator (fun _ => (1 : ℝ≥0∞)) x) :=
                (ENNReal.continuous_ofReal.comp hf_cont).measurable.mul
                  (measurable_const.indicator hE)
              rw [lintegral_const_mul (ENNReal.ofReal (1 - ε)) hm_fE]
              congr 1
              dsimp only [ν_f]
              rw [withDensity_apply _ hE, ← lintegral_indicator hE]
              refine lintegral_congr fun x => ?_
              by_cases hx : x ∈ E <;> simp [hx]
    have hterm2 : (∫⁻ z, ENNReal.ofReal (1 - accProb (T_ε z)) * ν_f E ∂γ) =
        ENNReal.ofReal ε * ν_f E := by
      calc
        (∫⁻ z, (fun x => ENNReal.ofReal (1 - accProb x) * ν_f E) (T_ε z) ∂γ)
            = ∫⁻ x, ENNReal.ofReal (1 - accProb x) * ν_f E ∂(γ.map T_ε) :=
              (lintegral_map hm_b hTε_cont.measurable).symm
        _ = ∫⁻ x, ENNReal.ofReal (f_ε x) *
              (ENNReal.ofReal (1 - accProb x) * ν_f E) ∂γ := by
              rw [hTε_map]
              exact lintegral_withDensity_eq_lintegral_mul₀
                (ENNReal.continuous_ofReal.comp hfε_cont).aemeasurable hm_b.aemeasurable
        _ = ∫⁻ _x, ENNReal.ofReal ε * ν_f E ∂γ := by
              refine lintegral_congr fun x => ?_
              have hfε_pos : 0 < f_ε x := lt_of_lt_of_le hε_pos (hfε_low x)
              rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hfε_pos)]
              have hcanc : f_ε x * (1 - accProb x) = ε := by
                dsimp only [accProb]
                rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hfε_pos)]
                dsimp only [f_ε]
                ring
              rw [hcanc]
        _ = ENNReal.ofReal ε * ν_f E := by
              rw [lintegral_const, measure_univ, mul_one]
    rw [hterm1, hterm2, ← add_mul, ← ENNReal.ofReal_add (by linarith) (le_of_lt hε_pos)]
    have h1_eq : (1 - ε) + ε = 1 := by ring
    rw [h1_eq, ENNReal.ofReal_one, one_mul]
  -- L² transport bound: ∫ ∑ i, (W ω i - Z ω i)² ∂P_T ≤ 2 * ∫ f log f ∂γ + 1
  have hl2_total : (∫ ω, (∑ i : Fin m, (W ω i - Z ω i) ^ 2) ∂P_T) ≤
      2 * (∫ x, f x * Real.log (f x) ∂γ) + 1 := by
    -- Pointwise majorant on Ω_T:
    -- On u ≤ accProb(T_ε z), ∑ (W_i - z_i)² = ∑ (T_ε(z)_i - z_i)²
    -- On u > accProb(T_ε z) and ∑ y_i² ≤ R² (which holds ν_f-a.e.!), ∑ (y_i - z_i)² ≤ 2 R² + 2 ∑ z_i²
    have hν_ball : ∀ᵐ y ∂ν_f, (∑ i : Fin m, (y i) ^ 2) ≤ R ^ 2 := by
      let S_out : Set (Fin m → ℝ) := {y | R ^ 2 < ∑ i : Fin m, (y i) ^ 2}
      have hS_meas : MeasurableSet S_out :=
        measurableSet_lt measurable_const
          (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2)
      have hzero : ν_f S_out = 0 := by
        dsimp only [ν_f]
        rw [withDensity_apply _ hS_meas]
        have h0 : ∀ y ∈ S_out, ENNReal.ofReal (f y) = 0 := fun y hy => by
          rw [hf_supp y hy, ENNReal.ofReal_zero]
        rw [setLIntegral_congr_fun hS_meas h0, lintegral_zero]
      rw [ae_iff]
      convert hzero using 2
      ext y; simp [S_out]
    -- Compute integral via Fubini on γ ⊗ (unitIntervalMeasure ⊗ ν_f)
    let cost : Ω_T → ℝ := fun ω => ∑ i : Fin m, (W ω i - Z ω i) ^ 2
    have hcost_meas : Measurable cost :=
      Finset.measurable_sum Finset.univ fun i _ =>
        (((measurable_pi_apply i).comp hW_meas).sub
          ((measurable_pi_apply i).comp hZ_meas)).pow_const 2
    -- Dominate cost by C_cost + 4 * ∑ z_i²
    let Bm : ℝ := knotheBound m ε (M_f + 1)
    have hBm_nn : 0 ≤ Bm := knotheBound_nonneg m ε (M_f + 1)
    have hcost_ae_dom : ∀ᵐ ω ∂P_T,
        cost ω ≤ (m : ℝ) * Bm ^ 2 + 2 * R ^ 2 + 2 * ∑ i : Fin m, (ω.1 i) ^ 2 := by
      have hprod_ae : ∀ᵐ ω ∂P_T, (∑ i : Fin m, (ω.2.2 i) ^ 2) ≤ R ^ 2 := by
        have hmp_y : MeasurePreserving (fun ω : Ω_T => ω.2.2) P_T ν_f :=
          (MeasureTheory.measurePreserving_snd (μ := unitIntervalMeasure) (ν := ν_f)).comp
            (MeasureTheory.measurePreserving_snd (μ := γ)
              (ν := unitIntervalMeasure.prod ν_f))
        exact hmp_y.quasiMeasurePreserving.ae hν_ball
      filter_upwards [hprod_ae] with ω hy_ball
      dsimp only [cost, W, Z]
      by_cases hu : ω.2.1 ≤ accProb (T_ε ω.1)
      · simp only [hu, ↓reduceIte]
        have h1 : ∑ i : Fin m, (T_ε ω.1 i - ω.1 i) ^ 2 ≤ (m : ℝ) * Bm ^ 2 := by
          calc
            ∑ i : Fin m, (T_ε ω.1 i - ω.1 i) ^ 2
                ≤ ∑ _i : Fin m, Bm ^ 2 := Finset.sum_le_sum fun i _ => by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _)
                    (abs_knotheTransport_sub_le m hfε_cont hε_pos hfε_low hfε_hi hfε_int ω.1 i) 2
            _ = (m : ℝ) * Bm ^ 2 := by simp
        have hz_nn : 0 ≤ ∑ i : Fin m, (ω.1 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith [sq_nonneg R]
      · simp only [hu, ↓reduceIte]
        have h2 : ∑ i : Fin m, (ω.2.2 i - ω.1 i) ^ 2 ≤
            2 * (∑ i : Fin m, (ω.2.2 i) ^ 2) + 2 * (∑ i : Fin m, (ω.1 i) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [sq_nonneg (ω.2.2 i + ω.1 i)]
        have hBm2_nn : 0 ≤ (m : ℝ) * Bm ^ 2 := by positivity
        linarith
    have hz_sq_int : Integrable (fun z : Fin m → ℝ => ∑ i : Fin m, (z i) ^ 2) γ := by
      refine integrable_finsetSum Finset.univ fun i _ => ?_
      have hmp_i : MeasurePreserving (Function.eval i) γ stdNormalMeasure :=
        measurePreserving_eval (fun _ : Fin m => stdNormalMeasure) i
      exact hmp_i.integrable_comp_of_integrable (integrable_pow_stdNormalMeasure 2)
    have hdom_PT_int : Integrable (fun ω : Ω_T =>
        (m : ℝ) * Bm ^ 2 + 2 * R ^ 2 + 2 * ∑ i : Fin m, (ω.1 i) ^ 2) P_T :=
      (integrable_const _).add ((hZ_mp.integrable_comp_of_integrable hz_sq_int).const_mul 2)
    have hcost_int : Integrable cost P_T := by
      refine hdom_PT_int.mono hcost_meas.aestronglyMeasurable ?_
      filter_upwards [hcost_ae_dom] with ω hω
      have hnn : 0 ≤ cost ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hdnn : 0 ≤ (m : ℝ) * Bm ^ 2 + 2 * R ^ 2 + 2 * ∑ i : Fin m, (ω.1 i) ^ 2 :=
        le_trans hnn hω
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hdnn]
      exact hω
    -- Better pointwise a.e. split bound:
    -- cost ω ≤ ∑ (T_ε z_i - z_i)² + 1_{u > accProb(T_ε z)} * (2 R² + 2 ∑ z_i²)
    let mainTerm : Ω_T → ℝ := fun ω => ∑ i : Fin m, (T_ε ω.1 i - ω.1 i) ^ 2
    let rejTerm : Ω_T → ℝ := fun ω =>
      (if ω.2.1 ≤ accProb (T_ε ω.1) then (0 : ℝ) else 1) *
        (2 * R ^ 2 + 2 * ∑ i : Fin m, (ω.1 i) ^ 2)
    have hmain_int_γ : Integrable (fun z : Fin m → ℝ => ∑ i : Fin m, (T_ε z i - z i) ^ 2) γ := by
      refine (integrable_const ((m : ℝ) * Bm ^ 2)).mono
        (continuous_finsetSum Finset.univ fun i _ =>
          (((continuous_apply i).comp hTε_cont).sub (continuous_apply i)).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      have hnn : 0 ≤ ∑ i : Fin m, (T_ε z i - z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
      calc
        ∑ i : Fin m, (T_ε z i - z i) ^ 2 ≤ ∑ _i : Fin m, Bm ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_knotheTransport_sub_le m hfε_cont hε_pos hfε_low hfε_hi hfε_int z i) 2
        _ = (m : ℝ) * Bm ^ 2 := by simp
    have hmain_int : Integrable mainTerm P_T := hZ_mp.integrable_comp_of_integrable hmain_int_γ
    have hrej_meas : Measurable rejTerm :=
      (Measurable.ite hcond_meas measurable_const measurable_const).mul
        (measurable_const.add ((Finset.measurable_sum Finset.univ fun i _ =>
          ((measurable_pi_apply i).comp measurable_fst).pow_const 2).const_mul 2))
    have hrej_int : Integrable rejTerm P_T := by
      refine ((integrable_const (2 * R ^ 2)).add
        ((hZ_mp.integrable_comp_of_integrable hz_sq_int).const_mul 2)).mono
        hrej_meas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      dsimp only [rejTerm, Z, Pi.add_apply, Function.comp_apply]
      have hw_nn : 0 ≤ 2 * R ^ 2 + 2 * ∑ i : Fin m, (ω.1 i) ^ 2 :=
        add_nonneg (by positivity) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      by_cases hu : ω.2.1 ≤ accProb (T_ε ω.1)
      · simp only [hu, ↓reduceIte, zero_mul, norm_zero]
        rw [Real.norm_of_nonneg hw_nn]
        exact hw_nn
      · simp only [hu, ↓reduceIte, one_mul]
        exact le_rfl
    have hcost_le_split : ∀ᵐ ω ∂P_T, cost ω ≤ mainTerm ω + rejTerm ω := by
      have hprod_ae : ∀ᵐ ω ∂P_T, (∑ i : Fin m, (ω.2.2 i) ^ 2) ≤ R ^ 2 := by
        have hmp_y : MeasurePreserving (fun ω : Ω_T => ω.2.2) P_T ν_f :=
          (MeasureTheory.measurePreserving_snd (μ := unitIntervalMeasure) (ν := ν_f)).comp
            (MeasureTheory.measurePreserving_snd (μ := γ)
              (ν := unitIntervalMeasure.prod ν_f))
        exact hmp_y.quasiMeasurePreserving.ae hν_ball
      filter_upwards [hprod_ae] with ω hy_ball
      dsimp only [cost, mainTerm, rejTerm, W, Z]
      by_cases hu : ω.2.1 ≤ accProb (T_ε ω.1)
      · simp [hu]
      · simp only [hu, ↓reduceIte, one_mul]
        have hnn_main : 0 ≤ ∑ i : Fin m, (T_ε ω.1 i - ω.1 i) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : ∑ i : Fin m, (ω.2.2 i - ω.1 i) ^ 2 ≤
            2 * (∑ i : Fin m, (ω.2.2 i) ^ 2) + 2 * (∑ i : Fin m, (ω.1 i) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [sq_nonneg (ω.2.2 i + ω.1 i)]
        linarith
    have hsplit_int_le : (∫ x, cost x ∂P_T) ≤ ∫ x, (mainTerm x + rejTerm x) ∂P_T :=
      integral_mono_ae hcost_int (hmain_int.add hrej_int) hcost_le_split
    rw [integral_add hmain_int hrej_int] at hsplit_int_le
    -- Evaluate ∫ mainTerm ∂P_T ≤ 2 ∫ f log f ∂γ
    have hmain_eval : (∫ ω, mainTerm ω ∂P_T) = ∫ z, (∑ i : Fin m, (T_ε z i - z i) ^ 2) ∂γ := by
      have hcont_main : Continuous (fun z : Fin m → ℝ => ∑ i : Fin m, (T_ε z i - z i) ^ 2) :=
        continuous_finsetSum Finset.univ fun i _ =>
          (((continuous_apply i).comp hTε_cont).sub (continuous_apply i)).pow 2
      calc
        (∫ ω, mainTerm ω ∂P_T)
            = ∫ z, (∑ i : Fin m, (T_ε z i - z i) ^ 2) ∂(P_T.map Z) :=
              (integral_map hZ_mp.aemeasurable hcont_main.aestronglyMeasurable).symm
        _ = ∫ z, (∑ i : Fin m, (T_ε z i - z i) ^ 2) ∂γ := by rw [hZ_mp.map_eq]
    have hent_f_int : Integrable (fun x => f x * Real.log (f x)) γ := by
      have hcont_flog : Continuous (fun x => f x * Real.log (f x)) :=
        continuous_id_mul_log.comp hf_cont
      let box_bd : ℝ := max 1 (M_f * |Real.log M_f| + 1)
      refine (integrable_const box_bd).mono hcont_flog.aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ box_bd)]
      rcases eq_or_lt_of_le (hf_nn x) with h0 | hpos
      · rw [← h0, zero_mul, abs_zero]; positivity
      · rcases le_total (f x) 1 with hle1 | hge1
        · -- For 0 < t ≤ 1, |t log t| = -t log t ≤ 1 (since log(1/t) ≤ 1/t - 1 ⟹ -t log t ≤ 1 - t ≤ 1)
          have hlog_np : Real.log (f x) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          rw [Real.log_inv] at hinv
          have hm := mul_le_mul_of_nonneg_left hinv (le_of_lt hpos)
          have hs : f x * ((f x)⁻¹ - 1) = 1 - f x := by field_simp [ne_of_gt hpos]
          rw [hs] at hm
          have habs : |f x * Real.log (f x)| ≤ 1 := by
            rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) hlog_np)]
            linarith
          exact le_trans habs (le_max_left _ _)
        · have hlog_nn : 0 ≤ Real.log (f x) := Real.log_nonneg hge1
          have hlog_le : Real.log (f x) ≤ |Real.log M_f| :=
            le_trans ((Real.log_le_log_iff hpos (lt_of_lt_of_le hpos (hMf_bd x))).mpr (hMf_bd x))
              (le_abs_self _)
          have habs : |f x * Real.log (f x)| ≤ M_f * |Real.log M_f| + 1 := by
            rw [abs_of_nonneg (mul_nonneg (le_of_lt hpos) hlog_nn)]
            have hm := mul_le_mul (hMf_bd x) hlog_le hlog_nn (by linarith)
            linarith
          exact le_trans habs (le_max_right _ _)
    have hent_f_nn : 0 ≤ ∫ x, f x * Real.log (f x) ∂γ := by
      have h1 : (0 : ℝ) = ∫ x, (f x - 1) ∂γ := by
        rw [integral_sub hf_int_fn (integrable_const 1), hf_int, integral_const,
          probReal_univ, one_smul, sub_self]
      rw [h1]
      refine integral_mono (hf_int_fn.sub (integrable_const 1)) hent_f_int fun x => ?_
      dsimp only
      rcases eq_or_lt_of_le (hf_nn x) with h0 | hpos
      · rw [← h0]; norm_num
      · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at hinv
        have hm := mul_le_mul_of_nonneg_left hinv (le_of_lt hpos)
        have hs : f x * ((f x)⁻¹ - 1) = 1 - f x := by field_simp [ne_of_gt hpos]
        rw [hs] at hm
        linarith
    have hent_ε_le : (∫ x, f_ε x * Real.log (f_ε x) ∂γ) ≤ ∫ x, f x * Real.log (f x) ∂γ := by
      have hfε_log_int := integrable_f_mul_log_stdNormalPi m hfε_cont hε_pos hfε_low hfε_hi
      have hmono := integral_mono hfε_log_int (hent_f_int.const_mul (1 - ε)) fun x =>
        mixture_mul_log_le (hf_nn x) hε_pos hε_lt1
      rw [integral_const_mul] at hmono
      have hsub : (1 - ε) * (∫ x, f x * Real.log (f x) ∂γ) ≤ ∫ x, f x * Real.log (f x) ∂γ := by
        have hle1 : 1 - ε ≤ 1 := by linarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hent_f_nn
      exact le_trans hmono hsub
    -- Evaluate ∫ rejTerm ∂P_T ≤ 1 via Fubini and Cauchy–Schwarz
    have hrej_eval : (∫ ω, rejTerm ω ∂P_T) =
        ∫ z, (1 - accProb (T_ε z)) * (2 * R ^ 2 + 2 * ∑ i : Fin m, (z i) ^ 2) ∂γ := by
      dsimp only [P_T]
      rw [integral_prod _ hrej_int]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have hq_int : Integrable (fun q : ℝ × (Fin m → ℝ) => rejTerm (z, q))
          (unitIntervalMeasure.prod ν_f) := by
        refine (integrable_const (2 * R ^ 2 + 2 * ∑ i : Fin m, (z i) ^ 2)).mono
          (hrej_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun q => ?_)
        dsimp only [rejTerm]
        have hw_nn : 0 ≤ 2 * R ^ 2 + 2 * ∑ i : Fin m, (z i) ^ 2 :=
          add_nonneg (by positivity) (mul_nonneg (by norm_num)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        by_cases hu : q.1 ≤ accProb (T_ε z)
        · simp only [hu, ↓reduceIte, zero_mul, norm_zero]
          rw [Real.norm_of_nonneg hw_nn]
          exact hw_nn
        · simp only [hu, ↓reduceIte, one_mul]
          exact le_rfl
      rw [integral_prod (fun q : ℝ × (Fin m → ℝ) => rejTerm (z, q)) hq_int]
      have hu_fn : (fun u : ℝ => ∫ y : Fin m → ℝ, rejTerm (z, (u, y)) ∂ν_f) =
          (Set.Ioi (accProb (T_ε z))).indicator
            (fun _ => 2 * R ^ 2 + 2 * ∑ i : Fin m, (z i) ^ 2) := by
        funext u
        dsimp only [rejTerm]
        by_cases hu : u ≤ accProb (T_ε z)
        · simp [hu]
        · have hmem : u ∈ Set.Ioi (accProb (T_ε z)) := not_le.mp hu
          simp [hu, Set.indicator_of_mem hmem, probReal_univ]
      rw [hu_fn, integral_indicator measurableSet_Ioi, setIntegral_const,
        Measure.real, unitIntervalMeasure_Ioi (hacc_nn _) (hacc_le1 _),
        ENNReal.toReal_ofReal (by linarith [hacc_le1 (T_ε z)]), smul_eq_mul]
    have h1_sub_acc_int : (∫ z, (1 - accProb (T_ε z)) ∂γ) = ε := by
      have hm1 : (∫ z, (1 - accProb (T_ε z)) ∂γ) =
          ∫ x, (1 - accProb x) ∂(γ.map T_ε) :=
        (integral_map hTε_cont.aemeasurable
          (continuous_const.sub hacc_cont).aestronglyMeasurable).symm
      rw [hm1, hTε_map]
      have hfε_nn : ∀ x, 0 ≤ f_ε x := fun x => le_of_lt (lt_of_lt_of_le hε_pos (hfε_low x))
      have hwd := integral_withDensity_eq_integral_toReal_smul₀
        (μ := γ) (f := fun x => ENNReal.ofReal (f_ε x))
        (ENNReal.continuous_ofReal.comp hfε_cont).aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
        (fun x => 1 - accProb x)
      rw [hwd]
      have hcongr : (∫ x, (ENNReal.ofReal (f_ε x)).toReal • (1 - accProb x) ∂γ) =
          ∫ _x, ε ∂γ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hfε_nn x), smul_eq_mul]
        have hfε_pos : 0 < f_ε x := lt_of_lt_of_le hε_pos (hfε_low x)
        dsimp only [accProb]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hfε_pos)]
        dsimp only [f_ε]
        ring
      rw [hcongr, integral_const, probReal_univ, one_smul]
    -- Bound ∫ (1 - accProb(T_ε z)) * (2 R² + 2 ∑ z_i²) ∂γ ≤ 1
    have hrej_le_one : (∫ ω, rejTerm ω ∂P_T) ≤ 1 := by
      rw [hrej_eval]
      let q_z : (Fin m → ℝ) → ℝ := fun z => 1 - accProb (T_ε z)
      have hq_cont : Continuous q_z := continuous_const.sub (hacc_cont.comp hTε_cont)
      have hq_nn : ∀ z, 0 ≤ q_z z := fun z => sub_nonneg.mpr (hacc_le1 _)
      have hq_le1 : ∀ z, q_z z ≤ 1 := fun z => sub_le_self 1 (hacc_nn _)
      have hq_int : Integrable q_z γ := by
        refine (integrable_const (1 : ℝ)).mono hq_cont.aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (hq_nn z), Real.norm_of_nonneg zero_le_one]
        exact hq_le1 z
      have hq2_int : Integrable (fun z => (q_z z) ^ 2) γ := by
        refine (integrable_const (1 : ℝ)).mono (hq_cont.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg zero_le_one]
        nlinarith [hq_nn z, hq_le1 z]
      have hq2_le : (∫ z, (q_z z) ^ 2 ∂γ) ≤ ε := by
        rw [← h1_sub_acc_int]
        exact integral_mono hq2_int hq_int fun z => by nlinarith [hq_nn z, hq_le1 z]
      -- Bound ∫ q_z(z) * (∑ z_i²) ∂γ via AM-GM: q_z * s ≤ (1 / (2 α)) * q_z² + (α / 2) * s²
      let D_den : ℝ := 2 * R ^ 2 + 4 * (m : ℝ) + 4
      have hD_pos : 0 < D_den := by dsimp [D_den]; positivity
      have hsqrt_ε : Real.sqrt ε ≤ 1 / D_den := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / D_den)]
        refine Real.sqrt_le_sqrt ?_
        simpa [one_div, inv_pow] using hε_small
      -- Each coordinate has ∫ (z i)⁴ ∂γ = 3, so ∫ q_z(z) * (z i)² ∂γ ≤ 2 * √ε
      have hcoord_le : ∀ i : Fin m,
          (∫ z, q_z z * (z i) ^ 2 ∂γ) ≤ 2 * Real.sqrt ε := by
        intro i
        have hmp_i : MeasurePreserving (Function.eval i) γ stdNormalMeasure :=
          measurePreserving_eval (fun _ : Fin m => stdNormalMeasure) i
        have hzi4_int : Integrable (fun z : Fin m → ℝ => ((z i) ^ 2) ^ 2) γ := by
          have hfn : (fun z : Fin m → ℝ => ((z i) ^ 2) ^ 2) = fun z => (z i) ^ 4 := by
            funext z; ring
          rw [hfn]
          exact hmp_i.integrable_comp_of_integrable (integrable_pow_stdNormalMeasure 4)
        have hzi4_eq : (∫ z : Fin m → ℝ, ((z i) ^ 2) ^ 2 ∂γ) ≤ 4 := by
          have hfn : (fun z : Fin m → ℝ => ((z i) ^ 2) ^ 2) = fun z => (z i) ^ 4 := by
            funext z; ring
          have heval4 : (∫ z : Fin m → ℝ, (z i) ^ 4 ∂γ) = 3 := by
            calc
              (∫ z : Fin m → ℝ, (z i) ^ 4 ∂γ)
                  = ∫ t : ℝ, t ^ 4 ∂(γ.map (Function.eval i)) :=
                    (integral_map hmp_i.aemeasurable
                      (continuous_id.pow 4).aestronglyMeasurable).symm
              _ = ∫ t : ℝ, t ^ 4 ∂stdNormalMeasure := by rw [hmp_i.map_eq]
              _ = 3 := integral_stdNormal_pow_four
          rw [hfn, heval4]
          norm_num
        have hα_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
        let β_w : ℝ := Real.sqrt ε / 2
        have hβ_pos : 0 < β_w := by positivity
        have hpt : ∀ z : Fin m → ℝ,
            q_z z * (z i) ^ 2 ≤ (1 / (2 * β_w)) * (q_z z) ^ 2 + (β_w / 2) * ((z i) ^ 2) ^ 2 := by
          intro z
          have hsq : 0 ≤ (q_z z - β_w * (z i) ^ 2) ^ 2 := sq_nonneg _
          have hm : 2 * β_w * (q_z z * (z i) ^ 2) ≤
              (q_z z) ^ 2 + β_w ^ 2 * ((z i) ^ 2) ^ 2 := by nlinarith
          have hd := div_le_div_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ 2 * β_w)
          have h1 : 2 * β_w * (q_z z * (z i) ^ 2) / (2 * β_w) = q_z z * (z i) ^ 2 := by
            field_simp [ne_of_gt hβ_pos]
          have h2 : ((q_z z) ^ 2 + β_w ^ 2 * ((z i) ^ 2) ^ 2) / (2 * β_w) =
              (1 / (2 * β_w)) * (q_z z) ^ 2 + (β_w / 2) * ((z i) ^ 2) ^ 2 := by
            field_simp [ne_of_gt hβ_pos]
          linarith
        have hqzi_int : Integrable (fun z : Fin m → ℝ => q_z z * (z i) ^ 2) γ := by
          refine ((hq2_int.const_mul (1 / (2 * β_w))).add
            (hzi4_int.const_mul (β_w / 2))).mono
            (hq_cont.measurable.mul ((measurable_pi_apply i).pow_const 2)).aestronglyMeasurable
            (Eventually.of_forall fun z => ?_)
          dsimp only [Pi.add_apply]
          have hnn : 0 ≤ q_z z * (z i) ^ 2 := mul_nonneg (hq_nn z) (sq_nonneg _)
          rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (le_trans hnn (hpt z))]
          exact hpt z
        have hmono : (∫ z, q_z z * (z i) ^ 2 ∂γ) ≤
            ∫ z, ((1 / (2 * β_w)) * (q_z z) ^ 2 + (β_w / 2) * ((z i) ^ 2) ^ 2) ∂γ :=
          integral_mono hqzi_int
            ((hq2_int.const_mul (1 / (2 * β_w))).add (hzi4_int.const_mul (β_w / 2))) hpt
        rw [integral_add (hq2_int.const_mul _) (hzi4_int.const_mul _),
          integral_const_mul, integral_const_mul] at hmono
        have h1 : (1 / (2 * β_w)) * (∫ z, (q_z z) ^ 2 ∂γ) ≤ Real.sqrt ε := by
          calc
            (1 / (2 * β_w)) * (∫ z, (q_z z) ^ 2 ∂γ)
                ≤ (1 / (2 * β_w)) * ε := mul_le_mul_of_nonneg_left hq2_le (by positivity)
            _ = Real.sqrt ε := by
                  dsimp only [β_w]
                  have hsq_ε : ε = Real.sqrt ε * Real.sqrt ε :=
                    (Real.mul_self_sqrt (le_of_lt hε_pos)).symm
                  conv_lhs => rhs; rw [hsq_ε]
                  field_simp [ne_of_gt hα_pos]
        have h2 : (β_w / 2) * (∫ z, ((z i) ^ 2) ^ 2 ∂γ) ≤ Real.sqrt ε := by
          calc
            (β_w / 2) * (∫ z, ((z i) ^ 2) ^ 2 ∂γ)
                ≤ (β_w / 2) * 4 := mul_le_mul_of_nonneg_left hzi4_eq (by positivity)
            _ = Real.sqrt ε := by dsimp [β_w]; ring
        linarith
      -- Assemble ∫ q_z(z) * (2 R² + 2 ∑ z_i²) ∂γ
      have hqzi_int_all : ∀ i : Fin m, Integrable (fun z : Fin m → ℝ => q_z z * (z i) ^ 2) γ := by
        intro i
        have hmp_i : MeasurePreserving (Function.eval i) γ stdNormalMeasure :=
          measurePreserving_eval (fun _ : Fin m => stdNormalMeasure) i
        have hzi2_int : Integrable (fun z : Fin m → ℝ => (z i) ^ 2) γ :=
          hmp_i.integrable_comp_of_integrable (integrable_pow_stdNormalMeasure 2)
        refine hzi2_int.mono
          (hq_cont.measurable.mul ((measurable_pi_apply i).pow_const 2)).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hq_nn z) (sq_nonneg _)),
          Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (hq_le1 z)
      have hexp_rej : (fun z : Fin m → ℝ => q_z z * (2 * R ^ 2 + 2 * ∑ i : Fin m, (z i) ^ 2)) =
          fun z => (2 * R ^ 2) * q_z z + 2 * ∑ i : Fin m, q_z z * (z i) ^ 2 := by
        funext z
        have hs : q_z z * (∑ i : Fin m, (z i) ^ 2) = ∑ i : Fin m, q_z z * (z i) ^ 2 :=
          Finset.mul_sum Finset.univ (fun i => (z i) ^ 2) (q_z z)
        linarith
      change (∫ z, q_z z * (2 * R ^ 2 + 2 * ∑ i : Fin m, (z i) ^ 2) ∂γ) ≤ 1
      rw [hexp_rej, integral_add (hq_int.const_mul _)
        ((integrable_finsetSum Finset.univ fun i _ => hqzi_int_all i).const_mul 2),
        integral_const_mul, h1_sub_acc_int, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ => hqzi_int_all i]
      have hsum_le : (∑ i : Fin m, ∫ z, q_z z * (z i) ^ 2 ∂γ) ≤
          (m : ℝ) * (2 * Real.sqrt ε) := by
        calc
          ∑ i : Fin m, ∫ z, q_z z * (z i) ^ 2 ∂γ
              ≤ ∑ _i : Fin m, 2 * Real.sqrt ε := Finset.sum_le_sum fun i _ => hcoord_le i
          _ = (m : ℝ) * (2 * Real.sqrt ε) := by simp
      have hε_le_sqrt : ε ≤ Real.sqrt ε := by
        have h1 : Real.sqrt ε ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hε_lt1)
        calc
          ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt (le_of_lt hε_pos)).symm
          _ ≤ 1 * Real.sqrt ε := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
          _ = Real.sqrt ε := one_mul _
      calc
        2 * R ^ 2 * ε + 2 * (∑ i : Fin m, ∫ z, q_z z * (z i) ^ 2 ∂γ)
            ≤ 2 * R ^ 2 * Real.sqrt ε + 4 * (m : ℝ) * Real.sqrt ε := by
              have h1 := mul_le_mul_of_nonneg_left hε_le_sqrt (by positivity : (0 : ℝ) ≤ 2 * R ^ 2)
              linarith
        _ ≤ D_den * Real.sqrt ε := by
              have hleD : 2 * R ^ 2 + 4 * (m : ℝ) ≤ D_den := by dsimp [D_den]; linarith
              calc
                2 * R ^ 2 * Real.sqrt ε + 4 * (m : ℝ) * Real.sqrt ε
                    = (2 * R ^ 2 + 4 * (m : ℝ)) * Real.sqrt ε := by ring
                _ ≤ D_den * Real.sqrt ε :=
                    mul_le_mul_of_nonneg_right hleD (Real.sqrt_nonneg ε)
        _ ≤ D_den * (1 / D_den) := mul_le_mul_of_nonneg_left hsqrt_ε (le_of_lt hD_pos)
        _ = 1 := by field_simp [ne_of_gt hD_pos]
    linarith
  exact ⟨Ω_T, inferInstance, P_T, hPT_prob, Z, W, hZ_meas, hW_meas, hZ_mp, hW_map, hl2_total⟩

/-- **Relaxed `2 Ent + 1` Exact-Marginal Finite-Dimensional Gaussian Transport Coupling (`ι → ℝ`, `[Fintype ι]`)**:
Transfers `stdNormalFin_relaxed_T2_coupling` along `Fintype.equivFin ι` to any finite index type `ι`
for continuous non-negative compactly supported densities `f` (`∀ x, R² < ∑ i, x_i² → f x = 0`),
yielding the relaxed quadratic cost bound `2 * Ent_γ(f) + 1` with additive constant `+ 1`. -/
theorem stdNormalPi_relaxed_T2_coupling {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {R : ℝ} (hR : 0 ≤ R)
    (hf_supp : ∀ x : ι → ℝ, R ^ 2 < (∑ i : ι, (x i) ^ 2) → f x = 0)
    (hf_int : (∫ x, f x ∂(stdNormalPi ι)) = 1) :
    ∃ (Ω_T : Type) (_ : MeasurableSpace Ω_T) (P_T : Measure Ω_T) (_ : IsProbabilityMeasure P_T)
      (Z W : Ω_T → (ι → ℝ)),
      Measurable Z ∧ Measurable W ∧
      MeasurePreserving Z P_T (stdNormalPi ι) ∧
      P_T.map W = (stdNormalPi ι).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      (∫ ω, (∑ i : ι, (W ω i - Z ω i) ^ 2) ∂P_T) ≤
        2 * (∫ x, f x * Real.log (f x) ∂(stdNormalPi ι)) + 1 := by
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let E_pi : (Fin m → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm
  have hE_apply : ∀ (x : Fin m → ℝ) (i : ι), E_pi x i = x (e i) := fun x i => by
    change (Equiv.piCongrLeft (fun _ : ι => ℝ) e.symm) x i = x (e i)
    conv_lhs => rw [← e.symm_apply_apply i]
    exact Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e.symm x (e i)
  have hE_cont : Continuous E_pi :=
    continuous_pi fun i => by simpa only [hE_apply] using continuous_apply (e i)
  have hE_mp : MeasurePreserving E_pi (stdNormalPi (Fin m)) (stdNormalPi ι) :=
    measurePreserving_piCongrLeft (fun _ : ι => stdNormalMeasure) e.symm
  let f_m : (Fin m → ℝ) → ℝ := fun x => f (E_pi x)
  have hfm_cont : Continuous f_m := hf_cont.comp hE_cont
  have hfm_nn : ∀ x, 0 ≤ f_m x := fun x => hf_nn (E_pi x)
  have hnorm_eq : ∀ x : Fin m → ℝ, (∑ i : ι, (E_pi x i) ^ 2) = ∑ j : Fin m, (x j) ^ 2 := by
    intro x
    simp_rw [hE_apply x]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hfm_supp : ∀ x : Fin m → ℝ, R ^ 2 < (∑ j : Fin m, (x j) ^ 2) → f_m x = 0 := by
    intro x hx
    rw [← hnorm_eq x] at hx
    exact hf_supp (E_pi x) hx
  have hfm_int : (∫ x, f_m x ∂(stdNormalPi (Fin m))) = 1 := by
    calc
      (∫ x, f_m x ∂(stdNormalPi (Fin m)))
          = ∫ y, f y ∂((stdNormalPi (Fin m)).map E_pi) :=
            (integral_map hE_mp.aemeasurable hf_cont.aestronglyMeasurable).symm
      _ = ∫ y, f y ∂(stdNormalPi ι) := by rw [hE_mp.map_eq]
      _ = 1 := hf_int
  obtain ⟨Ω_T, mΩ, P_T, hPT, Z_m, W_m, hZm_meas, hWm_meas, hZm_mp, hWm_map, hl2_m⟩ :=
    stdNormalFin_relaxed_T2_coupling m hfm_cont hfm_nn hR hfm_supp hfm_int
  let Z : Ω_T → (ι → ℝ) := E_pi ∘ Z_m
  let W : Ω_T → (ι → ℝ) := E_pi ∘ W_m
  have hZ_meas : Measurable Z := E_pi.measurable.comp hZm_meas
  have hW_meas : Measurable W := E_pi.measurable.comp hWm_meas
  have hZ_mp : MeasurePreserving Z P_T (stdNormalPi ι) := hE_mp.comp hZm_mp
  have hW_map : P_T.map W = (stdNormalPi ι).withDensity (fun y => ENNReal.ofReal (f y)) := by
    dsimp only [W]
    rw [← Measure.map_map E_pi.measurable hWm_meas, hWm_map]
    ext s hs
    rw [Measure.map_apply E_pi.measurable hs, withDensity_apply _ (E_pi.measurable hs),
      withDensity_apply _ hs]
    rw [← lintegral_indicator (E_pi.measurable hs), ← lintegral_indicator hs, ← hE_mp.map_eq,
      lintegral_map (f := s.indicator (fun y => ENNReal.ofReal (f y)))
        ((ENNReal.continuous_ofReal.comp hf_cont).measurable.indicator hs)
        E_pi.measurable]
    refine lintegral_congr fun x => ?_
    by_cases hx : E_pi x ∈ s <;> simp [f_m, hx]
  have hdiff_eq : ∀ ω : Ω_T,
      (∑ i : ι, (W ω i - Z ω i) ^ 2) = ∑ j : Fin m, (W_m ω j - Z_m ω j) ^ 2 := by
    intro ω
    have h1 : ∀ i : ι, W ω i - Z ω i = W_m ω (e i) - Z_m ω (e i) := fun i => by
      simp only [W, Z, Function.comp_apply, hE_apply]
    simp_rw [h1]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hent_eq : (∫ x, f_m x * Real.log (f_m x) ∂(stdNormalPi (Fin m))) =
      ∫ y, f y * Real.log (f y) ∂(stdNormalPi ι) := by
    have hflog_cont : Continuous (fun y : ι → ℝ => f y * Real.log (f y)) :=
      continuous_id_mul_log.comp hf_cont
    calc
      (∫ x, f_m x * Real.log (f_m x) ∂(stdNormalPi (Fin m)))
          = ∫ y, f y * Real.log (f y) ∂((stdNormalPi (Fin m)).map E_pi) :=
            (integral_map hE_mp.aemeasurable hflog_cont.aestronglyMeasurable).symm
      _ = ∫ y, f y * Real.log (f y) ∂(stdNormalPi ι) := by rw [hE_mp.map_eq]
  refine ⟨Ω_T, mΩ, P_T, hPT, Z, W, hZ_meas, hW_meas, hZ_mp, hW_map, ?_⟩
  simp_rw [hdiff_eq]
  rw [← hent_eq]
  exact hl2_m

end TruthMines.YangMills4DPlaquetteCorrelationLength
