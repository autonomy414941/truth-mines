module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.VacuumTrappedSurfaces.CompensatedIdentities

/-!
# Scale-critical 3D Fourier-Sobolev embeddings and vacuum `H^{3/2}(ℝ³)` metric degeneration

This module develops the functional-analytic and sharp counterexample layer for the
scale-critical 3D Einstein vacuum trapped-surface problem on `ℝ³` (`Vec3`):

1. **`L²` Plancherel Fourier transform and fractional Sobolev spaces on `ℝ³`**:
   Defines `l2Fourier3` via Mathlib's `L²` Fourier isometry `MeasureTheory.Lp.fourierTransformₗᵢ`
   and the homogeneous/inhomogeneous Sobolev predicates and norms `MemDotH12_3`, `MemH12_3`,
   `MemDotH32_3`, and `MemH32_3`.
2. **Sharp 3D endpoint Sobolev embeddings (`endpoint_sobolev_dotH12_to_L3`,
   `endpoint_sobolev_grad_dotH32_to_L3`)**:
   Proves `‖f‖_{L³(ℝ³)}³ ≤ C_Sob3 ‖f‖_{Ḣ^{1/2}(ℝ³)}³` and
   `‖∂_k h‖_{L³(ℝ³)}³ ≤ (2π)³ C_Sob3 ‖h‖_{Ḣ^{3/2}(ℝ³)}³` via the Gérard–Meyer–Oru
   frequency decomposition, Plancherel's identity, and Cavalieri's layer-cake formula.
3. **Global smooth 3D Einstein vacuum `H^{3/2}(ℝ³)` metric blow-up and inverse degeneration
   (`capacitary_vacuum_h32_unbounded_metric`, `capacitary_vacuum_h32_inverse_degeneration`)**:
   Constructs an explicit two-parameter dyadic Gaussian diffeomorphism pullback family of global
   `C^∞(ℝ³)` exact 3D vacuum initial data `(g, 0)` (`Ric(g) = 0`) with arbitrarily small
   `‖g - e‖_{H^{3/2}(ℝ³)} < ε` for which either `g(0)_{00} ≥ M` (unbounded metric blow-up) or
   `(g(0)⁻¹)_{00} ≥ M_inv` and `g(0)_{00} ≤ M_inv⁻¹` (arbitrarily severe elliptic degeneration).
   This establishes why pointwise `L^∞` metric ellipticity cannot be omitted in un-gauged
   Cartesian coordinates.
-/

@[expose] public section

noncomputable section

open Finset Filter FourierTransform MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real SchwartzMap LineDeriv

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. `L²` Plancherel Fourier transform and fractional Sobolev norms on `ℝ³` -/

/-- Complex `L²(ℝ³)` space used by the Plancherel Fourier isometry on `Vec3`. -/
abbrev L2Vec3C : Type := Lp ℂ 2 (volume : Measure Vec3)

/-- `L²`-Plancherel Fourier transform `𝓕 f` of a real-valued function `f : ℝ³ → ℝ`
(vanishing outside `L²(ℝ³)`). -/
def l2Fourier3 (f : Vec3 → ℝ) : Vec3 → ℂ :=
  open Classical in
  if hf : MemLp f 2 (volume : Measure Vec3) then
    (((𝓕 ((Complex.ofRealCLM.comp_memLp' hf).toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C) :
      Vec3 →ₘ[volume] ℂ) : Vec3 → ℂ)
  else 0

lemma l2Fourier3_eq_of_memLp {f : Vec3 → ℝ} (hf : MemLp f 2 (volume : Measure Vec3)) :
    l2Fourier3 f =
      (((𝓕 ((Complex.ofRealCLM.comp_memLp' hf).toLp (fun x : Vec3 => (f x : ℂ))) : L2Vec3C) :
        Vec3 →ₘ[volume] ℂ) : Vec3 → ℂ) := by
  simp only [l2Fourier3, hf, ↓reduceDIte]

lemma memLp_l2Fourier3 (f : Vec3 → ℝ) :
    MemLp (l2Fourier3 f) 2 (volume : Measure Vec3) := by
  by_cases hf : MemLp f 2 (volume : Measure Vec3)
  · rw [l2Fourier3_eq_of_memLp hf]
    exact Lp.memLp _
  · have h0 : l2Fourier3 f = 0 := by
      simp only [l2Fourier3, hf, ↓reduceDIte]
    rw [h0]
    exact MemLp.zero

lemma integrable_norm_sq_of_memLp2_real {f : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3)) :
    Integrable (fun x : Vec3 => (f x) ^ 2) (volume : Measure Vec3) := by
  simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_norm_pow (by norm_num)

lemma integrable_norm_sq_l2Fourier3 (f : Vec3 → ℝ) :
    Integrable (fun ξ : Vec3 => ‖l2Fourier3 f ξ‖ ^ 2) (volume : Measure Vec3) :=
  (memLp_l2Fourier3 f).integrable_norm_pow (by norm_num)

lemma norm_sq_L2Vec3C (w : L2Vec3C) :
    ‖w‖ ^ 2 = ∫ x : Vec3, ‖w x‖ ^ 2 := by
  have hintw : Integrable (fun x : Vec3 => ‖w x‖ ^ 2) volume :=
    (Lp.memLp w).integrable_norm_pow (by norm_num)
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (Lp.aestronglyMeasurable w)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast _ 2, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hintw.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

/-- Plancherel identity on `L²(ℝ³)`: `∫ ‖𝓕 f (ξ)‖² dξ = ∫ f(x)² dx`. -/
theorem integral_norm_sq_l2Fourier3 {f : Vec3 → ℝ}
    (hf : MemLp f 2 (volume : Measure Vec3)) :
    (∫ ξ : Vec3, ‖l2Fourier3 f ξ‖ ^ 2) = ∫ x : Vec3, (f x) ^ 2 := by
  rw [l2Fourier3_eq_of_memLp hf]
  let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hf
  obtain ⟨u, hu⟩ : ∃ u : L2Vec3C, u = hfC.toLp (fun x : Vec3 => (f x : ℂ)) := ⟨_, rfl⟩
  rw [← hu]
  have hnorm : ‖(𝓕 u : L2Vec3C)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [Lp.norm_fourier_eq]
  rw [← norm_sq_L2Vec3C (𝓕 u), hnorm, norm_sq_L2Vec3C u, hu]
  refine integral_congr_ae ?_
  filter_upwards [hfC.coeFn_toLp] with x hx
  rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Homogeneous `Ḣ^{1/2}(ℝ³)` membership (`f ∈ L²(ℝ³)` with `∫ ‖ξ‖ |𝓕 f(ξ)|² dξ < ∞`). -/
def MemDotH12_3 (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Integrable (fun ξ : Vec3 => ‖ξ‖ * ‖l2Fourier3 f ξ‖ ^ 2)

/-- Squared homogeneous `Ḣ^{1/2}(ℝ³)` seminorm `∫ ‖ξ‖ |𝓕 f(ξ)|² dξ`. -/
def dotH12SeminormSq3 (f : Vec3 → ℝ) : ℝ :=
  ∫ ξ : Vec3, ‖ξ‖ * ‖l2Fourier3 f ξ‖ ^ 2

/-- Homogeneous `Ḣ^{1/2}(ℝ³)` seminorm `(∫ ‖ξ‖ |𝓕 f(ξ)|² dξ)^{1/2}`. -/
def dotH12Seminorm3 (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (dotH12SeminormSq3 f)

/-- Inhomogeneous Bessel-potential `H^{1/2}(ℝ³)` membership
(`∫ (1 + ‖ξ‖²)^{1/2} |𝓕 f(ξ)|² dξ < ∞`). -/
def MemH12_3 (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2)

/-- Squared inhomogeneous `H^{1/2}(ℝ³)` norm `∫ (1 + ‖ξ‖²)^{1/2} |𝓕 f(ξ)|² dξ`. -/
def h12NormSq3 (f : Vec3 → ℝ) : ℝ :=
  ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2

/-- Inhomogeneous `H^{1/2}(ℝ³)` norm `(∫ (1 + ‖ξ‖²)^{1/2} |𝓕 f(ξ)|² dξ)^{1/2}`. -/
def h12Norm3 (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (h12NormSq3 f)

/-- Homogeneous `Ḣ^{3/2}(ℝ³)` membership (`f ∈ L²(ℝ³)` with `∫ ‖ξ‖³ |𝓕 f(ξ)|² dξ < ∞`). -/
def MemDotH32_3 (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Integrable (fun ξ : Vec3 => ‖ξ‖ ^ 3 * ‖l2Fourier3 f ξ‖ ^ 2)

/-- Squared homogeneous `Ḣ^{3/2}(ℝ³)` seminorm `∫ ‖ξ‖³ |𝓕 f(ξ)|² dξ`. -/
def dotH32SeminormSq3 (f : Vec3 → ℝ) : ℝ :=
  ∫ ξ : Vec3, ‖ξ‖ ^ 3 * ‖l2Fourier3 f ξ‖ ^ 2

/-- Homogeneous `Ḣ^{3/2}(ℝ³)` seminorm `(∫ ‖ξ‖³ |𝓕 f(ξ)|² dξ)^{1/2}`. -/
def dotH32Seminorm3 (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (dotH32SeminormSq3 f)

/-- Inhomogeneous Bessel-potential `H^{3/2}(ℝ³)` membership
(`∫ (1 + ‖ξ‖²)^{3/2} |𝓕 f(ξ)|² dξ < ∞`). -/
def MemH32_3 (f : Vec3 → ℝ) : Prop :=
  MemLp f 2 (volume : Measure Vec3) ∧
  Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2)

/-- Squared inhomogeneous `H^{3/2}(ℝ³)` norm `∫ (1 + ‖ξ‖²)^{3/2} |𝓕 f(ξ)|² dξ`. -/
def h32NormSq3 (f : Vec3 → ℝ) : ℝ :=
  ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2

/-- Inhomogeneous `H^{3/2}(ℝ³)` norm `(∫ (1 + ‖ξ‖²)^{3/2} |𝓕 f(ξ)|² dξ)^{1/2}`. -/
def h32Norm3 (f : Vec3 → ℝ) : ℝ :=
  Real.sqrt (h32NormSq3 f)

lemma norm_le_one_add_norm_sq_rpow_half (ξ : Vec3) :
    ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by linarith)

lemma norm_cube_le_one_add_norm_sq_rpow_three_halves (ξ : Vec3) :
    ‖ξ‖ ^ 3 ≤ (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) := by
  have h1 : ‖ξ‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := norm_le_one_add_norm_sq_rpow_half ξ
  have hpow : ‖ξ‖ ^ (3 : ℕ) ≤ ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg ξ) h1 3
  calc
    ‖ξ‖ ^ 3 ≤ ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := hpow
    _ = (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num

lemma one_add_norm_sq_rpow_three_halves_le (ξ : Vec3) :
    (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) ≤ 2 * (1 + ‖ξ‖ ^ 3) := by
  have ht : 0 ≤ ‖ξ‖ := norm_nonneg ξ
  have hsq : ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (1 + ‖ξ‖ ^ 2) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hpoly : (1 + ‖ξ‖ ^ 2) ^ 3 ≤ (2 * (1 + ‖ξ‖ ^ 3)) ^ 2 := by
    nlinarith [sq_nonneg ((‖ξ‖ ^ 2 - 1)), sq_nonneg ‖ξ‖, pow_nonneg ht 3]
  have hle_sq : ((1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ)) ^ 2 ≤ (2 * (1 + ‖ξ‖ ^ 3)) ^ 2 := by
    linarith [hsq, hpoly]
  exact le_of_sq_le_sq hle_sq (by positivity)

theorem MemH12_3.memDotH12_3 {f : Vec3 → ℝ} (hf : MemH12_3 f) :
    MemDotH12_3 f := by
  refine ⟨hf.1, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun ξ : Vec3 => ‖ξ‖ * ‖l2Fourier3 f ξ‖ ^ 2) volume :=
    continuous_norm.aestronglyMeasurable.mul
      (integrable_norm_sq_l2Fourier3 f).aestronglyMeasurable
  refine hf.2.mono hmeas (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (norm_le_one_add_norm_sq_rpow_half ξ) (sq_nonneg _)

theorem dotH12Seminorm3_le_h12Norm3 {f : Vec3 → ℝ} (hf : MemH12_3 f) :
    dotH12Seminorm3 f ≤ h12Norm3 f := by
  unfold dotH12Seminorm3 h12Norm3 dotH12SeminormSq3 h12NormSq3
  apply Real.sqrt_le_sqrt
  refine integral_mono hf.memDotH12_3.2 hf.2 fun ξ => ?_
  exact mul_le_mul_of_nonneg_right (norm_le_one_add_norm_sq_rpow_half ξ) (sq_nonneg _)

theorem MemH32_3.memDotH32_3 {f : Vec3 → ℝ} (hf : MemH32_3 f) :
    MemDotH32_3 f := by
  refine ⟨hf.1, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun ξ : Vec3 => ‖ξ‖ ^ 3 * ‖l2Fourier3 f ξ‖ ^ 2) volume :=
    (continuous_norm.pow 3).aestronglyMeasurable.mul
      (integrable_norm_sq_l2Fourier3 f).aestronglyMeasurable
  refine hf.2.mono hmeas (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (norm_cube_le_one_add_norm_sq_rpow_three_halves ξ)
    (sq_nonneg _)

theorem dotH32Seminorm3_le_h32Norm3 {f : Vec3 → ℝ} (hf : MemH32_3 f) :
    dotH32Seminorm3 f ≤ h32Norm3 f := by
  unfold dotH32Seminorm3 h32Norm3 dotH32SeminormSq3 h32NormSq3
  apply Real.sqrt_le_sqrt
  refine integral_mono hf.memDotH32_3.2 hf.2 fun ξ => ?_
  exact mul_le_mul_of_nonneg_right (norm_cube_le_one_add_norm_sq_rpow_three_halves ξ)
    (sq_nonneg _)

theorem memH32_3_of_memDotH32_3 {f : Vec3 → ℝ} (hf : MemDotH32_3 f) :
    MemH32_3 f ∧
      h32NormSq3 f ≤ 2 * ((∫ x : Vec3, (f x) ^ 2) + dotH32SeminormSq3 f) := by
  have hdom_int : Integrable
      (fun ξ : Vec3 => 2 * (‖l2Fourier3 f ξ‖ ^ 2 + ‖ξ‖ ^ 3 * ‖l2Fourier3 f ξ‖ ^ 2)) :=
    ((integrable_norm_sq_l2Fourier3 f).add hf.2).const_mul 2
  have hmeas : AEStronglyMeasurable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
    have hcont : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ)) := by
      fun_prop
    exact hcont.aestronglyMeasurable.mul (integrable_norm_sq_l2Fourier3 f).aestronglyMeasurable
  have hint : Integrable
      (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2) := by
    refine hdom_int.mono hmeas (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 := one_add_norm_sq_rpow_three_halves_le ξ
    nlinarith [sq_nonneg ‖l2Fourier3 f ξ‖]
  refine ⟨⟨hf.1, hint⟩, ?_⟩
  unfold h32NormSq3 dotH32SeminormSq3
  calc
    (∫ ξ : Vec3, (1 + ‖ξ‖ ^ 2) ^ (3 / 2 : ℝ) * ‖l2Fourier3 f ξ‖ ^ 2)
        ≤ ∫ ξ : Vec3, 2 * (‖l2Fourier3 f ξ‖ ^ 2 + ‖ξ‖ ^ 3 * ‖l2Fourier3 f ξ‖ ^ 2) := by
          refine integral_mono hint hdom_int fun ξ => ?_
          have h1 := one_add_norm_sq_rpow_three_halves_le ξ
          nlinarith [sq_nonneg ‖l2Fourier3 f ξ‖]
    _ = 2 * ((∫ ξ : Vec3, ‖l2Fourier3 f ξ‖ ^ 2) +
          ∫ ξ : Vec3, ‖ξ‖ ^ 3 * ‖l2Fourier3 f ξ‖ ^ 2) := by
          rw [integral_const_mul, integral_add (integrable_norm_sq_l2Fourier3 f) hf.2]
    _ = 2 * ((∫ x : Vec3, (f x) ^ 2) +
          ∫ ξ : Vec3, ‖ξ‖ ^ 3 * ‖l2Fourier3 f ξ‖ ^ 2) := by
          rw [integral_norm_sq_l2Fourier3 hf.1]

/-! ### 2. Sharp 3D endpoint Sobolev embedding `Ḣ^{1/2}(ℝ³) ↪ L³(ℝ³)` -/

/-- Explicit 3D endpoint Sobolev constant `24 √((8/3) |B_1|)` on `ℝ³`. -/
def sobolevEndpointConst3 : ℝ :=
  24 * Real.sqrt ((8 / 3 : ℝ) * (volume (Metric.ball (0 : Vec3) 1)).toReal)

lemma sobolevEndpointConst3_pos : 0 < sobolevEndpointConst3 := by
  unfold sobolevEndpointConst3
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Vec3) 1) :=
    Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one
  have htop : volume (Metric.ball (0 : Vec3) 1) < ⊤ :=
    measure_ball_lt_top
  have hreal : 0 < (volume (Metric.ball (0 : Vec3) 1)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt htop)
  positivity

/-- On `L¹(ℝ³) ∩ L²(ℝ³)`, the `L²`-Plancherel inverse Fourier transform agrees almost
everywhere with the classical inverse Fourier integral `𝓕⁻ F`. -/
lemma ae_fourierInv_toLp_eq3 (F : Vec3 → ℂ) (hF1 : Integrable F)
    (hF2 : MemLp F 2 (volume : Measure Vec3)) :
    ∀ᵐ x ∂(volume : Measure Vec3),
      (𝓕⁻ (hF2.toLp F) : L2Vec3C) x = 𝓕⁻ F x := by
  have hF_lp1 : MemLp F 1 (volume : Measure Vec3) := memLp_one_iff_integrable.mpr hF1
  have hcont : Continuous (𝓕⁻ F) := by
    rw [← Real.Lp.fourierTransformInv_toLp hF_lp1]
    exact (Real.Lp.fourierTransformInv hF_lp1.toLp).continuous
  have hloc1 : LocallyIntegrable (𝓕⁻ (hF2.toLp F) : L2Vec3C) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have hloc2 : LocallyIntegrable (𝓕⁻ F) volume := hcont.locallyIntegrable
  have hzero : ∀ᵐ x ∂(volume : Measure Vec3),
      ((𝓕⁻ (hF2.toLp F) : L2Vec3C) - 𝓕⁻ F) x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc1.sub hloc2)
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    let φ : 𝓢(Vec3, ℂ) := hg₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smooth)
    have hφ_eq : ∀ x : Vec3, φ x = (g x : ℂ) := fun _ => rfl
    have h1 : ∫ x : Vec3, g x • ((𝓕⁻ (hF2.toLp F) : L2Vec3C) x) =
        ∫ ξ : Vec3, (𝓕⁻ φ) ξ * F ξ := by
      have h1a : ∫ x : Vec3, g x • ((𝓕⁻ (hF2.toLp F) : L2Vec3C) x) =
          ∫ x : Vec3, (φ x) • ((𝓕⁻ (hF2.toLp F) : L2Vec3C) x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hφ_eq x, Complex.real_smul, ← smul_eq_mul]
      have h1b : ∫ x : Vec3, (φ x) • ((𝓕⁻ (hF2.toLp F) : L2Vec3C) x) =
          ((hF2.toLp F : L2Vec3C) : 𝓢'(Vec3, ℂ)) (𝓕⁻ φ) := by
        rw [← Lp.toTemperedDistribution_apply, ← Lp.fourierInv_toTemperedDistribution_eq]
        rfl
      rw [h1a, h1b, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hF2.coeFn_toLp] with ξ hξ
      rw [hξ, smul_eq_mul]
    have h2 : ∫ x : Vec3, g x • 𝓕⁻ F x = ∫ ξ : Vec3, (𝓕⁻ φ) ξ * F ξ := by
      have hL_cont : Continuous fun p : Vec3 × Vec3 => ((-innerₗ Vec3) p.1) p.2 :=
        continuous_inner.neg
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (e := Real.fourierChar) (μ := (volume : Measure Vec3)) (ν := (volume : Measure Vec3))
        (L := -innerₗ Vec3) Real.continuous_fourierChar hL_cont hF1 φ.integrable
      have hinv_char : ∀ (h : Vec3 → ℂ) (y : Vec3),
          VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Vec3) h y = 𝓕⁻ h y := by
        intro h y
        simp [VectorFourier.fourierIntegral, Real.fourierInv_eq]
      have hfl : (-innerₗ Vec3).flip = -innerₗ Vec3 := by
        ext u v
        simp [real_inner_comm]
      have h2a : ∫ x : Vec3, g x • 𝓕⁻ F x =
          ∫ x : Vec3, VectorFourier.fourierIntegral Real.fourierChar volume
            (-innerₗ Vec3) F x • (φ x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        simp [hinv_char F x, hφ_eq x, Complex.real_smul, smul_eq_mul, mul_comm]
      rw [h2a, hflip]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hfl, hinv_char (φ : Vec3 → ℂ) ξ, ← SchwartzMap.fourierInv_coe,
        smul_eq_mul, mul_comm]
    have hsub : (fun x : Vec3 => g x • ((𝓕⁻ (hF2.toLp F) : L2Vec3C) - 𝓕⁻ F) x) =
        fun x => g x • ((𝓕⁻ (hF2.toLp F) : L2Vec3C) x) - g x • 𝓕⁻ F x := by
      ext x
      simp [Pi.sub_apply, smul_sub]
    have hint1 : Integrable (fun x : Vec3 => g x • ((𝓕⁻ (hF2.toLp F) : L2Vec3C) x)) :=
      hloc1.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    have hint2 : Integrable (fun x : Vec3 => g x • 𝓕⁻ F x) :=
      hloc2.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    rw [hsub, integral_sub hint1 hint2, h1, h2, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

lemma lintegral_inv_norm_ball3_le {R : ℝ} (hR : 0 < R) :
    ∫⁻ ξ in Metric.ball (0 : Vec3) R, ENNReal.ofReal (‖ξ‖⁻¹) ≤
      ENNReal.ofReal ((8 / 3 : ℝ) * (volume (Metric.ball (0 : Vec3) 1)).toReal * R ^ 2) := by
  classical
  rw [← lintegral_indicator measurableSet_ball]
  let term : ℕ → Vec3 → ℝ≥0∞ := fun k =>
    (Metric.ball (0 : Vec3) ((1 / 2 : ℝ) ^ k * R)).indicator
      (fun _ => ENNReal.ofReal ((2 : ℝ) ^ (k + 1) * R⁻¹))
  have hae_nz : ∀ᵐ ξ : Vec3 ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hset : {ξ : Vec3 | ¬ ξ ≠ 0} = ({0} : Set Vec3) := by
      ext ξ; simp
    rw [hset]
    exact measure_singleton (0 : Vec3)
  have hdom : ∀ᵐ ξ : Vec3 ∂volume,
      (Metric.ball (0 : Vec3) R).indicator (fun ξ => ENNReal.ofReal (‖ξ‖⁻¹)) ξ ≤
        ∑' k : ℕ, term k ξ := by
    filter_upwards [hae_nz] with ξ hξ_nz
    by_cases hξ_ball : ξ ∈ Metric.ball (0 : Vec3) R
    · rw [Set.indicator_of_mem hξ_ball]
      have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_nz
      have hnorm_lt : ‖ξ‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hξ_ball
      have hquot_pos : 0 < ‖ξ‖ / R := div_pos hnorm_pos hR
      have hquot_lt : ‖ξ‖ / R < 1 := (div_lt_one hR).mpr hnorm_lt
      have hex : ∃ n : ℕ, ((1 / 2 : ℝ) ^ n) ≤ ‖ξ‖ / R := by
        have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hquot_pos)).exists
        exact ⟨n, le_of_lt hn⟩
      let n : ℕ := Nat.find hex
      have hn_spec : (1 / 2 : ℝ) ^ n ≤ ‖ξ‖ / R := Nat.find_spec hex
      have hn_ne : n ≠ 0 := by
        intro h0
        have : (1 : ℝ) ≤ ‖ξ‖ / R := by simpa [h0] using hn_spec
        linarith
      let m : ℕ := n - 1
      have hm_succ : m + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn_ne)
      have hm_lt : m < n := by omega
      have hm_not : ¬ ((1 / 2 : ℝ) ^ m ≤ ‖ξ‖ / R) := Nat.find_min hex hm_lt
      push Not at hm_not
      have hξ_subball : ξ ∈ Metric.ball (0 : Vec3) ((1 / 2 : ℝ) ^ m * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (div_lt_iff₀ hR).mp hm_not
      have hinv_le : ‖ξ‖⁻¹ ≤ (2 : ℝ) ^ (m + 1) * R⁻¹ := by
        have h1 : (1 / 2 : ℝ) ^ (m + 1) * R ≤ ‖ξ‖ := by
          rw [hm_succ]
          exact (le_div_iff₀ hR).mp hn_spec
        have hpos_lhs : 0 < (1 / 2 : ℝ) ^ (m + 1) * R := by positivity
        have h2 : ‖ξ‖⁻¹ ≤ ((1 / 2 : ℝ) ^ (m + 1) * R)⁻¹ :=
          inv_anti₀ hpos_lhs h1
        have h3 : ((1 / 2 : ℝ) ^ (m + 1) * R)⁻¹ = (2 : ℝ) ^ (m + 1) * R⁻¹ := by
          rw [mul_inv, one_div, inv_pow, inv_inv]
        linarith
      calc
        ENNReal.ofReal (‖ξ‖⁻¹) ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * R⁻¹) :=
          ENNReal.ofReal_le_ofReal hinv_le
        _ = term m ξ := by
          dsimp only [term]
          rw [Set.indicator_of_mem hξ_subball]
        _ ≤ ∑' k : ℕ, term k ξ := ENNReal.le_tsum (f := fun k => term k ξ) m
    · rw [Set.indicator_of_notMem hξ_ball]
      exact bot_le
  have hmeas_term : ∀ k : ℕ, AEMeasurable (term k) volume := fun k =>
    (measurable_const.indicator (measurableSet_ball : MeasurableSet (Metric.ball (0 : Vec3) _))).aemeasurable
  let B1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hB1_nonneg : 0 ≤ B1 := ENNReal.toReal_nonneg
  have hvol1 : volume (Metric.ball (0 : Vec3) 1) = ENNReal.ofReal B1 :=
    (ENNReal.ofReal_toReal (ne_of_lt measure_ball_lt_top)).symm
  have hfinrank : Module.finrank ℝ Vec3 = 3 := by
    simp [Vec3]
  have hterm_int : ∀ k : ℕ,
      ∫⁻ ξ : Vec3, term k ξ =
        ENNReal.ofReal ((2 * B1 * R ^ 2) * ((1 / 4 : ℝ) ^ k)) := by
    intro k
    dsimp only [term]
    rw [lintegral_indicator (measurableSet_ball : MeasurableSet (Metric.ball (0 : Vec3) _)),
      setLIntegral_const,
      Measure.addHaar_ball volume (0 : Vec3) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k * R),
      hfinrank, hvol1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : ((1 / 2 : ℝ) ^ k) ^ 3 * (2 : ℝ) ^ (k + 1) = 2 * (1 / 4 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ (1 / 2 : ℝ) k, pow_succ (2 : ℝ) (k + 1), pow_succ (1 / 4 : ℝ) k]
        linarith
    have hR_ne : R ≠ 0 := ne_of_gt hR
    calc
      (2 : ℝ) ^ (k + 1) * R⁻¹ * ((((1 / 2 : ℝ) ^ k * R) ^ 3) * B1)
          = B1 * (R ^ 3 * R⁻¹) * (((1 / 2 : ℝ) ^ k) ^ 3 * (2 : ℝ) ^ (k + 1)) := by ring
      _ = B1 * R ^ 2 * (2 * (1 / 4 : ℝ) ^ k) := by
          rw [hpow]
          field_simp [hR_ne]
      _ = (2 * B1 * R ^ 2) * (1 / 4 : ℝ) ^ k := by ring
  calc
    ∫⁻ ξ : Vec3, (Metric.ball (0 : Vec3) R).indicator (fun ξ => ENNReal.ofReal (‖ξ‖⁻¹)) ξ
        ≤ ∫⁻ ξ : Vec3, ∑' k : ℕ, term k ξ := lintegral_mono_ae hdom
    _ = ∑' k : ℕ, ∫⁻ ξ : Vec3, term k ξ := lintegral_tsum hmeas_term
    _ = ∑' k : ℕ, ENNReal.ofReal ((2 * B1 * R ^ 2) * ((1 / 4 : ℝ) ^ k)) := by
          simp_rw [hterm_int]
    _ = ENNReal.ofReal (∑' k : ℕ, (2 * B1 * R ^ 2) * ((1 / 4 : ℝ) ^ k)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    _ = ENNReal.ofReal ((8 / 3 : ℝ) * B1 * R ^ 2) := by
          congr 1
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring

lemma integrable_low_freq_ball3 {f : Vec3 → ℝ} (hf : MemDotH12_3 f) {R : ℝ} (hR : 0 < R)
    (hS : 0 < dotH12Seminorm3 f) :
    let Flow : Vec3 → ℂ := (Metric.ball (0 : Vec3) R).indicator (l2Fourier3 f)
    Integrable Flow ∧
      ∫ ξ : Vec3, ‖Flow ξ‖ ≤
        Real.sqrt ((8 / 3 : ℝ) * (volume (Metric.ball (0 : Vec3) 1)).toReal) *
          R * dotH12Seminorm3 f := by
  intro Flow
  let B1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  let C1 : ℝ := (8 / 3 : ℝ) * B1
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one))
      (ne_of_lt measure_ball_lt_top)
  have hC1_pos : 0 < C1 := by positivity
  let S : ℝ := dotH12Seminorm3 f
  let A : ℝ := Real.sqrt C1 * R / S
  have hA_pos : 0 < A := by positivity
  have hinv_int : Integrable
      ((Metric.ball (0 : Vec3) R).indicator (fun ξ : Vec3 => ‖ξ‖⁻¹)) volume := by
    have hmeas : AEStronglyMeasurable
        ((Metric.ball (0 : Vec3) R).indicator (fun ξ : Vec3 => ‖ξ‖⁻¹)) volume :=
      (continuous_norm.measurable.inv.indicator
        (measurableSet_ball : MeasurableSet (Metric.ball (0 : Vec3) R))).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ => by
      by_cases h : ξ ∈ Metric.ball (0 : Vec3) R
      · simp [h]
      · simp [h])]
    have hcongr : (fun ξ : Vec3 =>
        ENNReal.ofReal ((Metric.ball (0 : Vec3) R).indicator (fun ξ => ‖ξ‖⁻¹) ξ)) =
        (Metric.ball (0 : Vec3) R).indicator (fun ξ => ENNReal.ofReal (‖ξ‖⁻¹)) := by
      ext ξ
      by_cases h : ξ ∈ Metric.ball (0 : Vec3) R <;> simp [h]
    rw [hcongr, lintegral_indicator measurableSet_ball]
    exact lt_of_le_of_lt (lintegral_inv_norm_ball3_le hR) ENNReal.ofReal_lt_top
  have hinv_bound : ∫ ξ : Vec3, (Metric.ball (0 : Vec3) R).indicator (fun ξ => ‖ξ‖⁻¹) ξ ≤
      C1 * R ^ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ξ => Set.indicator_nonneg (fun _ _ => by positivity) ξ)
      hinv_int.aestronglyMeasurable]
    have hcongr : (fun ξ : Vec3 =>
        ENNReal.ofReal ((Metric.ball (0 : Vec3) R).indicator (fun ξ => ‖ξ‖⁻¹) ξ)) =
        (Metric.ball (0 : Vec3) R).indicator (fun ξ => ENNReal.ofReal (‖ξ‖⁻¹)) := by
      ext ξ
      by_cases h : ξ ∈ Metric.ball (0 : Vec3) R <;> simp [h]
    rw [hcongr, lintegral_indicator measurableSet_ball]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_inv_norm_ball3_le hR)
  let dom : Vec3 → ℝ := fun ξ =>
    (2 * A)⁻¹ * (Metric.ball (0 : Vec3) R).indicator (fun y => ‖y‖⁻¹) ξ +
      (A / 2) * (‖ξ‖ * ‖l2Fourier3 f ξ‖ ^ 2)
  have hdom_int : Integrable dom :=
    (hinv_int.const_mul (2 * A)⁻¹).add (hf.2.const_mul (A / 2))
  have hae_nz : ∀ᵐ ξ : Vec3 ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hset : {ξ : Vec3 | ¬ ξ ≠ 0} = ({0} : Set Vec3) := by
      ext ξ; simp
    rw [hset]
    exact measure_singleton (0 : Vec3)
  have hpw_ae : ∀ᵐ ξ : Vec3 ∂volume, ‖Flow ξ‖ ≤ dom ξ := by
    filter_upwards [hae_nz] with ξ hξ_nz
    dsimp only [Flow, dom]
    by_cases hξ : ξ ∈ Metric.ball (0 : Vec3) R
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
      have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_nz
      have hprod_pos : 0 < A * ‖ξ‖ := mul_pos hA_pos hnorm_pos
      have hsq : 0 ≤ (1 - A * ‖ξ‖ * ‖l2Fourier3 f ξ‖) ^ 2 := sq_nonneg _
      have hdiv : 2 * A * ‖ξ‖ * ‖l2Fourier3 f ξ‖ ≤
          1 + (A * ‖ξ‖) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 := by nlinarith
      have hpos2 : 0 < 2 * A * ‖ξ‖ := by positivity
      rw [← mul_le_mul_iff_right₀ hpos2]
      calc
        (2 * A * ‖ξ‖) * ‖l2Fourier3 f ξ‖ = 2 * A * ‖ξ‖ * ‖l2Fourier3 f ξ‖ := by ring
        _ ≤ 1 + (A * ‖ξ‖) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2 := hdiv
        _ = (2 * A * ‖ξ‖) * ((2 * A)⁻¹ * ‖ξ‖⁻¹ + (A / 2) * (‖ξ‖ * ‖l2Fourier3 f ξ‖ ^ 2)) := by
          field_simp [ne_of_gt hA_pos, ne_of_gt hnorm_pos]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, norm_zero]
      positivity
  have hFlow_meas : AEStronglyMeasurable Flow volume :=
    (memLp_l2Fourier3 f).aestronglyMeasurable.indicator
      (measurableSet_ball : MeasurableSet (Metric.ball (0 : Vec3) R))
  have hFlow_int : Integrable Flow := hdom_int.mono' hFlow_meas hpw_ae
  refine ⟨hFlow_int, ?_⟩
  have hS_sq : S ^ 2 = dotH12SeminormSq3 f := by
    dsimp only [S, dotH12Seminorm3]
    exact Real.sq_sqrt (integral_nonneg fun ξ => by positivity)
  calc
    ∫ ξ : Vec3, ‖Flow ξ‖ ≤ ∫ ξ : Vec3, dom ξ :=
      integral_mono_ae hFlow_int.norm hdom_int hpw_ae
    _ = (2 * A)⁻¹ * (∫ ξ : Vec3, (Metric.ball (0 : Vec3) R).indicator (fun y => ‖y‖⁻¹) ξ) +
          (A / 2) * dotH12SeminormSq3 f := by
      dsimp only [dom, dotH12SeminormSq3]
      rw [integral_add (hinv_int.const_mul _) (hf.2.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ (2 * A)⁻¹ * (C1 * R ^ 2) + (A / 2) * S ^ 2 := by
      rw [← hS_sq]
      gcongr
    _ = Real.sqrt C1 * R * S := by
      dsimp only [A]
      have hsqrt_ne : Real.sqrt C1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC1_pos)
      have hR_ne : R ≠ 0 := ne_of_gt hR
      have hS_ne : S ≠ 0 := ne_of_gt hS
      have hsqC : (Real.sqrt C1) ^ 2 = C1 := Real.sq_sqrt (le_of_lt hC1_pos)
      field_simp [hsqrt_ne, hR_ne, hS_ne]
      nlinarith [hsqC]

/-- **Sharp 3D endpoint Sobolev embedding `Ḣ^{1/2}(ℝ³) ↪ L³(ℝ³)`**:
Every `f ∈ Ḣ^{1/2}(ℝ³)` belongs to `L³(ℝ³)` with
`∫ |f(x)|³ dx ≤ sobolevEndpointConst3 * ‖f‖_{Ḣ^{1/2}(ℝ³)}³`. -/
theorem endpoint_sobolev_dotH12_to_L3 {f : Vec3 → ℝ} (hf : MemDotH12_3 f) :
    MemLp f 3 (volume : Measure Vec3) ∧
      (∫ x : Vec3, |f x| ^ 3) ≤ sobolevEndpointConst3 * (dotH12Seminorm3 f) ^ 3 := by
  let B1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  let C1 : ℝ := (8 / 3 : ℝ) * B1
  have hB1_pos : 0 < B1 :=
    ENNReal.toReal_pos (ne_of_gt (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one))
      (ne_of_lt measure_ball_lt_top)
  have hC1_pos : 0 < C1 := by positivity
  let S : ℝ := dotH12Seminorm3 f
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hS_nonneg with hS_zero | hS_pos
  · have hSq_nonneg : 0 ≤ dotH12SeminormSq3 f :=
      integral_nonneg fun ξ => by positivity
    have hSq_zero : dotH12SeminormSq3 f = 0 := by
      have : Real.sqrt (dotH12SeminormSq3 f) = 0 := hS_zero.symm
      exact le_antisymm (Real.sqrt_eq_zero'.mp this) hSq_nonneg
    have hae_prod_zero : ∀ᵐ ξ : Vec3 ∂volume, ‖ξ‖ * ‖l2Fourier3 f ξ‖ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ξ => by positivity) hf.2).mp hSq_zero
    have hae_nz : ∀ᵐ ξ : Vec3 ∂volume, ξ ≠ 0 := by
      rw [ae_iff]
      have hset : {ξ : Vec3 | ¬ ξ ≠ 0} = ({0} : Set Vec3) := by ext ξ; simp
      rw [hset]
      exact measure_singleton (0 : Vec3)
    have hae_four_zero : ∀ᵐ ξ : Vec3 ∂volume, ‖l2Fourier3 f ξ‖ ^ 2 = 0 := by
      filter_upwards [hae_prod_zero, hae_nz] with ξ h0 hnz
      rcases mul_eq_zero.mp h0 with hn | hsq
      · exact absurd (norm_eq_zero.mp hn) hnz
      · exact hsq
    have hf_l2_zero : ∫ x : Vec3, (f x) ^ 2 = 0 := by
      rw [← integral_norm_sq_l2Fourier3 hf.1]
      exact integral_eq_zero_of_ae hae_four_zero
    have hae_f_zero : ∀ᵐ x : Vec3 ∂volume, f x = 0 := by
      have hsq0 := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x => sq_nonneg (f x))
        (integrable_norm_sq_of_memLp2_real hf.1)).mp hf_l2_zero
      filter_upwards [hsq0] with x hx
      exact sq_eq_zero_iff.mp hx
    have hmem3 : MemLp f 3 (volume : Measure Vec3) :=
      MemLp.ae_eq (Filter.EventuallyEq.symm hae_f_zero) MemLp.zero
    have hint3_zero : ∫ x : Vec3, |f x| ^ 3 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_f_zero] with x hx
      simp [hx]
    refine ⟨hmem3, ?_⟩
    rw [hint3_zero]
    exact mul_nonneg (le_of_lt sobolevEndpointConst3_pos)
      (pow_nonneg (Real.sqrt_nonneg _) 3)
  · let α : ℝ := (2 * Real.sqrt C1 * S)⁻¹
    have hα_pos : 0 < α := by positivity
    -- For every λ > 0, split l2Fourier3 f at R = α * λ
    have hlevel_le : ∀ lam : ℝ, 0 < lam →
        volume {x : Vec3 | lam < |f x|} * ENNReal.ofReal (3 * lam ^ 2) ≤
          12 * ∫⁻ ξ : Vec3,
            (Metric.ball (0 : Vec3) (α * lam))ᶜ.indicator
              (fun y => ENNReal.ofReal (‖l2Fourier3 f y‖ ^ 2)) ξ := by
      intro lam hlam
      let R : ℝ := α * lam
      have hR_pos : 0 < R := mul_pos hα_pos hlam
      have hmball : MeasurableSet (Metric.ball (0 : Vec3) R) := measurableSet_ball
      let Flow : Vec3 → ℂ := (Metric.ball (0 : Vec3) R).indicator (l2Fourier3 f)
      let Fhigh : Vec3 → ℂ := (Metric.ball (0 : Vec3) R)ᶜ.indicator (l2Fourier3 f)
      obtain ⟨hFlow1, hFlow_L1_le⟩ := integrable_low_freq_ball3 hf hR_pos hS_pos
      have hFlow_le_half : ∫ ξ : Vec3, ‖Flow ξ‖ ≤ lam / 2 := by
        have heq : Real.sqrt C1 * R * S = lam / 2 := by
          dsimp only [R, α]
          have hsqrt_ne : Real.sqrt C1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC1_pos)
          have hS_ne : S ≠ 0 := ne_of_gt hS_pos
          field_simp [hsqrt_ne, hS_ne]
        linarith
      have hFlow2 : MemLp Flow 2 (volume : Measure Vec3) :=
        MemLp.indicator hmball.nullMeasurableSet (memLp_l2Fourier3 f)
      have hFhigh2 : MemLp Fhigh 2 (volume : Measure Vec3) :=
        MemLp.indicator hmball.compl.nullMeasurableSet (memLp_l2Fourier3 f)
      let hfC : MemLp (fun x : Vec3 => (f x : ℂ)) 2 (volume : Measure Vec3) :=
        Complex.ofRealCLM.comp_memLp' hf.1
      obtain ⟨u, hu⟩ : ∃ u : L2Vec3C, u = hfC.toLp (fun x : Vec3 => (f x : ℂ)) := ⟨_, rfl⟩
      have hsum_lp : hFlow2.toLp Flow + hFhigh2.toLp Fhigh = (𝓕 u : L2Vec3C) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (hFlow2.toLp Flow) (hFhigh2.toLp Fhigh),
          hFlow2.coeFn_toLp, hFhigh2.coeFn_toLp] with ξ hadd hlo hhi
        rw [hadd, Pi.add_apply, hlo, hhi]
        dsimp only [Flow, Fhigh]
        rw [l2Fourier3_eq_of_memLp hf.1, ← hu]
        by_cases h : ξ ∈ Metric.ball (0 : Vec3) R <;> simp [h]
      have hinv_sum : u = 𝓕⁻ (hFlow2.toLp Flow) + 𝓕⁻ (hFhigh2.toLp Fhigh) := by
        calc
          u = 𝓕⁻ (𝓕 u : L2Vec3C) := (fourierInv_fourier_eq u).symm
          _ = 𝓕⁻ (hFlow2.toLp Flow + hFhigh2.toLp Fhigh) := by rw [← hsum_lp]
          _ = 𝓕⁻ (hFlow2.toLp Flow) + 𝓕⁻ (hFhigh2.toLp Fhigh) :=
            (Lp.fourierTransformₗᵢ Vec3 ℂ).symm.map_add _ _
      obtain ⟨ghigh, hghigh⟩ : ∃ ghigh : L2Vec3C, ghigh = 𝓕⁻ (hFhigh2.toLp Fhigh) := ⟨_, rfl⟩
      have hae_decomp : ∀ᵐ x : Vec3 ∂volume,
          (f x : ℂ) = 𝓕⁻ Flow x + ghigh x := by
        have hu_eq : (u : Vec3 → ℂ) =ᵐ[volume]
            ((𝓕⁻ (hFlow2.toLp Flow) + ghigh : L2Vec3C) : Vec3 → ℂ) := by
          rw [hghigh, ← hinv_sum]
        filter_upwards [hu ▸ hfC.coeFn_toLp, hu_eq,
          Lp.coeFn_add (𝓕⁻ (hFlow2.toLp Flow)) ghigh,
          ae_fourierInv_toLp_eq3 Flow hFlow1 hFlow2] with x hfx hux hadd hinv_lo
        rw [← hfx, hux, hadd, Pi.add_apply, hinv_lo]
      have hlow_pw : ∀ x : Vec3, ‖𝓕⁻ Flow x‖ ≤ lam / 2 := by
        intro x
        have hinv_eq : 𝓕⁻ Flow x =
            VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Vec3) Flow x := by
          simp [VectorFourier.fourierIntegral, Real.fourierInv_eq]
        rw [hinv_eq]
        calc
          ‖VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ Vec3) Flow x‖
              ≤ ∫ ξ : Vec3, ‖Flow ξ‖ :=
                VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
          _ ≤ lam / 2 := hFlow_le_half
      have hmeas_sub :
          volume {x : Vec3 | lam < |f x|} ≤
            volume {x : Vec3 | lam / 2 < ‖ghigh x‖} := by
        have hae_imp : ∀ᵐ x : Vec3 ∂volume,
            x ∈ {y : Vec3 | lam < |f y|} → x ∈ {y : Vec3 | lam / 2 < ‖ghigh y‖} := by
          filter_upwards [hae_decomp] with x hx hlt
          change lam < |f x| at hlt
          have htri : |f x| ≤ ‖𝓕⁻ Flow x‖ + ‖ghigh x‖ := by
            have : ‖(f x : ℂ)‖ ≤ ‖𝓕⁻ Flow x‖ + ‖ghigh x‖ := by
              rw [hx]
              exact norm_add_le _ _
            simpa [Complex.norm_real, Real.norm_eq_abs] using this
          linarith [hlow_pw x]
        exact measure_mono_ae hae_imp
      have hcheb :
          ENNReal.ofReal ((lam / 2) ^ 2) * volume {x : Vec3 | lam / 2 < ‖ghigh x‖} ≤
            ∫⁻ x : Vec3, ENNReal.ofReal (‖ghigh x‖ ^ 2) := by
        have hsub_le : {x : Vec3 | lam / 2 < ‖ghigh x‖} ⊆
            {x : Vec3 | ENNReal.ofReal ((lam / 2) ^ 2) ≤ ENNReal.ofReal (‖ghigh x‖ ^ 2)} := by
          intro x hx
          change lam / 2 < ‖ghigh x‖ at hx
          change ENNReal.ofReal ((lam / 2) ^ 2) ≤ ENNReal.ofReal (‖ghigh x‖ ^ 2)
          exact ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by
            rw [abs_of_pos (by positivity), abs_of_nonneg (norm_nonneg _)]
            exact le_of_lt hx))
        have hmeas_fn : AEMeasurable (fun x : Vec3 => ENNReal.ofReal (‖ghigh x‖ ^ 2)) volume :=
          ((Lp.aestronglyMeasurable ghigh).norm.pow 2).aemeasurable.ennreal_ofReal
        have hmono_m : ENNReal.ofReal ((lam / 2) ^ 2) * volume {x : Vec3 | lam / 2 < ‖ghigh x‖} ≤
            ENNReal.ofReal ((lam / 2) ^ 2) *
              volume {x : Vec3 | ENNReal.ofReal ((lam / 2) ^ 2) ≤ ENNReal.ofReal (‖ghigh x‖ ^ 2)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_le) bot_le
        exact hmono_m.trans (mul_meas_ge_le_lintegral₀ hmeas_fn (ENNReal.ofReal ((lam / 2) ^ 2)))
      have hplanch_high :
          ∫⁻ x : Vec3, ENNReal.ofReal (‖ghigh x‖ ^ 2) =
            ∫⁻ ξ : Vec3,
              (Metric.ball (0 : Vec3) R)ᶜ.indicator
                (fun y => ENNReal.ofReal (‖l2Fourier3 f y‖ ^ 2)) ξ := by
        have hnorm_eq : ‖ghigh‖ ^ 2 = ‖hFhigh2.toLp Fhigh‖ ^ 2 := by
          rw [hghigh]
          exact congrArg (· ^ 2) ((Lp.fourierTransformₗᵢ Vec3 ℂ).symm.norm_map _)
        have hl2_to_lint : ∀ (w : L2Vec3C),
            ∫⁻ x : Vec3, ENNReal.ofReal (‖w x‖ ^ 2) = ENNReal.ofReal (‖w‖ ^ 2) := by
          intro w
          have hintw : Integrable (fun x : Vec3 => ‖w x‖ ^ 2) volume :=
            (Lp.memLp w).integrable_norm_pow (by norm_num)
          rw [norm_sq_L2Vec3C w,
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
              hintw.aestronglyMeasurable,
            ENNReal.ofReal_toReal]
          have hfin : HasFiniteIntegral (fun x : Vec3 => ‖w x‖ ^ 2) volume := hintw.2
          rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at hfin
          exact ne_of_lt hfin
        rw [hl2_to_lint ghigh, hnorm_eq, ← hl2_to_lint (hFhigh2.toLp Fhigh)]
        refine lintegral_congr_ae ?_
        filter_upwards [hFhigh2.coeFn_toLp] with ξ hξ
        rw [hξ]
        dsimp only [Fhigh]
        by_cases h : ξ ∈ (Metric.ball (0 : Vec3) R)ᶜ <;> simp [h]
      have h12_split : ENNReal.ofReal (3 * lam ^ 2) =
          12 * ENNReal.ofReal ((lam / 2) ^ 2) := by
        have h12_eq : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
        rw [h12_eq, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
      calc
        volume {x : Vec3 | lam < |f x|} * ENNReal.ofReal (3 * lam ^ 2)
            ≤ volume {x : Vec3 | lam / 2 < ‖ghigh x‖} *
                (12 * ENNReal.ofReal ((lam / 2) ^ 2)) := by
              rw [h12_split]
              gcongr
        _ = 12 * (ENNReal.ofReal ((lam / 2) ^ 2) *
              volume {x : Vec3 | lam / 2 < ‖ghigh x‖}) := by
              ac_rfl
        _ ≤ 12 * ∫⁻ x : Vec3, ENNReal.ofReal (‖ghigh x‖ ^ 2) := by
              gcongr
        _ = 12 * ∫⁻ ξ : Vec3,
              (Metric.ball (0 : Vec3) R)ᶜ.indicator
                (fun y => ENNReal.ofReal (‖l2Fourier3 f y‖ ^ 2)) ξ := by
              rw [hplanch_high]
    -- Layercake on |f x|^3 and Tonelli swap on (0, ∞) × Vec3
    have hlayer :
        ∫⁻ x : Vec3, ENNReal.ofReal (|f x| ^ 3) =
          ∫⁻ lam in Ioi (0 : ℝ),
            volume {x : Vec3 | lam < |f x|} * ENNReal.ofReal (3 * lam ^ 2) := by
      have hcomp := lintegral_comp_eq_lintegral_meas_lt_mul (μ := (volume : Measure Vec3))
        (f := fun x : Vec3 => |f x|) (g := fun t : ℝ => 3 * t ^ 2)
        (Eventually.of_forall fun x => abs_nonneg _)
        hf.1.aestronglyMeasurable.norm.aemeasurable
        (fun t _ => (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 t)
        (Eventually.of_forall fun t => by positivity)
      have hint_cube : ∀ u : ℝ, 0 ≤ u → (∫ t : ℝ in (0 : ℝ)..u, 3 * t ^ 2) = u ^ 3 := by
        intro u _
        have : (∫ t : ℝ in (0 : ℝ)..u, t ^ 2) = (u ^ (2 + 1) - (0 : ℝ) ^ (2 + 1)) / ((2 : ℝ) + 1) :=
          integral_pow 2
        rw [intervalIntegral.integral_const_mul, this]
        ring
      simpa only [Real.norm_eq_abs] using
        (lintegral_congr fun x => by rw [hint_cube |f x| (abs_nonneg _)]).trans hcomp
    let K : ℝ → Vec3 → ℝ≥0∞ := fun lam ξ =>
      (Metric.ball (0 : Vec3) (α * lam))ᶜ.indicator
        (fun y => ENNReal.ofReal (‖l2Fourier3 f y‖ ^ 2)) ξ
    have hK_meas : AEMeasurable (Function.uncurry K)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Vec3)) := by
      have hset : MeasurableSet {p : ℝ × Vec3 | α * p.1 ≤ ‖p.2‖} :=
        measurableSet_le (measurable_const.mul measurable_fst) (continuous_norm.measurable.comp measurable_snd)
      have hfn : AEMeasurable (fun p : ℝ × Vec3 => ENNReal.ofReal (‖l2Fourier3 f p.2‖ ^ 2))
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Vec3)) :=
        (((memLp_l2Fourier3 f).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have heq_K : Function.uncurry K =
          {p : ℝ × Vec3 | α * p.1 ≤ ‖p.2‖}.indicator
            (fun p => ENNReal.ofReal (‖l2Fourier3 f p.2‖ ^ 2)) := by
        ext ⟨lam, ξ⟩
        dsimp only [Function.uncurry, K]
        by_cases h : α * lam ≤ ‖ξ‖
        · have hc : ξ ∈ (Metric.ball (0 : Vec3) (α * lam))ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, h]
          have hp : (lam, ξ) ∈ {p : ℝ × Vec3 | α * p.1 ≤ ‖p.2‖} := h
          rw [Set.indicator_of_mem hc, Set.indicator_of_mem hp]
        · have hc : ξ ∉ (Metric.ball (0 : Vec3) (α * lam))ᶜ := by
            simp [Metric.mem_ball, dist_zero_right, h]
          have hp : (lam, ξ) ∉ {p : ℝ × Vec3 | α * p.1 ≤ ‖p.2‖} := h
          rw [Set.indicator_of_notMem hc, Set.indicator_of_notMem hp]
      rw [heq_K]
      exact hfn.indicator hset
    have htonelli :
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ ξ : Vec3, K lam ξ) =
          ∫⁻ ξ : Vec3, ENNReal.ofReal ((‖ξ‖ / α) * ‖l2Fourier3 f ξ‖ ^ 2) := by
      rw [lintegral_lintegral_swap hK_meas]
      refine lintegral_congr fun ξ => ?_
      have hslice : (fun lam : ℝ => K lam ξ) =
          (Iic (‖ξ‖ / α)).indicator (fun _ => ENNReal.ofReal (‖l2Fourier3 f ξ‖ ^ 2)) := by
        ext lam
        dsimp only [K]
        have hiff : ξ ∈ (Metric.ball (0 : Vec3) (α * lam))ᶜ ↔ lam ≤ ‖ξ‖ / α := by
          simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
          rw [le_div_iff₀' hα_pos]
        by_cases h : lam ≤ ‖ξ‖ / α
        · have hi : lam ∈ Iic (‖ξ‖ / α) := h
          rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem hi]
        · have hi : lam ∉ Iic (‖ξ‖ / α) := h
          rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem hi]
      rw [hslice, lintegral_indicator measurableSet_Iic, setLIntegral_const,
        Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero,
        mul_comm, ← ENNReal.ofReal_mul (div_nonneg (norm_nonneg ξ) (le_of_lt hα_pos))]
    have hS_sq : S ^ 2 = dotH12SeminormSq3 f :=
      Real.sq_sqrt (integral_nonneg fun ξ => by positivity)
    have hlint_bound :
        ∫⁻ x : Vec3, ENNReal.ofReal (|f x| ^ 3) ≤
          ENNReal.ofReal (sobolevEndpointConst3 * S ^ 3) := by
      have hmono :
          (∫⁻ lam in Ioi (0 : ℝ),
              volume {x : Vec3 | lam < |f x|} * ENNReal.ofReal (3 * lam ^ 2)) ≤
            ∫⁻ lam in Ioi (0 : ℝ), 12 * ∫⁻ ξ : Vec3, K lam ξ := by
        refine setLIntegral_mono' measurableSet_Ioi fun lam hlam => ?_
        exact hlevel_le lam hlam
      calc
        ∫⁻ x : Vec3, ENNReal.ofReal (|f x| ^ 3)
            ≤ ∫⁻ lam in Ioi (0 : ℝ), 12 * ∫⁻ ξ : Vec3, K lam ξ := by
              rw [hlayer]; exact hmono
        _ = 12 * ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ ξ : Vec3, K lam ξ :=
              lintegral_const_mul'' 12 hK_meas.lintegral_prod_right'
        _ = 12 * ∫⁻ ξ : Vec3, ENNReal.ofReal ((‖ξ‖ / α) * ‖l2Fourier3 f ξ‖ ^ 2) := by
              rw [htonelli]
        _ = ENNReal.ofReal ((12 / α) * dotH12SeminormSq3 f) := by
              have h12_eq : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
              have hint_div :
                  ∫⁻ ξ : Vec3, ENNReal.ofReal ((‖ξ‖ / α) * ‖l2Fourier3 f ξ‖ ^ 2) =
                    ENNReal.ofReal (α⁻¹ * dotH12SeminormSq3 f) := by
                have hint_g : Integrable (fun ξ : Vec3 => (‖ξ‖ / α) * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
                  simpa [div_eq_inv_mul, mul_assoc] using hf.2.const_mul α⁻¹
                have hfin : HasFiniteIntegral (fun ξ : Vec3 => (‖ξ‖ / α) * ‖l2Fourier3 f ξ‖ ^ 2) volume :=
                  hint_g.2
                rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ξ => by positivity)] at hfin
                have heq_int : ∫ ξ : Vec3, (‖ξ‖ / α) * ‖l2Fourier3 f ξ‖ ^ 2 = α⁻¹ * dotH12SeminormSq3 f := by
                  unfold dotH12SeminormSq3
                  rw [← integral_const_mul]
                  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
                  dsimp only
                  ring
                rw [← heq_int,
                  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ξ => by positivity)
                    hint_g.aestronglyMeasurable,
                  ENNReal.ofReal_toReal (ne_of_lt hfin)]
              rw [hint_div, h12_eq, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1
              ring
        _ = ENNReal.ofReal (sobolevEndpointConst3 * S ^ 3) := by
              congr 1
              rw [← hS_sq]
              dsimp only [α, sobolevEndpointConst3, C1, B1]
              have hsqrt_ne : Real.sqrt ((8 / 3 : ℝ) * (volume (Metric.ball (0 : Vec3) 1)).toReal) ≠ 0 :=
                ne_of_gt (Real.sqrt_pos.mpr hC1_pos)
              have hS_ne : S ≠ 0 := ne_of_gt hS_pos
              field_simp [hsqrt_ne, hS_ne]
              ring
    have hmem3 : MemLp f 3 (volume : Measure Vec3) := by
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        (by norm_num) (by norm_num) hf.1.aestronglyMeasurable]
      have h3_toReal : (3 : ℝ≥0∞).toReal = (3 : ℝ) := by norm_num
      rw [h3_toReal]
      have hcongr : (fun x : Vec3 => ‖f x‖ₑ ^ (3 : ℝ)) =
          fun x => ENNReal.ofReal (|f x| ^ 3) := by
        ext x
        rw [← ofReal_norm, Real.norm_eq_abs]
        change (ENNReal.ofReal |f x|) ^ ((3 : ℕ) : ℝ) = ENNReal.ofReal (|f x| ^ (3 : ℕ))
        rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]
      rw [hcongr]
      exact lt_of_le_of_lt hlint_bound ENNReal.ofReal_lt_top
    have hint_f3 : Integrable (fun x : Vec3 => |f x| ^ 3) volume := by
      simpa [Real.norm_eq_abs] using hmem3.integrable_norm_pow (by norm_num)
    refine ⟨hmem3, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => by positivity) hint_f3.aestronglyMeasurable]
    have hnonneg_rhs : 0 ≤ sobolevEndpointConst3 * S ^ 3 :=
      mul_nonneg (le_of_lt sobolevEndpointConst3_pos) (pow_nonneg hS_nonneg 3)
    exact ENNReal.toReal_le_of_le_ofReal hnonneg_rhs hlint_bound

/-- Fourier derivative multiplier identity on `L²(ℝ³)`: for any `C¹` function `h : ℝ³ → ℝ` in
`L²(ℝ³)` whose `k`-th partial derivative `∂_k h` also lies in `L²(ℝ³)`,
`𝓕(∂_k h)(ξ) = (2π i ξ_k) 𝓕 h(ξ)` almost everywhere. -/
theorem l2Fourier3_pderiv3_ae (k : Fin 3) {h : Vec3 → ℝ}
    (hh : ContDiff ℝ 1 h)
    (hh_L2 : MemLp h 2 (volume : Measure Vec3))
    (hdh_L2 : MemLp (pderiv3 k h) 2 (volume : Measure Vec3)) :
    ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (pderiv3 k h) ξ =
        (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 h ξ := by
  let hhC : MemLp (fun x : Vec3 => (h x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hh_L2
  let hdhC : MemLp (fun x : Vec3 => (pderiv3 k h x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hdh_L2
  obtain ⟨uh, huh⟩ : ∃ uh : L2Vec3C, uh = hhC.toLp (fun x : Vec3 => (h x : ℂ)) := ⟨_, rfl⟩
  obtain ⟨udh, hudh⟩ : ∃ udh : L2Vec3C, udh = hdhC.toLp (fun x : Vec3 => (pderiv3 k h x : ℂ)) :=
    ⟨_, rfl⟩
  have hdist_eq : (udh : 𝓢'(Vec3, ℂ)) = ∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ)) := by
    ext φ
    rw [Lp.toTemperedDistribution_apply]
    have hline_apply : (∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ))) φ =
        - ((uh : 𝓢'(Vec3, ℂ)) (∂_{basisVec3 k} φ)) := by
      simp [TemperedDistribution.lineDerivOp_apply_apply, integral_neg]
    rw [hline_apply, Lp.toTemperedDistribution_apply]
    have h1 : (∫ x : Vec3, φ x • udh x) =
        ∫ x : Vec3, φ x * (pderiv3 k h x : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hudh ▸ hdhC.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    have h2 : (∫ x : Vec3, (∂_{basisVec3 k} φ) x • uh x) =
        ∫ x : Vec3, (fderiv ℝ (φ : Vec3 → ℂ) x (basisVec3 k)) * (h x : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [huh ▸ hhC.coeFn_toLp] with x hx
      rw [hx, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
    rw [h1, h2]
    have hfderiv_hC : ∀ x : Vec3,
        fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 k) = (pderiv3 k h x : ℂ) := by
      intro x
      change fderiv ℝ (Complex.ofRealCLM ∘ h) x (basisVec3 k) = _
      rw [(Complex.ofRealCLM.hasFDerivAt.comp x
        (hh.differentiable one_ne_zero x).hasFDerivAt).fderiv]
      rfl
    have hint_fg : Integrable (fun x : Vec3 => φ x * (h x : ℂ)) :=
      (φ.memLp 2 volume).integrable_mul hhC
    have hint_f'g : Integrable
        (fun x : Vec3 => fderiv ℝ (φ : Vec3 → ℂ) x (basisVec3 k) * (h x : ℂ)) := by
      have heq : ∀ x : Vec3, fderiv ℝ (φ : Vec3 → ℂ) x (basisVec3 k) =
          (∂_{basisVec3 k} φ : 𝓢(Vec3, ℂ)) x := fun x =>
        (SchwartzMap.lineDerivOp_apply_eq_fderiv (basisVec3 k) φ x).symm
      simp_rw [heq]
      exact ((∂_{basisVec3 k} φ).memLp 2 volume).integrable_mul hhC
    have hint_fg' : Integrable
        (fun x : Vec3 => φ x * fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 k)) := by
      simp_rw [hfderiv_hC]
      exact (φ.memLp 2 volume).integrable_mul hdhC
    simpa only [hfderiv_hC] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint_f'g hint_fg' hint_fg
        (fun x _ => φ.differentiableAt)
        (fun x _ => Complex.ofRealCLM.differentiableAt.comp x (hh.differentiable one_ne_zero x))
  have hfour_dist :
      ((𝓕 udh : L2Vec3C) : 𝓢'(Vec3, ℂ)) =
        (2 * Real.pi * Complex.I) •
          TemperedDistribution.smulLeftCLM ℂ (fun ξ : Vec3 => (inner ℝ ξ (basisVec3 k) : ℂ))
            ((𝓕 uh : L2Vec3C) : 𝓢'(Vec3, ℂ)) := by
    rw [← Lp.fourier_toTemperedDistribution_eq udh, hdist_eq,
      TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq uh]
  have hloc_lhs : LocallyIntegrable (l2Fourier3 (pderiv3 k h)) volume :=
    (memLp_l2Fourier3 _).locallyIntegrable (by norm_num)
  let rhs : Vec3 → ℂ := fun ξ => (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 h ξ
  have hloc_rhs : LocallyIntegrable rhs volume := by
    have hcont_mult : Continuous (fun ξ : Vec3 => (2 * Real.pi * Complex.I * (ξ k : ℂ))) := by
      have hk : Continuous (fun ξ : Vec3 => ξ k) := PiLp.continuous_apply 2 _ k
      fun_prop
    refine locallyIntegrable_iff.mpr fun K hK => ?_
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont_mult.continuousOn
    have hdomK : IntegrableOn (fun ξ : Vec3 => C * ‖l2Fourier3 h ξ‖) K volume :=
      (((memLp_l2Fourier3 h).locallyIntegrable (by norm_num)).integrableOn_isCompact hK).norm.const_mul C
    exact hdomK.mono'
      (hcont_mult.aestronglyMeasurable.mul (memLp_l2Fourier3 h).aestronglyMeasurable).restrict
      (ae_restrict_of_forall_mem hK.measurableSet fun ξ hξ => by
        dsimp only [rhs]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC ξ hξ) (norm_nonneg _))
  have hzero : ∀ᵐ ξ : Vec3 ∂volume, (l2Fourier3 (pderiv3 k h) - rhs) ξ = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_lhs.sub hloc_rhs)
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    let φ : 𝓢(Vec3, ℂ) := hg₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smooth)
    have hφ_eq : ∀ ξ : Vec3, φ ξ = (g ξ : ℂ) := fun _ => rfl
    have hl : ∫ ξ : Vec3, g ξ • l2Fourier3 (pderiv3 k h) ξ =
        ((𝓕 udh : L2Vec3C) : 𝓢'(Vec3, ℂ)) φ := by
      rw [l2Fourier3_eq_of_memLp hdh_L2, ← hudh, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hφ_eq ξ, Complex.real_smul, smul_eq_mul]
    have hr : ((𝓕 udh : L2Vec3C) : 𝓢'(Vec3, ℂ)) φ =
        ∫ ξ : Vec3, g ξ • rhs ξ := by
      rw [hfour_dist]
      change (2 * Real.pi * Complex.I) •
          ((TemperedDistribution.smulLeftCLM ℂ (fun ξ : Vec3 => (inner ℝ ξ (basisVec3 k) : ℂ))
            ((𝓕 uh : L2Vec3C) : 𝓢'(Vec3, ℂ))) φ) = _
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [rhs]
      have hfour_uh : ((𝓕 uh : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 h ξ := by
        rw [l2Fourier3_eq_of_memLp hh_L2, ← huh]
      have hinner : inner ℝ ξ (basisVec3 k) = ξ k := by
        simp [basisVec3, PiLp.inner_apply]
      have htemp : (fun y : Vec3 => (inner ℝ y (basisVec3 k) : ℂ)).HasTemperateGrowth := by
        fun_prop
      rw [hfour_uh, SchwartzMap.smulLeftCLM_apply_apply htemp, hinner, hφ_eq ξ,
        Complex.real_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hsub : (fun ξ : Vec3 => g ξ • (l2Fourier3 (pderiv3 k h) - rhs) ξ) =
        fun ξ => g ξ • l2Fourier3 (pderiv3 k h) ξ - g ξ • rhs ξ := by
      ext ξ; simp [Pi.sub_apply, smul_sub]
    have hint1 : Integrable (fun ξ : Vec3 => g ξ • l2Fourier3 (pderiv3 k h) ξ) :=
      hloc_lhs.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    have hint2 : Integrable (fun ξ : Vec3 => g ξ • rhs ξ) :=
      hloc_rhs.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
    rw [hsub, integral_sub hint1 hint2, hl, hr, sub_self]
  filter_upwards [hzero] with ξ hξ
  exact sub_eq_zero.mp hξ

/-- Every `C¹` function `h ∈ Ḣ^{3/2}(ℝ³)` automatically has `∂_k h ∈ L²(ℝ³) ∩ Ḣ^{1/2}(ℝ³)`
with `‖∂_k h‖_{Ḣ^{1/2}(ℝ³)} ≤ 2π ‖h‖_{Ḣ^{3/2}(ℝ³)}`. -/
theorem memDotH12_pderiv3_of_memDotH32 (k : Fin 3) {h : Vec3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hh_H32 : MemDotH32_3 h) :
    MemDotH12_3 (pderiv3 k h) ∧
      dotH12SeminormSq3 (pderiv3 k h) ≤ (2 * Real.pi) ^ 2 * dotH32SeminormSq3 h := by
  let Gk : Vec3 → ℂ := fun ξ => (2 * Real.pi * Complex.I * (ξ k : ℂ)) * l2Fourier3 h ξ
  have hcoord_le : ∀ ξ : Vec3, |ξ k| ≤ ‖ξ‖ := fun ξ => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ k
  have hGk_mem2 : MemLp Gk 2 (volume : Measure Vec3) := by
    have hcont : Continuous (fun ξ : Vec3 => (2 * Real.pi * Complex.I * (ξ k : ℂ))) := by
      have hk : Continuous (fun ξ : Vec3 => ξ k) := PiLp.continuous_apply 2 _ k
      fun_prop
    have hmeas : AEStronglyMeasurable Gk volume :=
      hcont.aestronglyMeasurable.mul (memLp_l2Fourier3 h).aestronglyMeasurable
    have hdom : Integrable
        (fun ξ : Vec3 => (2 * Real.pi) ^ 2 * (‖l2Fourier3 h ξ‖ ^ 2 + ‖ξ‖ ^ 3 * ‖l2Fourier3 h ξ‖ ^ 2)) :=
      ((integrable_norm_sq_l2Fourier3 h).add hh_H32.2).const_mul ((2 * Real.pi) ^ 2)
    have hsq_int : Integrable (fun ξ : Vec3 => ‖Gk ξ‖ ^ 2) := by
      refine hdom.mono (hmeas.norm.pow 2) (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
      dsimp only [Gk]
      rw [norm_mul, mul_pow]
      have hmul_norm : ‖(2 * Real.pi * Complex.I * (ξ k : ℂ))‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, mul_pow]
        gcongr
        exact hcoord_le ξ
      have h23 : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 3 := by
        rcases le_or_gt ‖ξ‖ 1 with hle | hgt
        · have : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
          linarith [pow_nonneg (norm_nonneg ξ) 3]
        · have : ‖ξ‖ ^ 2 ≤ ‖ξ‖ ^ 3 := by nlinarith
          linarith
      calc
        ‖2 * Real.pi * Complex.I * (ξ k : ℂ)‖ ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2
            ≤ ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * ‖l2Fourier3 h ξ‖ ^ 2 := by gcongr
        _ ≤ ((2 * Real.pi) ^ 2 * (1 + ‖ξ‖ ^ 3)) * ‖l2Fourier3 h ξ‖ ^ 2 := by gcongr
        _ = (2 * Real.pi) ^ 2 * (‖l2Fourier3 h ξ‖ ^ 2 + ‖ξ‖ ^ 3 * ‖l2Fourier3 h ξ‖ ^ 2) := by
            ring
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    exact hsq_int
  let hhC : MemLp (fun x : Vec3 => (h x : ℂ)) 2 (volume : Measure Vec3) :=
    Complex.ofRealCLM.comp_memLp' hh_H32.1
  obtain ⟨vk, hvk⟩ : ∃ vk : L2Vec3C, vk = 𝓕⁻ (hGk_mem2.toLp Gk) := ⟨_, rfl⟩
  obtain ⟨uh, huh⟩ : ∃ uh : L2Vec3C, uh = hhC.toLp (fun x : Vec3 => (h x : ℂ)) := ⟨_, rfl⟩
  have hvk_dist : (vk : 𝓢'(Vec3, ℂ)) = ∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ)) := by
    have hfour_eq :
        𝓕 (vk : 𝓢'(Vec3, ℂ)) = 𝓕 (∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ))) := by
      rw [Lp.fourier_toTemperedDistribution_eq vk, hvk, fourier_fourierInv_eq,
        TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq uh]
      ext φ
      change ((hGk_mem2.toLp Gk : L2Vec3C) : 𝓢'(Vec3, ℂ)) φ =
        (2 * Real.pi * Complex.I) •
          ((TemperedDistribution.smulLeftCLM ℂ (fun ξ : Vec3 => (inner ℝ ξ (basisVec3 k) : ℂ))
            ((𝓕 uh : L2Vec3C) : 𝓢'(Vec3, ℂ))) φ)
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
        Lp.toTemperedDistribution_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hGk_mem2.coeFn_toLp] with ξ hξ
      dsimp only [Gk]
      have hfour_uh : ((𝓕 uh : L2Vec3C) : Vec3 → ℂ) ξ = l2Fourier3 h ξ := by
        rw [l2Fourier3_eq_of_memLp hh_H32.1, ← huh]
      have hinner : inner ℝ ξ (basisVec3 k) = ξ k := by
        simp [basisVec3, PiLp.inner_apply]
      have htemp : (fun y : Vec3 => (inner ℝ y (basisVec3 k) : ℂ)).HasTemperateGrowth := by
        fun_prop
      rw [hξ, hfour_uh, SchwartzMap.smulLeftCLM_apply_apply htemp, hinner,
        smul_eq_mul, smul_eq_mul]
      ring
    calc
      (vk : 𝓢'(Vec3, ℂ)) = 𝓕⁻ (𝓕 (vk : 𝓢'(Vec3, ℂ))) := (fourierInv_fourier_eq _).symm
      _ = 𝓕⁻ (𝓕 (∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ)))) := by rw [hfour_eq]
      _ = ∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ)) := fourierInv_fourier_eq _
  have hdh_cont : Continuous (pderiv3 k h) := by
    have : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp this
  have hloc_vk : LocallyIntegrable (vk : Vec3 → ℂ) volume :=
    (Lp.memLp vk).locallyIntegrable (by norm_num)
  have hloc_dh : LocallyIntegrable (fun x : Vec3 => (pderiv3 k h x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp hdh_cont).locallyIntegrable
  have hae_vk : ∀ᵐ x : Vec3 ∂volume, (vk : Vec3 → ℂ) x = (pderiv3 k h x : ℂ) := by
    have hzero : ∀ᵐ x : Vec3 ∂volume,
        ((vk : Vec3 → ℂ) - fun y => (pderiv3 k h y : ℂ)) x = 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc_vk.sub hloc_dh)
      intro g hg_smooth hg_cpt
      have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
      let φ : 𝓢(Vec3, ℂ) := hg₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smooth)
      have hφ_eq : ∀ x : Vec3, φ x = (g x : ℂ) := fun _ => rfl
      have hl : ∫ x : Vec3, g x • (vk : Vec3 → ℂ) x =
          - ∫ x : Vec3, (pderiv3 k g x : ℂ) * (h x : ℂ) := by
        have h1 : ∫ x : Vec3, g x • (vk : Vec3 → ℂ) x = (vk : 𝓢'(Vec3, ℂ)) φ := by
          rw [Lp.toTemperedDistribution_apply]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [hφ_eq x, Complex.real_smul, ← smul_eq_mul]
        have hline_apply : (∂_{basisVec3 k} (uh : 𝓢'(Vec3, ℂ))) φ =
            - ((uh : 𝓢'(Vec3, ℂ)) (∂_{basisVec3 k} φ)) := by
          simp [TemperedDistribution.lineDerivOp_apply_apply, integral_neg]
        rw [h1, hvk_dist, hline_apply, Lp.toTemperedDistribution_apply]
        congr 1
        have hfderiv_φ : ∀ x : Vec3, (∂_{basisVec3 k} φ) x = (pderiv3 k g x : ℂ) := by
          intro x
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
          change fderiv ℝ (Complex.ofRealCLM ∘ g) x (basisVec3 k) = _
          rw [(Complex.ofRealCLM.hasFDerivAt.comp x
            (hg_smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
          rfl
        refine integral_congr_ae ?_
        filter_upwards [huh ▸ hhC.coeFn_toLp] with x hx
        rw [hx, hfderiv_φ x, smul_eq_mul]
      have hr : ∫ x : Vec3, g x • (pderiv3 k h x : ℂ) =
          - ∫ x : Vec3, (pderiv3 k g x : ℂ) * (h x : ℂ) := by
        have hdg_cont : Continuous (pderiv3 k g) :=
          (ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)).continuous.comp
            (hg_smooth.continuous_fderiv (by simp))
        have hdg_cpt : HasCompactSupport (pderiv3 k g) :=
          HasCompactSupport.mono (hg_cpt.fderiv ℝ) fun x hx hfd0 =>
            hx (by simp [pderiv3, hfd0])
        have hint_fg : Integrable (fun x : Vec3 => (g x : ℂ) * (h x : ℂ)) :=
          ((Complex.continuous_ofReal.comp hg_smooth.continuous).mul
            (Complex.continuous_ofReal.comp hh.continuous)).integrable_of_hasCompactSupport
            ((hg_cpt.comp_left rfl).mul_right)
        have hint_f'g : Integrable (fun x : Vec3 => (pderiv3 k g x : ℂ) * (h x : ℂ)) :=
          ((Complex.continuous_ofReal.comp hdg_cont).mul
            (Complex.continuous_ofReal.comp hh.continuous)).integrable_of_hasCompactSupport
            ((hdg_cpt.comp_left rfl).mul_right)
        have hint_fg' : Integrable (fun x : Vec3 => (g x : ℂ) * (pderiv3 k h x : ℂ)) :=
          ((Complex.continuous_ofReal.comp hg_smooth.continuous).mul
            (Complex.continuous_ofReal.comp hdh_cont)).integrable_of_hasCompactSupport
            ((hg_cpt.comp_left rfl).mul_right)
        have hfd_g : ∀ x : Vec3,
            fderiv ℝ (fun y : Vec3 => (g y : ℂ)) x (basisVec3 k) = (pderiv3 k g x : ℂ) := by
          intro x
          change fderiv ℝ (Complex.ofRealCLM ∘ g) x (basisVec3 k) = _
          rw [(Complex.ofRealCLM.hasFDerivAt.comp x
            (hg_smooth.differentiable (by simp) x).hasFDerivAt).fderiv]
          rfl
        have hfd_h : ∀ x : Vec3,
            fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 k) = (pderiv3 k h x : ℂ) := by
          intro x
          change fderiv ℝ (Complex.ofRealCLM ∘ h) x (basisVec3 k) = _
          rw [(Complex.ofRealCLM.hasFDerivAt.comp x
            (hh.differentiable one_ne_zero x).hasFDerivAt).fderiv]
          rfl
        have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (f := fun y : Vec3 => (g y : ℂ)) (g := fun y : Vec3 => (h y : ℂ)) (v := basisVec3 k)
          (by simpa only [hfd_g] using hint_f'g)
          (by simpa only [hfd_h] using hint_fg')
          hint_fg
          (fun x _ => Complex.ofRealCLM.differentiableAt.comp x
            (hg_smooth.differentiable (by simp) x))
          (fun x _ => Complex.ofRealCLM.differentiableAt.comp x
            (hh.differentiable one_ne_zero x))
        calc
          ∫ x : Vec3, g x • (pderiv3 k h x : ℂ)
              = ∫ x : Vec3, (g x : ℂ) * fderiv ℝ (fun y : Vec3 => (h y : ℂ)) x (basisVec3 k) := by
                refine integral_congr_ae (Eventually.of_forall fun x => ?_)
                dsimp only
                rw [hfd_h x, Complex.real_smul]
          _ = - ∫ x : Vec3, fderiv ℝ (fun y : Vec3 => (g y : ℂ)) x (basisVec3 k) * (h x : ℂ) :=
                hibp
          _ = - ∫ x : Vec3, (pderiv3 k g x : ℂ) * (h x : ℂ) := by
                congr 1
                refine integral_congr_ae (Eventually.of_forall fun x => ?_)
                dsimp only
                rw [hfd_g x]
      have hsub : (fun x : Vec3 =>
            g x • ((vk : Vec3 → ℂ) - fun y => (pderiv3 k h y : ℂ)) x) =
          fun x => g x • (vk : Vec3 → ℂ) x - g x • (pderiv3 k h x : ℂ) := by
        ext x; simp [Pi.sub_apply, smul_sub]
      have hint1 : Integrable (fun x : Vec3 => g x • (vk : Vec3 → ℂ) x) :=
        hloc_vk.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
      have hint2 : Integrable (fun x : Vec3 => g x • (pderiv3 k h x : ℂ)) :=
        hloc_dh.integrable_smul_left_of_hasCompactSupport hg_smooth.continuous hg_cpt
      rw [hsub, integral_sub hint1 hint2, hl, hr, sub_self]
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  have hdh_mem2_C : MemLp (fun x : Vec3 => (pderiv3 k h x : ℂ)) 2 (volume : Measure Vec3) :=
    MemLp.ae_eq hae_vk (Lp.memLp vk)
  have hdh_mem2 : MemLp (pderiv3 k h) 2 (volume : Measure Vec3) := by
    have hre : (fun x : Vec3 => Complex.re (pderiv3 k h x : ℂ)) = pderiv3 k h := by
      ext x; simp
    rw [← hre]
    exact Complex.reCLM.comp_memLp' hdh_mem2_C
  have hae_four := l2Fourier3_pderiv3_ae k hh hh_H32.1 hdh_mem2
  have hdom : Integrable (fun ξ : Vec3 => (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 3 * ‖l2Fourier3 h ξ‖ ^ 2)) :=
    hh_H32.2.const_mul ((2 * Real.pi) ^ 2)
  have hmeas_int : AEStronglyMeasurable
      (fun ξ : Vec3 => ‖ξ‖ * ‖l2Fourier3 (pderiv3 k h) ξ‖ ^ 2) volume :=
    continuous_norm.aestronglyMeasurable.mul
      (integrable_norm_sq_l2Fourier3 (pderiv3 k h)).aestronglyMeasurable
  have hpw_le : ∀ᵐ ξ : Vec3 ∂volume,
      ‖ξ‖ * ‖l2Fourier3 (pderiv3 k h) ξ‖ ^ 2 ≤
        (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 3 * ‖l2Fourier3 h ξ‖ ^ 2) := by
    filter_upwards [hae_four] with ξ hξ
    rw [hξ, norm_mul, mul_pow]
    have hmul_norm : ‖(2 * Real.pi * Complex.I * (ξ k : ℂ))‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, mul_pow]
      gcongr
      exact hcoord_le ξ
    calc
      ‖ξ‖ * (‖2 * Real.pi * Complex.I * (ξ k : ℂ)‖ ^ 2 * ‖l2Fourier3 h ξ‖ ^ 2)
          ≤ ‖ξ‖ * (((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * ‖l2Fourier3 h ξ‖ ^ 2) := by
            gcongr
      _ = (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 3 * ‖l2Fourier3 h ξ‖ ^ 2) := by ring
  have hint_dh : Integrable (fun ξ : Vec3 => ‖ξ‖ * ‖l2Fourier3 (pderiv3 k h) ξ‖ ^ 2) := by
    refine hdom.mono hmeas_int ?_
    filter_upwards [hpw_le] with ξ hξ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hξ
  refine ⟨⟨hdh_mem2, hint_dh⟩, ?_⟩
  unfold dotH12SeminormSq3 dotH32SeminormSq3
  calc
    (∫ ξ : Vec3, ‖ξ‖ * ‖l2Fourier3 (pderiv3 k h) ξ‖ ^ 2)
        ≤ ∫ ξ : Vec3, (2 * Real.pi) ^ 2 * (‖ξ‖ ^ 3 * ‖l2Fourier3 h ξ‖ ^ 2) :=
          integral_mono_ae hint_dh hdom hpw_le
    _ = (2 * Real.pi) ^ 2 * ∫ ξ : Vec3, ‖ξ‖ ^ 3 * ‖l2Fourier3 h ξ‖ ^ 2 :=
          integral_const_mul _ _

/-- **Sharp 3D gradient endpoint Sobolev embedding `∇ : Ḣ^{3/2}(ℝ³) → L³(ℝ³)`**:
For every `C¹` function `h ∈ Ḣ^{3/2}(ℝ³)` and every coordinate direction `k : Fin 3`,
`∂_k h ∈ L³(ℝ³)` with
`∫ |∂_k h(x)|³ dx ≤ (2π)³ * sobolevEndpointConst3 * ‖h‖_{Ḣ^{3/2}(ℝ³)}³`. -/
theorem endpoint_sobolev_grad_dotH32_to_L3 (k : Fin 3) {h : Vec3 → ℝ}
    (hh : ContDiff ℝ 1 h) (hh_H32 : MemDotH32_3 h) :
    MemLp (pderiv3 k h) 3 (volume : Measure Vec3) ∧
      (∫ x : Vec3, |pderiv3 k h x| ^ 3) ≤
        (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * (dotH32Seminorm3 h) ^ 3 := by
  obtain ⟨hdh_H12, hsq_le⟩ := memDotH12_pderiv3_of_memDotH32 k hh hh_H32
  obtain ⟨hmem3, hint3_le⟩ := endpoint_sobolev_dotH12_to_L3 hdh_H12
  refine ⟨hmem3, ?_⟩
  have hsemi_le : dotH12Seminorm3 (pderiv3 k h) ≤ 2 * Real.pi * dotH32Seminorm3 h := by
    unfold dotH12Seminorm3 dotH32Seminorm3
    calc
      Real.sqrt (dotH12SeminormSq3 (pderiv3 k h))
          ≤ Real.sqrt ((2 * Real.pi) ^ 2 * dotH32SeminormSq3 h) := Real.sqrt_le_sqrt hsq_le
      _ = 2 * Real.pi * Real.sqrt (dotH32SeminormSq3 h) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hpow_le : (dotH12Seminorm3 (pderiv3 k h)) ^ 3 ≤
      (2 * Real.pi * dotH32Seminorm3 h) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsemi_le 3
  have hc_pos : 0 ≤ sobolevEndpointConst3 := le_of_lt sobolevEndpointConst3_pos
  calc
    (∫ x : Vec3, |pderiv3 k h x| ^ 3)
        ≤ sobolevEndpointConst3 * (dotH12Seminorm3 (pderiv3 k h)) ^ 3 := hint3_le
    _ ≤ sobolevEndpointConst3 * (2 * Real.pi * dotH32Seminorm3 h) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow_le hc_pos
    _ = (2 * Real.pi) ^ 3 * sobolevEndpointConst3 * (dotH32Seminorm3 h) ^ 3 := by ring

end TruthMines.VacuumTrappedSurfaces
