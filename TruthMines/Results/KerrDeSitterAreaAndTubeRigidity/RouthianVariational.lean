module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RectangleExhaustion
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquations
import Mathlib.Tactic

/-! # Routhian potential convexity and weighted boundary variation -/
@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

open MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- Anisotropic flat conformal metric weights `(μ⁻², 1)` on `OrbitPlane`. -/
def conformalWeights (μ : ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun _ => μ⁻¹ ^ 2
  | 1 => fun _ => 1

/-- `log`-free Routhian first-variation flux vector field
`J₁ = 2 (U₁ V₁) ∇(δk) - 2 (δk) ∇(U₁ V₁) + 2 U₁ u̇₀ ∇V₁ + (U₁ / V₁³) Ẏ₀ ∇Y₁`
comparing two stationary axisymmetric solutions on `(D, γ_μ)`. -/
def routhianVariationFlux
    (U₁ V₁ Y₁ dk du₀ dY₀ : OrbitPlane → ℝ) : Fin 2 → OrbitPlane → ℝ
  | 0 => fun p =>
      2 * (U₁ p * V₁ p) * dxConformal dk p -
        2 * dk p * dxConformal (fun q => U₁ q * V₁ q) p +
        2 * U₁ p * du₀ p * dxConformal V₁ p +
        (U₁ p / (V₁ p) ^ 3) * dY₀ p * dxConformal Y₁ p
  | 1 => fun p =>
      2 * (U₁ p * V₁ p) * dyConformal dk p -
        2 * dk p * dyConformal (fun q => U₁ q * V₁ q) p +
        2 * U₁ p * du₀ p * dyConformal V₁ p +
        (U₁ p / (V₁ p) ^ 3) * dY₀ p * dyConformal Y₁ p

/-- `log`-free Routhian first-variation residual `F'(0)` (`u₁ = 2 ln V₁`, `k = a + ln V`):
`2 Δ_μ(δk) + 2 Λ e^{2 a₁} (2 δk - u̇₀) + (2 / V₁) ⟨∇V₁, ∇u̇₀⟩_μ - (u̇₀ / V₁⁴) |∇Y₁|_μ² + V₁⁻⁴ ⟨∇Y₁, ∇Ẏ₀⟩_μ`. -/
def routhianFirstVarResidual
    (μ Λ : ℝ) (V₁ a₁ Y₁ dk du₀ dY₀ : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  2 * conformalLaplacian μ dk p +
    2 * Λ * Real.exp (2 * a₁ p) * (2 * dk p - du₀ p) +
    (2 / V₁ p) * conformalDot μ V₁ du₀ p -
    (du₀ p / (V₁ p) ^ 4) * conformalDot μ Y₁ Y₁ p +
    (1 / (V₁ p) ^ 4) * conformalDot μ Y₁ dY₀ p

/-- **Geodesic convexity of the hyperbolic Routhian potential, with null directions**:
Along any 1-parameter `ℝ_k × ℍ²` geodesic interpolation `(k(s), u(s), Y(s))` solving
`k''(s) = 0` and `u''(s) = -e^{-2 u(s)} (Y'(s))²` (`0 < Λ`), the cosmological Routhian
potential `2 Λ e^{2 k(s) - u(s)}` has second derivative
`2 Λ e^{2 k(s) - u(s)} ((2 k'(s) - u'(s))² + e^{-2 u(s)} (Y'(s))²) ≥ 0`,
which vanishes if and only if `2 k'(s) = u'(s) ∧ Y'(s) = 0`. -/
theorem routhian_geodesic_second_deriv
    {Λ s : ℝ} (hΛ : 0 < Λ) {k u Y : ℝ → ℝ}
    (hk : HasDerivAt k (deriv k s) s)
    (hk2 : HasDerivAt (deriv k) 0 s)
    (hu : HasDerivAt u (deriv u s) s)
    (hu2 : HasDerivAt (deriv u) (-Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) s) :
    HasDerivAt (fun t => 2 * Λ * Real.exp (2 * k t - u t))
      (2 * Λ * (2 * deriv k s - deriv u s) * Real.exp (2 * k s - u s)) s ∧
    HasDerivAt (fun t => 2 * Λ * (2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t))
      (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2)) s ∧
    0 ≤ 2 * Λ * Real.exp (2 * k s - u s) *
      ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) ∧
    (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) = 0 ↔
      2 * deriv k s = deriv u s ∧ deriv Y s = 0) := by
  have hexp : HasDerivAt (fun t => Real.exp (2 * k t - u t))
      (Real.exp (2 * k s - u s) * (2 * deriv k s - deriv u s)) s :=
    ((hk.const_mul 2).sub hu).exp
  have hd1 : HasDerivAt (fun t => 2 * Λ * Real.exp (2 * k t - u t))
      (2 * Λ * (2 * deriv k s - deriv u s) * Real.exp (2 * k s - u s)) s := by
    convert hexp.const_mul (2 * Λ) using 1
    ring
  have hlin2 : HasDerivAt (fun t => 2 * deriv k t - deriv u t)
      (2 * (0 : ℝ) - (-Real.exp (-(2 * u s)) * (deriv Y s) ^ 2)) s :=
    (hk2.const_mul 2).sub hu2
  have hd2_raw := (hlin2.mul hexp).const_mul (2 * Λ)
  have hd2 : HasDerivAt
      (fun t => 2 * Λ * (2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t))
      (2 * Λ * Real.exp (2 * k s - u s) *
        ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2)) s := by
    have hfun : (fun t => 2 * Λ * ((2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t))) =
        fun t => 2 * Λ * (2 * deriv k t - deriv u t) * Real.exp (2 * k t - u t) := by
      funext t; ring
    rw [← hfun]
    convert hd2_raw using 1
    ring
  have hc1 : 0 < 2 * Λ * Real.exp (2 * k s - u s) := by
    have : 0 < Real.exp (2 * k s - u s) := Real.exp_pos _
    positivity
  have hc2 : 0 < Real.exp (-(2 * u s)) := Real.exp_pos _
  have hnn : 0 ≤ 2 * Λ * Real.exp (2 * k s - u s) *
      ((2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2) := by
    have : 0 ≤ (2 * deriv k s - deriv u s) ^ 2 := sq_nonneg _
    have : 0 ≤ Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    positivity
  refine ⟨hd1, hd2, hnn, ?_⟩
  constructor
  · intro hz
    have hsum0 : (2 * deriv k s - deriv u s) ^ 2 + Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left hc1.ne'
    have hs1 := sq_nonneg (2 * deriv k s - deriv u s)
    have hs2 : 0 ≤ Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    have h1 : (2 * deriv k s - deriv u s) ^ 2 = 0 := by linarith
    have h2 : Real.exp (-(2 * u s)) * (deriv Y s) ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1),
           sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left hc2.ne')⟩
  · rintro ⟨hku, hY0⟩
    rw [hku, sub_self, hY0]
    ring

/-- **Pointwise Routhian first-variation divergence identity**:
`div_μ J₁ = (U₁ V₁) F'(0) - 2 δk (U₁ eq_V + V₁ eq_U) + 2 U₁ u̇₀ eq_V + Ẏ₀ eq_Y`. -/
theorem routhian_variation_weightedDivergence_eq
    (μ Λ : ℝ) {U₁ V₁ a₁f Y₁ dk du₀ dY₀ : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU₁ : ContDiffAt ℝ 2 U₁ p) (hV₁ : ContDiffAt ℝ 2 V₁ p)
    (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hdk : ContDiffAt ℝ 2 dk p)
    (hdu₀ : DifferentiableAt ℝ du₀ p) (hdY₀ : DifferentiableAt ℝ dY₀ p)
    (hU₁_ne : U₁ p ≠ 0) (hV₁_ne : V₁ p ≠ 0) :
    weightedDivergence directions (conformalWeights μ)
        (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀) p =
      (U₁ p * V₁ p) * routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p -
        2 * dk p * (U₁ p * conformalEqV μ Λ U₁ V₁ a₁f Y₁ p +
          V₁ p * conformalEqU μ Λ U₁ V₁ a₁f Y₁ p) +
        2 * U₁ p * du₀ p * conformalEqV μ Λ U₁ V₁ a₁f Y₁ p +
        dY₀ p * conformalEqY μ U₁ V₁ Y₁ p := by
  have hUV : ContDiffAt ℝ 2 (fun q => U₁ q * V₁ q) p := hU₁.mul hV₁
  have hU₁d : DifferentiableAt ℝ U₁ p := hU₁.differentiableAt (by decide)
  have hV₁d : DifferentiableAt ℝ V₁ p := hV₁.differentiableAt (by decide)
  have hUVd : DifferentiableAt ℝ (fun q => U₁ q * V₁ q) p := hU₁d.fun_mul hV₁d
  have hdkd : DifferentiableAt ℝ dk p := hdk.differentiableAt (by decide)
  have hdir_diff (v : OrbitPlane) {g : OrbitPlane → ℝ} (hg : ContDiffAt ℝ 2 g p) :
      DifferentiableAt ℝ (directional v g) p :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p
      (hg.fderiv_right (m := 1) (by norm_num))).differentiableAt (by decide)
  have hd_dkx : DifferentiableAt ℝ (dxConformal dk) p := hdir_diff (directions 0) hdk
  have hd_dky : DifferentiableAt ℝ (dyConformal dk) p := hdir_diff (directions 1) hdk
  have hd_UVx : DifferentiableAt ℝ (dxConformal (fun q => U₁ q * V₁ q)) p := hdir_diff (directions 0) hUV
  have hd_UVy : DifferentiableAt ℝ (dyConformal (fun q => U₁ q * V₁ q)) p := hdir_diff (directions 1) hUV
  have hd_Vx : DifferentiableAt ℝ (dxConformal V₁) p := hdir_diff (directions 0) hV₁
  have hd_Vy : DifferentiableAt ℝ (dyConformal V₁) p := hdir_diff (directions 1) hV₁
  have hd_Yx : DifferentiableAt ℝ (dxConformal Y₁) p := hdir_diff (directions 0) hY₁
  have hd_Yy : DifferentiableAt ℝ (dyConformal Y₁) p := hdir_diff (directions 1) hY₁
  have hV3_ne : (V₁ p) ^ 3 ≠ 0 := pow_ne_zero 3 hV₁_ne
  have hwY_d : DifferentiableAt ℝ (fun q => U₁ q / (V₁ q) ^ 3) p := by
    have hV3d : DifferentiableAt ℝ (fun q => (V₁ q) ^ 3) p := by
      have h : (fun q => (V₁ q) ^ 3) = fun q => (V₁ q * V₁ q) * V₁ q := funext fun _ => by ring
      rw [h]; exact (hV₁d.fun_mul hV₁d).fun_mul hV₁d
    have hinv : DifferentiableAt ℝ (fun q => ((V₁ q) ^ 3)⁻¹) p :=
      ((hasDerivAt_inv hV3_ne).comp_hasFDerivAt p hV3d.hasFDerivAt).differentiableAt
    have hdiv : (fun q => U₁ q / (V₁ q) ^ 3) = fun q => U₁ q * ((V₁ q) ^ 3)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    rw [hdiv]
    exact hU₁d.fun_mul hinv
  have hArea := conformal_areaEigen_of_eqV_eqU (a := a₁f) (Y := Y₁) μ Λ hU₁ hV₁ hU₁_ne hV₁_ne
  have hf₀_eq : (fun q => conformalWeights μ 0 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 q) =
      fun q => μ⁻¹ ^ 2 * ((((2 * (U₁ q * V₁ q)) * dxConformal dk q -
        (2 * dk q) * dxConformal (fun r => U₁ r * V₁ r) q) +
        ((2 * U₁ q) * du₀ q) * dxConformal V₁ q) +
        dY₀ q * ((U₁ q / (V₁ q) ^ 3) * dxConformal Y₁ q)) := by
    funext q; unfold conformalWeights routhianVariationFlux; ring
  have hf₁_eq : (fun q => conformalWeights μ 1 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 q) =
      fun q => ((((2 * (U₁ q * V₁ q)) * dyConformal dk q -
        (2 * dk q) * dyConformal (fun r => U₁ r * V₁ r) q) +
        ((2 * U₁ q) * du₀ q) * dyConformal V₁ q) +
        dY₀ q * ((U₁ q / (V₁ q) ^ 3) * dyConformal Y₁ q)) := by
    funext q; unfold conformalWeights routhianVariationFlux; ring
  unfold weightedDivergence
  rw [Fin.sum_univ_two]
  simp only [smul_eq_mul]
  rw [hf₀_eq, hf₁_eq]
  have h2UV : DifferentiableAt ℝ (fun q => 2 * (U₁ q * V₁ q)) p :=
    (differentiableAt_const 2).fun_mul hUVd
  have h2dk : DifferentiableAt ℝ (fun q => 2 * dk q) p :=
    (differentiableAt_const 2).fun_mul hdkd
  have h2Udu : DifferentiableAt ℝ (fun q => (2 * U₁ q) * du₀ q) p :=
    ((differentiableAt_const 2).fun_mul hU₁d).fun_mul hdu₀
  have hYx_w : DifferentiableAt ℝ (fun q => (U₁ q / (V₁ q) ^ 3) * dxConformal Y₁ q) p :=
    hwY_d.fun_mul hd_Yx
  have hYy_w : DifferentiableAt ℝ (fun q => (U₁ q / (V₁ q) ^ 3) * dyConformal Y₁ q) p :=
    hwY_d.fun_mul hd_Yy
  rw [directional_mul_real (directions 0) (differentiableAt_const (μ⁻¹ ^ 2))
        ((((h2UV.fun_mul hd_dkx).fun_sub (h2dk.fun_mul hd_UVx)).fun_add (h2Udu.fun_mul hd_Vx)).fun_add (hdY₀.fun_mul hYx_w)),
      directional_const, zero_mul, zero_add,
      directional_add_real (directions 0)
        (((h2UV.fun_mul hd_dkx).fun_sub (h2dk.fun_mul hd_UVx)).fun_add (h2Udu.fun_mul hd_Vx)) (hdY₀.fun_mul hYx_w),
      directional_add_real (directions 0)
        ((h2UV.fun_mul hd_dkx).fun_sub (h2dk.fun_mul hd_UVx)) (h2Udu.fun_mul hd_Vx),
      directional_sub_real (directions 0) (h2UV.fun_mul hd_dkx) (h2dk.fun_mul hd_UVx),
      directional_mul_real (directions 0) h2UV hd_dkx,
      directional_mul_real (directions 0) (differentiableAt_const 2) hUVd,
      directional_mul_real (directions 0) h2dk hd_UVx,
      directional_mul_real (directions 0) (differentiableAt_const 2) hdkd,
      directional_mul_real (directions 0) h2Udu hd_Vx,
      directional_mul_real (directions 0) ((differentiableAt_const 2).fun_mul hU₁d) hdu₀,
      directional_mul_real (directions 0) (differentiableAt_const 2) hU₁d,
      directional_mul_real (directions 0) hdY₀ hYx_w,
      directional_const,
      directional_add_real (directions 1)
        (((h2UV.fun_mul hd_dky).fun_sub (h2dk.fun_mul hd_UVy)).fun_add (h2Udu.fun_mul hd_Vy)) (hdY₀.fun_mul hYy_w),
      directional_add_real (directions 1)
        ((h2UV.fun_mul hd_dky).fun_sub (h2dk.fun_mul hd_UVy)) (h2Udu.fun_mul hd_Vy),
      directional_sub_real (directions 1) (h2UV.fun_mul hd_dky) (h2dk.fun_mul hd_UVy),
      directional_mul_real (directions 1) h2UV hd_dky,
      directional_mul_real (directions 1) (differentiableAt_const 2) hUVd,
      directional_mul_real (directions 1) h2dk hd_UVy,
      directional_mul_real (directions 1) (differentiableAt_const 2) hdkd,
      directional_mul_real (directions 1) h2Udu hd_Vy,
      directional_mul_real (directions 1) ((differentiableAt_const 2).fun_mul hU₁d) hdu₀,
      directional_mul_real (directions 1) (differentiableAt_const 2) hU₁d,
      directional_mul_real (directions 1) hdY₀ hYy_w,
      directional_const]
  have hLapUV : μ⁻¹ ^ 2 * directional (directions 0) (dxConformal (fun r => U₁ r * V₁ r)) p +
      directional (directions 1) (dyConformal (fun r => U₁ r * V₁ r)) p =
    U₁ p * conformalEqV μ Λ U₁ V₁ a₁f Y₁ p +
      V₁ p * conformalEqU μ Λ U₁ V₁ a₁f Y₁ p -
      2 * Λ * Real.exp (2 * a₁f p) * (U₁ p * V₁ p) := by
    unfold conformalLaplacian at hArea
    unfold dxConformal dyConformal at hArea ⊢
    linarith
  have heqY_def : μ⁻¹ ^ 2 * directional (directions 0)
        (fun q => (U₁ q / (V₁ q) ^ 3) * dxConformal Y₁ q) p +
      directional (directions 1) (fun q => (U₁ q / (V₁ q) ^ 3) * dyConformal Y₁ q) p =
    conformalEqY μ U₁ V₁ Y₁ p := rfl
  -- Combine into `routhianFirstVarResidual` and `conformalEqV`:
  unfold routhianFirstVarResidual conformalEqV conformalLaplacian conformalDot
  unfold dxConformal dyConformal at hLapUV heqY_def ⊢
  -- Express `dxx(UV)` and `dxx(wY Yx)` via `hLapUV` and `heqY_def`:
  have hLapUV' : directional (directions 1)
      (directional (directions 1) (fun r => U₁ r * V₁ r)) p =
    U₁ p * (μ⁻¹ ^ 2 * directional (directions 0) (directional (directions 0) V₁) p +
        directional (directions 1) (directional (directions 1) V₁) p +
        (μ⁻¹ ^ 2 * (directional (directions 0) U₁ p * directional (directions 0) V₁ p) +
          directional (directions 1) U₁ p * directional (directions 1) V₁ p) / U₁ p +
        (μ⁻¹ ^ 2 * (directional (directions 0) Y₁ p * directional (directions 0) Y₁ p) +
          directional (directions 1) Y₁ p * directional (directions 1) Y₁ p) /
          (2 * (V₁ p) ^ 3) +
        Λ * Real.exp (2 * a₁f p) * V₁ p) +
      V₁ p * conformalEqU μ Λ U₁ V₁ a₁f Y₁ p -
      2 * Λ * Real.exp (2 * a₁f p) * (U₁ p * V₁ p) -
      μ⁻¹ ^ 2 * directional (directions 0)
        (directional (directions 0) (fun r => U₁ r * V₁ r)) p := by
    unfold conformalEqV conformalLaplacian conformalDot dxConformal dyConformal at hLapUV
    linarith
  have heqY_def' : directional (directions 1)
      (fun q => (U₁ q / (V₁ q) ^ 3) * directional (directions 1) Y₁ q) p =
    conformalEqY μ U₁ V₁ Y₁ p -
      μ⁻¹ ^ 2 * directional (directions 0)
        (fun q => (U₁ q / (V₁ q) ^ 3) * directional (directions 0) Y₁ q) p := by
    linarith
  rw [hLapUV', heqY_def']
  field_simp [hU₁_ne, hV₁_ne]
  ring

/-- Continuity and one spatial derivative of the weighted horizontal current on the open rectangle. -/
theorem horizontal_flux_regularity {a₁ b₁ a₂ b₂ : ℝ} (μ : ℝ)
    {U₁ V₁ Y₁ dk du₀ dY₀ : OrbitPlane → ℝ}
    (hU₁ : ContDiffOn ℝ 2 U₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hV₁ : ContDiffOn ℝ 2 V₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hY₁ : ContDiffOn ℝ 2 Y₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdk : ContDiffOn ℝ 2 dk (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdu₀ : ContDiffOn ℝ 1 du₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdY₀ : ContDiffOn ℝ 1 dY₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hv : ∀q∈Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,V₁ q≠0) :
    ContDiffOn ℝ 1 (fun p => conformalWeights μ 0 p *
      routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU₁_c1 : ContDiffOn ℝ 1 U₁ U := hU₁.of_le (by norm_num)
  have hV₁_c1 : ContDiffOn ℝ 1 V₁ U := hV₁.of_le (by norm_num)
  have hdk_c1 : ContDiffOn ℝ 1 dk U := hdk.of_le (by norm_num)
  have hUV_c2 : ContDiffOn ℝ 2 (fun q => U₁ q * V₁ q) U := hU₁.mul hV₁
  have hwY_c1 : ContDiffOn ℝ 1 (fun q => U₁ q / (V₁ q) ^ 3) U :=
    hU₁_c1.div (hV₁_c1.pow 3) (fun q hq => pow_ne_zero 3 (hv q hq))
  unfold conformalWeights routhianVariationFlux
  exact contDiffOn_const.mul
    ((((((contDiffOn_const.mul (hU₁_c1.mul hV₁_c1)).mul (contDiffOn_dxConformal (k := 1) hO hdk)).sub
        ((contDiffOn_const.mul hdk_c1).mul (contDiffOn_dxConformal (k := 1) hO hUV_c2))).add
      (((contDiffOn_const.mul hU₁_c1).mul hdu₀).mul (contDiffOn_dxConformal (k := 1) hO hV₁))).add
      ((hwY_c1.mul hdY₀).mul (contDiffOn_dxConformal (k := 1) hO hY₁))))

/-- A nonpositive pointwise first variation bounds the total boundary flux.
On a nonempty rectangle its limit is nonpositive; strict negativity anywhere
makes the limit negative, and zero flux forces the residual to vanish everywhere.
The physical identification of the boundary integral is proved separately. -/
theorem horizon_area_density_relative_entropy_uniqueness
    {μ Λ a₁ b₁ a₂ b₂ : ℝ} (_hμ : μ ≠ 0)
    {U₁ V₁ a₁f Y₁ dk du₀ dY₀ : OrbitPlane → ℝ} {Hent : ℝ}
    (hU₁ : ContDiffOn ℝ 2 U₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hV₁ : ContDiffOn ℝ 2 V₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hY₁ : ContDiffOn ℝ 2 Y₁ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdk : ContDiffOn ℝ 2 dk (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdu₀ : ContDiffOn ℝ 1 du₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hdY₀ : ContDiffOn ℝ 1 dY₀ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (_ha₁f : ContinuousOn a₁f (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hUV_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < U₁ p ∧ 0 < V₁ p)
    (heqV : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqV μ Λ U₁ V₁ a₁f Y₁ p = 0)
    (heqU : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqU μ Λ U₁ V₁ a₁f Y₁ p = 0)
    (heqY : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalEqY μ U₁ V₁ Y₁ p = 0)
    (hFp_nonpos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p ≤ 0)
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (conformalWeights μ)
      (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀)) (𝓝[>] 0) (𝓝 Hent)) :
    ((Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ : Set OrbitPlane).Nonempty → Hent ≤ 0) ∧
    ((∃ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p < 0) → Hent < 0) ∧
    (Hent = 0 →
      ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p = 0) := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU₁_c1 : ContDiffOn ℝ 1 U₁ U := hU₁.of_le (by norm_num)
  have hV₁_c1 : ContDiffOn ℝ 1 V₁ U := hV₁.of_le (by norm_num)
  have hdk_c1 : ContDiffOn ℝ 1 dk U := hdk.of_le (by norm_num)
  have hUV_c2 : ContDiffOn ℝ 2 (fun q => U₁ q * V₁ q) U := hU₁.mul hV₁
  have hwY_c1 : ContDiffOn ℝ 1 (fun q => U₁ q / (V₁ q) ^ 3) U :=
    hU₁_c1.div (hV₁_c1.pow 3) (fun q hq => pow_ne_zero 3 (hUV_pos q hq).2.ne')
  have hwF₀ := horizontal_flux_regularity μ hU₁ hV₁ hY₁ hdk hdu₀ hdY₀ (fun p hp => (hUV_pos p hp).2.ne')
  have hwF₁ : ContDiffOn ℝ 1
      (fun p => conformalWeights μ 1 p * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 p) U := by
    unfold conformalWeights routhianVariationFlux
    exact contDiffOn_const.mul
      ((((((contDiffOn_const.mul (hU₁_c1.mul hV₁_c1)).mul (contDiffOn_dyConformal (k := 1) hO hdk)).sub
          ((contDiffOn_const.mul hdk_c1).mul (contDiffOn_dyConformal (k := 1) hO hUV_c2))).add
        (((contDiffOn_const.mul hU₁_c1).mul hdu₀).mul (contDiffOn_dyConformal (k := 1) hO hV₁))).add
        ((hwY_c1.mul hdY₀).mul (contDiffOn_dyConformal (k := 1) hO hY₁))))
  let DivJ : OrbitPlane → ℝ :=
    weightedDivergence directions (conformalWeights μ) (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀)
  have hDiv_eq : ∀ p ∈ U,
      DivJ p = (U₁ p * V₁ p) * routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p := by
    intro p hp
    have h := routhian_variation_weightedDivergence_eq μ Λ
      (hU₁.contDiffAt (hO.mem_nhds hp)) (hV₁.contDiffAt (hO.mem_nhds hp))
      (hY₁.contDiffAt (hO.mem_nhds hp)) (hdk.contDiffAt (hO.mem_nhds hp))
      ((hdu₀.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide))
      ((hdY₀.contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide))
      (hUV_pos p hp).1.ne' (hUV_pos p hp).2.ne' (a₁f := a₁f)
    rw [heqV p hp, heqU p hp, heqY p hp] at h
    dsimp only [DivJ]
    linarith
  let G : OrbitPlane → ℝ := fun p => -DivJ p
  have hG_cont : ContinuousOn G U := by
    have hdiv_sum : DivJ = fun p =>
        dxConformal (fun q => conformalWeights μ 0 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 q) p +
          dyConformal (fun q => conformalWeights μ 1 q * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 q) p := by
      funext p; unfold DivJ weightedDivergence dxConformal dyConformal; rw [Fin.sum_univ_two]; rfl
    dsimp only [G]
    rw [hdiv_sum]
    exact ((contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn).neg
  have hG_nn : ∀ p ∈ U, 0 ≤ G p := by
    intro p hp
    dsimp only [G]
    rw [hDiv_eq p hp]
    have hUVp : 0 < U₁ p * V₁ p := mul_pos (hUV_pos p hp).1 (hUV_pos p hp).2
    have hFp := hFp_nonpos p hp
    nlinarith
  -- Key subrectangle bound: for every interior point `p ∈ U`, picking `R₀` containing `p` gives `∫_{R₀} G ≤ -Hent`:
  have hSubRectBound : ∀ p ∈ U, ∃ δ₀ > 0,
      a₁ + δ₀ < b₁ - δ₀ ∧ a₂ + δ₀ < b₂ - δ₀ ∧
      p ∈ orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀) ∧
      orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀) ⊆ U ∧
      (∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q) ≤ -Hent := by
    intro p hp
    let δ₀ : ℝ := min (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)) / 2
    have hδ₀_pos : 0 < δ₀ := by
      dsimp only [δ₀]
      exact half_pos (lt_min (lt_min (sub_pos.mpr hp.1.1) (sub_pos.mpr hp.1.2))
        (lt_min (sub_pos.mpr hp.2.1) (sub_pos.mpr hp.2.2)))
    have hx1 : 2 * δ₀ ≤ p.1 - a₁ := by
      dsimp only [δ₀]
      linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_left (p.1 - a₁) (b₁ - p.1)]
    have hx2 : 2 * δ₀ ≤ b₁ - p.1 := by
      dsimp only [δ₀]
      linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_right (p.1 - a₁) (b₁ - p.1)]
    have hy1 : 2 * δ₀ ≤ p.2 - a₂ := by
      dsimp only [δ₀]
      linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_left (p.2 - a₂) (b₂ - p.2)]
    have hy2 : 2 * δ₀ ≤ b₂ - p.2 := by
      dsimp only [δ₀]
      linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
        min_le_right (p.2 - a₂) (b₂ - p.2)]
    let R₀ := orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀)
    have h₁₀ : a₁ + δ₀ < b₁ - δ₀ := by linarith
    have h₂₀ : a₂ + δ₀ < b₂ - δ₀ := by linarith
    have hpR₀ : p ∈ R₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hR₀_sub : R₀ ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    refine ⟨δ₀, hδ₀_pos, h₁₀, h₂₀, hpR₀, hR₀_sub, ?_⟩
    have hneg_tendsto : Tendsto
        (fun δ => -shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (conformalWeights μ)
          (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀) δ) (𝓝[>] 0) (𝓝 (-Hent)) :=
      hFlux.neg
    refine ge_of_tendsto hneg_tendsto ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds hδ₀_pos)] with δ hδ_pos hδ_lt
    change 0 < δ at hδ_pos
    change δ < δ₀ at hδ_lt
    let Rδ := orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)
    have hR₀_sub_Rδ : R₀ ⊆ Rδ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_sub : Rδ ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_int : IntegrableOn G Rδ volume :=
      (hG_cont.mono hRδ_sub).integrableOn_compact (orbitRect_isCompact _ _ _ _)
    have hmono : (∫ q in R₀, G q) ≤ ∫ q in Rδ, G q := by
      refine setIntegral_mono_set hRδ_int ?_ hR₀_sub_Rδ.eventuallyLE
      exact (ae_restrict_iff' (orbitRect_measurableSet _ _ _ _)).mpr
        (Filter.Eventually.of_forall fun q hq => hG_nn q (hRδ_sub hq))
    have hdiv_flux := shrunkRect_weightedDivergence_integral_eq_flux hδ_pos
      (by linarith) (by linarith) hwF₀ hwF₁
    have hIntG_eq : (∫ q in Rδ, G q) =
        -shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (conformalWeights μ)
          (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀) δ := by
      dsimp only [G, DivJ]
      rw [integral_neg, hdiv_flux]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨t, _, _, _, _, hsub, hbound⟩ := hSubRectBound p hp
    have hn : 0 ≤ ∫ q in orbitRect (a₁+t) (b₁-t) (a₂+t) (b₂-t), G q :=
      setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q iq => hG_nn q (hsub iq))
    linarith
  · rintro ⟨p, hpU, hFp_neg⟩
    rcases hSubRectBound p hpU with ⟨δ₀, _, h₁₀, h₂₀, hpR₀, hR₀_sub, hBound⟩
    have hGp_pos : 0 < G p := by
      dsimp only [G]
      rw [hDiv_eq p hpU]
      have hUVp : 0 < U₁ p * V₁ p := mul_pos (hUV_pos p hpU).1 (hUV_pos p hpU).2
      nlinarith
    have hIntPos : 0 < ∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q := by
      have hInt_nn : 0 ≤ ∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q :=
        setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q hq => hG_nn q (hR₀_sub hq))
      refine lt_of_le_of_ne hInt_nn ?_
      intro h0
      have hz := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁₀ h₂₀
        (hG_cont.mono hR₀_sub) (fun q hq => hG_nn q (hR₀_sub hq)) h0.symm p hpR₀
      linarith
    linarith
  · intro hHent0 p hpU
    rcases hSubRectBound p hpU with ⟨δ₀, _, h₁₀, h₂₀, hpR₀, hR₀_sub, hBound⟩
    rw [hHent0, neg_zero] at hBound
    have hInt_nn : 0 ≤ ∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q :=
      setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q hq => hG_nn q (hR₀_sub hq))
    have hInt0 : (∫ q in orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀), G q) = 0 :=
      le_antisymm hBound hInt_nn
    have hz := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁₀ h₂₀
      (hG_cont.mono hR₀_sub) (fun q hq => hG_nn q (hR₀_sub hq)) hInt0 p hpR₀
    dsimp only [G] at hz
    rw [hDiv_eq p hpU] at hz
    have hUV_ne : U₁ p * V₁ p ≠ 0 := (mul_pos (hUV_pos p hpU).1 (hUV_pos p hpU).2).ne'
    exact (mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_left hUV_ne

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
