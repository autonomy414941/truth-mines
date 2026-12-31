/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConformalFrameDefinitions
public import TruthMines.Results.KerrDeSitterUniqueness.ReducedConformalDefinitions
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Recovered exact off-shell Routhian identities from the verified
flagship asset c9f123c2683d, without importing the former conditional
headline bundle. The identities apply to arbitrary smooth trial
fields, and are used by the B1 corner range correction. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace TruthMines.Results.KerrDeSitterUniqueness
open Complex MeasureTheory Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

/-- Half-normalized Routhian constraint `C_{1/2}(k, Ψ) = Δ_μ k + Λ e^{2k - u} + (1/4)(|∇u|_μ² + e^{-2u} |∇Y|_μ²)`
paired with the Lagrange multiplier `ρ = U V` (`k = a + ln V`, `u = 2 ln V`, `Ψ = (u, Y) ∈ ℍ²`). -/
def routhianConstraintC
    (μ Λ : ℝ) (k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  conformalLaplacian μ k p +
    Λ * Real.exp (2 * k p - u p) +
    (1 / 4) * (conformalDot μ u u p + Real.exp (-(2 * u p)) * conformalDot μ Y Y p)

/-- Euler–Lagrange residual `E_k = -Δ_μ ρ - 2 Λ ρ e^{2k - u}` of `𝓛_ℓ(ρ; k, Ψ)` with respect to `k`. -/
def routhianELk
    (μ Λ : ℝ) (ρ k u : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  -conformalLaplacian μ ρ p - 2 * Λ * ρ p * Real.exp (2 * k p - u p)

/-- Euler–Lagrange residual `E_u = (1/2) div_μ(ρ ∇u) + Λ ρ e^{2k - u} + (1/2) ρ e^{-2u} |∇Y|_μ²`
of `𝓛_ℓ(ρ; k, Ψ)` with respect to `u`. -/
def routhianELu
    (μ Λ : ℝ) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (1 / 2) * conformalDiv μ ρ u p +
    Λ * ρ p * Real.exp (2 * k p - u p) +
    (1 / 2) * ρ p * Real.exp (-(2 * u p)) * conformalDot μ Y Y p

/-- Euler–Lagrange residual `E_Y = (1/2) div_μ(ρ e^{-2u} ∇Y)` of `𝓛_ℓ(ρ; k, Ψ)` with respect to `Y`. -/
def routhianELY
    (μ : ℝ) (ρ u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℝ :=
  (1 / 2) * conformalDiv μ (fun q => ρ q * Real.exp (-(2 * u q))) Y p

/-- Routhian stress-energy quadratic differential
`𝒬 = ∂_μ(∂_μ ρ) - 2 (∂_μ ρ)(∂_μ k) + (1/2) ρ ((∂_μ u)² + e^{-2u} (∂_μ Y)²)` on `(D_ℓ, γ_μ)`. -/
def routhianQuadraticDiffQ
    (μ : ℝ) (ρ k u Y : OrbitPlane → ℝ) (p : OrbitPlane) : ℂ :=
  dzConformal μ (dzConformal μ (fun q => (ρ q : ℂ))) p -
    2 * dzConformal μ (fun q => (ρ q : ℂ)) p * dzConformal μ (fun q => (k q : ℂ)) p +
    (1 / 2 : ℂ) * (ρ p : ℂ) *
      ((dzConformal μ (fun q => (u q : ℂ)) p) ^ 2 +
        (Real.exp (-(2 * u p)) : ℂ) * (dzConformal μ (fun q => (Y q : ℂ)) p) ^ 2)

/-! ### 1. Directional Derivative Helpers for `log`, `exp`, `sin`, `cos`, and 3rd-Order Commutation -/

private theorem dir_contDiffAt_dv {k : ℕ} {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (v : OrbitPlane) (hf : ContDiffAt ℝ (k + 1 : ℕ) f p) :
    ContDiffAt ℝ k (directional v f) p := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ f) p :=
    hf.fderiv_right (m := k) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p h1

private theorem dir_comm2_dv {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (u v : OrbitPlane) :
    directional u (directional v f) p = directional v (directional u f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [hd u v, hd v u, hsym.eq u v]

private theorem dir_comm3_outer_dv {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 3 f p) (u v w : OrbitPlane) :
    directional u (directional v (directional w f)) p =
      directional v (directional u (directional w f)) p :=
  dir_comm2_dv (dir_contDiffAt_dv (k := 2) w hf) u v

private theorem dir_comm3_inner_dv {f : OrbitPlane → ℝ} {S : Set OrbitPlane} {p : OrbitPlane}
    (hO : IsOpen S) (hf : ContDiffOn ℝ 3 f S) (hp : p ∈ S) (u v w : OrbitPlane) :
    directional u (directional v (directional w f)) p =
      directional u (directional w (directional v f)) p := by
  refine directional_congr u ?_
  filter_upwards [hO.mem_nhds hp] with q hq
  exact dir_comm2_dv ((hf.contDiffAt (hO.mem_nhds hq)).of_le (by norm_num)) v w

private theorem dir_log_dv (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hne : f p ≠ 0) :
    directional v (fun q => Real.log (f q)) p = directional v f p / f p := by
  have h : HasFDerivAt (fun q => Real.log (f q)) ((f p)⁻¹ • fderiv ℝ f p) p :=
    (Real.hasDerivAt_log hne).comp_hasFDerivAt p hf.hasFDerivAt
  unfold directional
  rw [h.fderiv, smul_apply, smul_eq_mul, inv_mul_eq_div]

private theorem dir_exp_dv (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => Real.exp (f q)) p = Real.exp (f p) * directional v f p := by
  have h : HasFDerivAt (fun q => Real.exp (f q)) (Real.exp (f p) • fderiv ℝ f p) p :=
    (Real.hasDerivAt_exp (f p)).comp_hasFDerivAt p hf.hasFDerivAt
  unfold directional
  rw [h.fderiv, smul_apply, smul_eq_mul]

private theorem diffAt_div_dv {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  have hi : HasFDerivAt (fun q => (g q)⁻¹) ((-((g p) ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt
  simpa only [div_eq_mul_inv] using hf.fun_mul hi.differentiableAt

private theorem conformalLaplacian_const_dv (μ c : ℝ) (q : OrbitPlane) :
    conformalLaplacian μ (fun _ : OrbitPlane => c) q = 0 := by
  have hx : dxConformal (fun _ : OrbitPlane => c) = fun _ => 0 :=
    funext fun _ => by unfold dxConformal; simp [directional_const]
  have hy : dyConformal (fun _ : OrbitPlane => c) = fun _ => 0 :=
    funext fun _ => by unfold dyConformal; simp [directional_const]
  unfold conformalLaplacian
  rw [hx, hy]
  unfold dxConformal dyConformal
  simp [directional_const]

private theorem dzConformal_congr_dv (μ : ℝ) {F G : OrbitPlane → ℂ} {p : OrbitPlane}
    (h : F =ᶠ[𝓝 p] G) :
    dzConformal μ F p = dzConformal μ G p := by
  have hre : (fun q => (F q).re) =ᶠ[𝓝 p] fun q => (G q).re := h.fun_comp Complex.re
  have him : (fun q => (F q).im) =ᶠ[𝓝 p] fun q => (G q).im := h.fun_comp Complex.im
  unfold dzConformal dxConformal dyConformal
  rw [directional_congr (directions 0) hre,
      directional_congr (directions 0) him,
      directional_congr (directions 1) hre,
      directional_congr (directions 1) him]

private theorem ComplexDiffAt_dz_of_contDiffAt2 (μ : ℝ) {F : OrbitPlane → ℂ} {p : OrbitPlane}
    (hre : ContDiffAt ℝ 2 (fun q => (F q).re) p)
    (him : ContDiffAt ℝ 2 (fun q => (F q).im) p) :
    ComplexDiffAt (dzConformal μ F) p := by
  have hrx : DifferentiableAt ℝ (dxConformal (fun q => (F q).re)) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) hre).differentiableAt (by decide)
  have hry : DifferentiableAt ℝ (dyConformal (fun q => (F q).re)) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) hre).differentiableAt (by decide)
  have hix : DifferentiableAt ℝ (dxConformal (fun q => (F q).im)) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) him).differentiableAt (by decide)
  have hiy : DifferentiableAt ℝ (dyConformal (fun q => (F q).im)) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) him).differentiableAt (by decide)
  have hF_re : (fun q => (dzConformal μ F q).re) =
      fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).re) q +
        dyConformal (fun r => (F r).im) q) := by
    ext q; unfold dzConformal
    simp [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
  have hF_im : (fun q => (dzConformal μ F q).im) =
      fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (F r).im) q -
        dyConformal (fun r => (F r).re) q) := by
    ext q; unfold dzConformal
    simp [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, ?_⟩
  · rw [hF_re]
    exact (differentiableAt_const (1 / 2)).fun_mul
      (((differentiableAt_const μ⁻¹).fun_mul hrx).fun_add hiy)
  · rw [hF_im]
    exact (differentiableAt_const (1 / 2)).fun_mul
      (((differentiableAt_const μ⁻¹).fun_mul hix).fun_sub hry)

private theorem dir_div_dv (v : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    directional v (fun q => f q / g q) p =
      (directional v f p * g p - f p * directional v g p) / (g p) ^ 2 := by
  have hi : HasFDerivAt (fun q => (g q)⁻¹) ((-((g p) ^ 2)⁻¹) • fderiv ℝ g p) p :=
    (hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt
  have hei : directional v (fun q => (g q)⁻¹) p = (-((g p) ^ 2)⁻¹) * directional v g p := by
    unfold directional; rw [hi.fderiv]; rfl
  simp_rw [div_eq_mul_inv]
  rw [directional_mul_real v hf hi.differentiableAt, hei]
  field_simp [hne]; ring

private theorem dir_const_mul_dv (v : OrbitPlane) (c : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => c * f q) p = c * directional v f p := by
  rw [directional_mul_real v (differentiableAt_const c) hf, directional_const, zero_mul, zero_add]

private theorem dir_neg_dv (v : OrbitPlane) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    directional v (fun q => -f q) p = -directional v f p := by
  unfold directional; rw [fderiv_fun_neg]; rfl

/-! ### 2. Equivalence of Conformal Einstein Equations & Virasoro with Routhian Euler–Lagrange & `𝒬` -/

theorem dz_dz_ofReal_eq
    (μ : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane} (hf : ContDiffAt ℝ 2 f p) :
    dzConformal μ (dzConformal μ (fun q => (f q : ℂ))) p =
      (1 / 4 : ℂ) *
        (((μ⁻¹ ^ 2 * dxConformal (dxConformal f) p -
            dyConformal (dyConformal f) p : ℝ) : ℂ) -
          2 * Complex.I * ((μ⁻¹ * dxConformal (dyConformal f) p : ℝ) : ℂ)) := by
  have hre : (fun q => (dzConformal μ (fun r => (f r : ℂ)) q).re) =
      fun q => (1 / 2) * (μ⁻¹ * dxConformal f q) := by
    ext q; rw [dzConformal_ofReal]
    simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  have him : (fun q => (dzConformal μ (fun r => (f r : ℂ)) q).im) =
      fun q => -(1 / 2) * dyConformal f q := by
    ext q; rw [dzConformal_ofReal]
    simp [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  have hdx1 : DifferentiableAt ℝ (dxConformal f) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) hf).differentiableAt (by decide)
  have hdy1 : DifferentiableAt ℝ (dyConformal f) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) hf).differentiableAt (by decide)
  have hcomm : dyConformal (dxConformal f) p = dxConformal (dyConformal f) p :=
    dir_comm2_dv hf (directions 1) (directions 0)
  nth_rw 1 [dzConformal]
  rw [hre, him]
  unfold dxConformal at hdx1
  unfold dyConformal at hdy1
  unfold dxConformal dyConformal at hcomm ⊢
  rw [dir_const_mul_dv (directions 0) (1 / 2) ((differentiableAt_const μ⁻¹).fun_mul hdx1),
      dir_const_mul_dv (directions 0) μ⁻¹ hdx1,
      dir_const_mul_dv (directions 1) (1 / 2) ((differentiableAt_const μ⁻¹).fun_mul hdx1),
      dir_const_mul_dv (directions 1) μ⁻¹ hdx1,
      dir_const_mul_dv (directions 0) (-(1 / 2)) hdy1,
      dir_const_mul_dv (directions 1) (-(1 / 2)) hdy1,
      hcomm]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Exact Einstein–Routhian & Virasoro–`𝒬` Equivalence**:
For any `C²` conformal metric fields `(U, V, a, Y)` on an open set `S` (`μ ≠ 0`, `U > 0`, `V > 0`),
setting `ρ = U V`, `k = a + ln V`, `u = 2 ln V`:
1. `routhianConstraintC μ Λ k u Y = conformalEqA + conformalEqV / V`,
2. `routhianELk μ Λ ρ k u = -(U · conformalEqV + V · conformalEqU)`,
3. `routhianELu μ Λ ρ k u Y = U · conformalEqV`,
4. `routhianELY μ ρ u Y = (1 / 2) · conformalEqY`,
5. `routhianQuadraticDiffQ μ ρ k u Y = -(1 / 4) (virasoroSym + i · virasoroIm)`. -/
public theorem routhian_euler_lagrange_and_virasoro_equivalence
    {μ Λ : ℝ} (hμ : μ ≠ 0) {S : Set OrbitPlane} (hO : IsOpen S)
    {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ S)
    (hU2 : ContDiffOn ℝ 2 U S) (hV2 : ContDiffOn ℝ 2 V S)
    (ha2 : ContDiffOn ℝ 2 a S) (hY2 : ContDiffOn ℝ 2 Y S)
    (hU_pos : ∀ q ∈ S, 0 < U q) (hV_pos : ∀ q ∈ S, 0 < V q) :
    let ρ : OrbitPlane → ℝ := fun q => U q * V q
    let k : OrbitPlane → ℝ := fun q => a q + Real.log (V q)
    let u : OrbitPlane → ℝ := fun q => 2 * Real.log (V q)
    routhianConstraintC μ Λ k u Y p =
      conformalEqA μ U V a Y p + conformalEqV μ Λ U V a Y p / V p ∧
    routhianELk μ Λ ρ k u p =
      -(U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p) ∧
    routhianELu μ Λ ρ k u Y p = U p * conformalEqV μ Λ U V a Y p ∧
    routhianELY μ ρ u Y p = (1 / 2) * conformalEqY μ U V Y p ∧
    routhianQuadraticDiffQ μ ρ k u Y p =
      -(1 / 4 : ℂ) *
        ((virasoroSym μ U V a Y p : ℂ) + Complex.I * (virasoroIm μ U V a Y p : ℂ)) := by
  dsimp only
  set ρ : OrbitPlane → ℝ := fun q => U q * V q
  set k : OrbitPlane → ℝ := fun q => a q + Real.log (V q)
  set u : OrbitPlane → ℝ := fun q => 2 * Real.log (V q)
  have hnh : S ∈ 𝓝 p := hO.mem_nhds hp
  have hUp : 0 < U p := hU_pos p hp
  have hVp : 0 < V p := hV_pos p hp
  have hUd : DifferentiableAt ℝ U p := (hU2.contDiffAt hnh).differentiableAt (by decide)
  have hVd : DifferentiableAt ℝ V p := (hV2.contDiffAt hnh).differentiableAt (by decide)
  have had : DifferentiableAt ℝ a p := (ha2.contDiffAt hnh).differentiableAt (by decide)
  have hYd : DifferentiableAt ℝ Y p := (hY2.contDiffAt hnh).differentiableAt (by decide)
  have hUdx : DifferentiableAt ℝ (dxConformal U) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) (hU2.contDiffAt hnh)).differentiableAt (by decide)
  have hUdy : DifferentiableAt ℝ (dyConformal U) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) (hU2.contDiffAt hnh)).differentiableAt (by decide)
  have hVdx : DifferentiableAt ℝ (dxConformal V) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) (hV2.contDiffAt hnh)).differentiableAt (by decide)
  have hVdy : DifferentiableAt ℝ (dyConformal V) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) (hV2.contDiffAt hnh)).differentiableAt (by decide)
  have hYdx : DifferentiableAt ℝ (dxConformal Y) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) (hY2.contDiffAt hnh)).differentiableAt (by decide)
  have hYdy : DifferentiableAt ℝ (dyConformal Y) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) (hY2.contDiffAt hnh)).differentiableAt (by decide)
  -- Exponential identities: exp(2k - u) = exp(2a) and exp(-2u) = V⁻⁴:
  have hexp_2ku : ∀ q ∈ S, Real.exp (2 * k q - u q) = Real.exp (2 * a q) := by
    intro q _
    dsimp only [k, u]
    congr 1; ring
  have hexp_m2u : ∀ q ∈ S, Real.exp (-(2 * u q)) = ((V q) ^ 4)⁻¹ := by
    intro q hq
    dsimp only [u]
    have h1 : -(2 * (2 * Real.log (V q))) = -((4 : ℕ) * Real.log (V q)) := by push_cast; ring
    rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (hV_pos q hq)]
  -- First and second derivatives of log V, k, u, ρ on S:
  have hdx_logV_on : ∀ q ∈ S, dxConformal (fun r => Real.log (V r)) q = dxConformal V q / V q :=
    fun q hq => dir_log_dv (directions 0)
      ((hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)) (hV_pos q hq).ne'
  have hdy_logV_on : ∀ q ∈ S, dyConformal (fun r => Real.log (V r)) q = dyConformal V q / V q :=
    fun q hq => dir_log_dv (directions 1)
      ((hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)) (hV_pos q hq).ne'
  have hdx_k_on : ∀ q ∈ S, dxConformal k q = dxConformal a q + dxConformal V q / V q := by
    intro q hq
    have haq := (ha2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hVq := (hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hlogVq : DifferentiableAt ℝ (fun r => Real.log (V r)) q :=
      hVq.log (hV_pos q hq).ne'
    unfold dxConformal k
    rw [directional_add_real (directions 0) haq hlogVq]
    exact congrArg (dxConformal a q + ·) (hdx_logV_on q hq)
  have hdy_k_on : ∀ q ∈ S, dyConformal k q = dyConformal a q + dyConformal V q / V q := by
    intro q hq
    have haq := (ha2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hVq := (hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hlogVq : DifferentiableAt ℝ (fun r => Real.log (V r)) q :=
      hVq.log (hV_pos q hq).ne'
    unfold dyConformal k
    rw [directional_add_real (directions 1) haq hlogVq]
    exact congrArg (dyConformal a q + ·) (hdy_logV_on q hq)
  have hdx_u_on : ∀ q ∈ S, dxConformal u q = 2 * (dxConformal V q / V q) := by
    intro q hq
    have hVq := (hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    unfold dxConformal u
    rw [dir_const_mul_dv (directions 0) 2 (hVq.log (hV_pos q hq).ne')]
    exact congrArg (2 * ·) (hdx_logV_on q hq)
  have hdy_u_on : ∀ q ∈ S, dyConformal u q = 2 * (dyConformal V q / V q) := by
    intro q hq
    have hVq := (hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    unfold dyConformal u
    rw [dir_const_mul_dv (directions 1) 2 (hVq.log (hV_pos q hq).ne')]
    exact congrArg (2 * ·) (hdy_logV_on q hq)
  have hdx_rho_on : ∀ q ∈ S, dxConformal ρ q = dxConformal U q * V q + U q * dxConformal V q :=
    fun q hq => directional_mul_real (directions 0)
      ((hU2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ((hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
  have hdy_rho_on : ∀ q ∈ S, dyConformal ρ q = dyConformal U q * V q + U q * dyConformal V q :=
    fun q hq => directional_mul_real (directions 1)
      ((hU2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
      ((hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide))
  -- Second derivatives of k and ρ at p:
  have hadx : DifferentiableAt ℝ (dxConformal a) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) (ha2.contDiffAt hnh)).differentiableAt (by decide)
  have hady : DifferentiableAt ℝ (dyConformal a) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) (ha2.contDiffAt hnh)).differentiableAt (by decide)
  have hdxx_k : dxConformal (dxConformal k) p =
      dxConformal (dxConformal a) p +
        (dxConformal (dxConformal V) p * V p - (dxConformal V p) ^ 2) / (V p) ^ 2 := by
    have hev : dxConformal k =ᶠ[𝓝 p] fun q => dxConformal a q + dxConformal V q / V q :=
      Filter.eventually_of_mem hnh hdx_k_on
    change directional (directions 0) (dxConformal k) p = _
    rw [directional_congr (directions 0) hev,
        directional_add_real (directions 0) hadx (diffAt_div_dv hVdx hVd hVp.ne'),
        dir_div_dv (directions 0) hVdx hVd hVp.ne']
    unfold dxConformal; ring
  have hdyy_k : dyConformal (dyConformal k) p =
      dyConformal (dyConformal a) p +
        (dyConformal (dyConformal V) p * V p - (dyConformal V p) ^ 2) / (V p) ^ 2 := by
    have hev : dyConformal k =ᶠ[𝓝 p] fun q => dyConformal a q + dyConformal V q / V q :=
      Filter.eventually_of_mem hnh hdy_k_on
    change directional (directions 1) (dyConformal k) p = _
    rw [directional_congr (directions 1) hev,
        directional_add_real (directions 1) hady (diffAt_div_dv hVdy hVd hVp.ne'),
        dir_div_dv (directions 1) hVdy hVd hVp.ne']
    unfold dyConformal; ring
  have hdxx_rho : dxConformal (dxConformal ρ) p =
      dxConformal (dxConformal U) p * V p + 2 * dxConformal U p * dxConformal V p +
        U p * dxConformal (dxConformal V) p := by
    have hev : dxConformal ρ =ᶠ[𝓝 p] fun q => dxConformal U q * V q + U q * dxConformal V q :=
      Filter.eventually_of_mem hnh hdx_rho_on
    change directional (directions 0) (dxConformal ρ) p = _
    rw [directional_congr (directions 0) hev,
        directional_add_real (directions 0) (hUdx.fun_mul hVd) (hUd.fun_mul hVdx),
        directional_mul_real (directions 0) hUdx hVd,
        directional_mul_real (directions 0) hUd hVdx]
    unfold dxConformal; ring
  have hdyy_rho : dyConformal (dyConformal ρ) p =
      dyConformal (dyConformal U) p * V p + 2 * dyConformal U p * dyConformal V p +
        U p * dyConformal (dyConformal V) p := by
    have hev : dyConformal ρ =ᶠ[𝓝 p] fun q => dyConformal U q * V q + U q * dyConformal V q :=
      Filter.eventually_of_mem hnh hdy_rho_on
    change directional (directions 1) (dyConformal ρ) p = _
    rw [directional_congr (directions 1) hev,
        directional_add_real (directions 1) (hUdy.fun_mul hVd) (hUd.fun_mul hVdy),
        directional_mul_real (directions 1) hUdy hVd,
        directional_mul_real (directions 1) hUd hVdy]
    unfold dyConformal; ring
  have hdxy_rho : dxConformal (dyConformal ρ) p =
      dxConformal (dyConformal U) p * V p + dxConformal U p * dyConformal V p +
        dyConformal U p * dxConformal V p + U p * dxConformal (dyConformal V) p := by
    have hev : dyConformal ρ =ᶠ[𝓝 p] fun q => dyConformal U q * V q + U q * dyConformal V q :=
      Filter.eventually_of_mem hnh hdy_rho_on
    change directional (directions 0) (dyConformal ρ) p = _
    rw [directional_congr (directions 0) hev,
        directional_add_real (directions 0) (hUdy.fun_mul hVd) (hUd.fun_mul hVdy),
        directional_mul_real (directions 0) hUdy hVd,
        directional_mul_real (directions 0) hUd hVdy]
    unfold dxConformal dyConformal; ring
  -- Divergence expansions for EL_u and EL_Y:
  have hdiv_u : conformalDiv μ ρ u p =
      2 * (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p + U p * dxConformal (dxConformal V) p) +
        (dyConformal U p * dyConformal V p + U p * dyConformal (dyConformal V) p)) := by
    have hev_x : (fun q => ρ q * dxConformal u q) =ᶠ[𝓝 p] fun q => 2 * (U q * dxConformal V q) := by
      filter_upwards [hnh] with q hq
      dsimp only [ρ]
      rw [hdx_u_on q hq]
      have hVne := (hV_pos q hq).ne'
      field_simp [hVne]
    have hev_y : (fun q => ρ q * dyConformal u q) =ᶠ[𝓝 p] fun q => 2 * (U q * dyConformal V q) := by
      filter_upwards [hnh] with q hq
      dsimp only [ρ]
      rw [hdy_u_on q hq]
      have hVne := (hV_pos q hq).ne'
      field_simp [hVne]
    unfold conformalDiv
    change μ⁻¹ ^ 2 * directional (directions 0) (fun q => ρ q * dxConformal u q) p +
      directional (directions 1) (fun q => ρ q * dyConformal u q) p = _
    rw [directional_congr (directions 0) hev_x,
        directional_congr (directions 1) hev_y,
        dir_const_mul_dv (directions 0) 2 (hUd.fun_mul hVdx),
        dir_const_mul_dv (directions 1) 2 (hUd.fun_mul hVdy),
        directional_mul_real (directions 0) hUd hVdx,
        directional_mul_real (directions 1) hUd hVdy]
    unfold dxConformal dyConformal; ring
  have hdiv_Y : conformalDiv μ (fun q => ρ q * Real.exp (-(2 * u q))) Y p =
      conformalEqY μ U V Y p := by
    have hev_x : (fun q => (ρ q * Real.exp (-(2 * u q))) * dxConformal Y q) =ᶠ[𝓝 p]
        fun q => (U q / (V q) ^ 3) * dxConformal Y q := by
      filter_upwards [hnh] with q hq
      dsimp only [ρ]
      rw [hexp_m2u q hq]
      have hVne := (hV_pos q hq).ne'
      field_simp [hVne]
    have hev_y : (fun q => (ρ q * Real.exp (-(2 * u q))) * dyConformal Y q) =ᶠ[𝓝 p]
        fun q => (U q / (V q) ^ 3) * dyConformal Y q := by
      filter_upwards [hnh] with q hq
      dsimp only [ρ]
      rw [hexp_m2u q hq]
      have hVne := (hV_pos q hq).ne'
      field_simp [hVne]
    unfold conformalEqY conformalDiv
    change μ⁻¹ ^ 2 * directional (directions 0) (fun q => (ρ q * Real.exp (-(2 * u q))) * dxConformal Y q) p +
      directional (directions 1) (fun q => (ρ q * Real.exp (-(2 * u q))) * dyConformal Y q) p =
      μ⁻¹ ^ 2 * directional (directions 0) (fun q => (U q / (V q) ^ 3) * dxConformal Y q) p +
        directional (directions 1) (fun q => (U q / (V q) ^ 3) * dyConformal Y q) p
    rw [directional_congr (directions 0) hev_x,
        directional_congr (directions 1) hev_y]
  have hρ2 : ContDiffAt ℝ 2 ρ p := (hU2.contDiffAt hnh).mul (hV2.contDiffAt hnh)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) routhianConstraintC = conformalEqA + conformalEqV / V
    unfold routhianConstraintC conformalEqA conformalEqV conformalLaplacian conformalDot
    rw [hexp_2ku p hp, hexp_m2u p hp, hdxx_k, hdyy_k, hdx_u_on p hp, hdy_u_on p hp]
    have hU_ne := hUp.ne'
    have hV_ne := hVp.ne'
    field_simp [hU_ne, hV_ne]
    ring
  · -- (2) routhianELk = -(U * conformalEqV + V * conformalEqU)
    unfold routhianELk conformalEqV conformalEqU conformalLaplacian conformalDot
    rw [hexp_2ku p hp, hdxx_rho, hdyy_rho]
    dsimp only [ρ]
    have hU_ne := hUp.ne'
    have hV_ne := hVp.ne'
    field_simp [hU_ne, hV_ne]
    ring
  · -- (3) routhianELu = U * conformalEqV
    unfold routhianELu conformalEqV conformalLaplacian conformalDot
    rw [hdiv_u, hexp_2ku p hp, hexp_m2u p hp]
    dsimp only [ρ]
    have hU_ne := hUp.ne'
    have hV_ne := hVp.ne'
    field_simp [hU_ne, hV_ne]
    ring
  · -- (4) routhianELY = (1 / 2) * conformalEqY
    unfold routhianELY
    rw [hdiv_Y]
  · -- (5) routhianQuadraticDiffQ = -(1/4) (virasoroSym + i * virasoroIm)
    unfold routhianQuadraticDiffQ virasoroSym virasoroIm
    rw [dz_dz_ofReal_eq μ hρ2,
        dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal,
        hexp_m2u p hp, hdxx_rho, hdyy_rho, hdxy_rho,
        hdx_rho_on p hp, hdy_rho_on p hp,
        hdx_k_on p hp, hdy_k_on p hp,
        hdx_u_on p hp, hdy_u_on p hp]
    dsimp only [ρ]
    have hV_ne : (V p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hVp.ne'
    have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
    push_cast
    field_simp [hV_ne, hμ_ne]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-! ### 3. Off-Shell Dual Variational Noether Identity (`∂̄_μ 𝒬 = 0` on Euler–Lagrange Solutions) -/

/-- **Off-Shell Dual Variational Noether Cauchy–Riemann Identity**:
For any `C³` multiplier `ρ` and `C²` Routhian fields `(k, u, Y)` on an open set `S` (`μ ≠ 0`),
`∂̄_μ 𝒬` is an exact linear combination of `∂_μ E_k` and `(E_k, C_{1/2}, E_u, E_Y)`:
`∂̄_μ 𝒬 = -(1 / 4) ∂_μ E_k + (1 / 2) ((∂_μ k) E_k - (∂_μ ρ) C_{1/2} + (∂_μ u) E_u + (∂_μ Y) E_Y)`.
Consequently, any critical point of the fixed-modulus action `𝓛_ℓ` (`E_k = C_{1/2} = E_u = E_Y = 0`)
automatically has `∂̄_μ 𝒬 = 0` (`𝒬(z) dz²` is a holomorphic quadratic differential!). -/
public theorem dbar_routhianQuadraticDiffQ_noether_identity
    {μ Λ : ℝ} (hμ : μ ≠ 0) {S : Set OrbitPlane} (hO : IsOpen S)
    {ρ k u Y : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ S)
    (hρ3 : ContDiffOn ℝ 3 ρ S) (hk2 : ContDiffOn ℝ 2 k S)
    (hu2 : ContDiffOn ℝ 2 u S) (hY2 : ContDiffOn ℝ 2 Y S) :
    dbarConformal μ (routhianQuadraticDiffQ μ ρ k u Y) p =
      -(1 / 4 : ℂ) * dzConformal μ (fun q => (routhianELk μ Λ ρ k u q : ℂ)) p +
        (1 / 2 : ℂ) *
          (dzConformal μ (fun q => (k q : ℂ)) p * (routhianELk μ Λ ρ k u p : ℂ) -
            dzConformal μ (fun q => (ρ q : ℂ)) p * (routhianConstraintC μ Λ k u Y p : ℂ) +
            dzConformal μ (fun q => (u q : ℂ)) p * (routhianELu μ Λ ρ k u Y p : ℂ) +
            dzConformal μ (fun q => (Y q : ℂ)) p * (routhianELY μ ρ u Y p : ℂ)) := by
  have hnh : S ∈ 𝓝 p := hO.mem_nhds hp
  have hρc3 : ContDiffAt ℝ 3 ρ p := hρ3.contDiffAt hnh
  have hρc2 : ContDiffAt ℝ 2 ρ p := hρc3.of_le (by norm_num)
  have hkc2 : ContDiffAt ℝ 2 k p := hk2.contDiffAt hnh
  have huc2 : ContDiffAt ℝ 2 u p := hu2.contDiffAt hnh
  have hYc2 : ContDiffAt ℝ 2 Y p := hY2.contDiffAt hnh
  have hρd : DifferentiableAt ℝ ρ p := hρc2.differentiableAt (by decide)
  have hkd : DifferentiableAt ℝ k p := hkc2.differentiableAt (by decide)
  have hud : DifferentiableAt ℝ u p := huc2.differentiableAt (by decide)
  have hYd : DifferentiableAt ℝ Y p := hYc2.differentiableAt (by decide)
  -- Commute `dbar (dz (dz ρ)) = dz (dz (dbar ρ)) = (1/4) dz (Δ_μ ρ)` using 3rd-order smoothness of ρ:
  have hdz_ρ_c2 :
      ContDiffAt ℝ 2 (fun q => (dzConformal μ (fun r => (ρ r : ℂ)) q).re) p ∧
      ContDiffAt ℝ 2 (fun q => (dzConformal μ (fun r => (ρ r : ℂ)) q).im) p := by
    have hre : (fun q => (dzConformal μ (fun r => (ρ r : ℂ)) q).re) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal ρ q) := by
      ext q; rw [dzConformal_ofReal]
      simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    have him : (fun q => (dzConformal μ (fun r => (ρ r : ℂ)) q).im) =
        fun q => -(1 / 2) * dyConformal ρ q := by
      ext q; rw [dzConformal_ofReal]
      simp [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre, him]
    exact ⟨contDiffAt_const.mul (contDiffAt_const.mul (dir_contDiffAt_dv (k := 2) (directions 0) hρc3)),
           contDiffAt_const.mul (dir_contDiffAt_dv (k := 2) (directions 1) hρc3)⟩
  have hdbar_dzdzρ :
      dbarConformal μ (dzConformal μ (dzConformal μ (fun q => (ρ q : ℂ)))) p =
        (1 / 4 : ℂ) * dzConformal μ (fun q => (conformalLaplacian μ ρ q : ℂ)) p := by
    rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ hdz_ρ_c2.1 hdz_ρ_c2.2]
    have hev : dbarConformal μ (dzConformal μ (fun r => (ρ r : ℂ))) =ᶠ[𝓝 p]
        fun q => (1 / 4 : ℂ) * (conformalLaplacian μ ρ q : ℂ) := by
      filter_upwards [hnh] with q hq
      have hρq2 : ContDiffAt ℝ 2 ρ q := (hρ3.contDiffAt (hO.mem_nhds hq)).of_le (by norm_num)
      have hcre : ContDiffAt ℝ 2 (fun r => ((ρ r : ℂ)).re) q := hρq2
      have hcim : ContDiffAt ℝ 2 (fun r => ((ρ r : ℂ)).im) q := by
        change ContDiffAt ℝ 2 (fun _ => (0 : ℝ)) q; exact contDiffAt_const
      rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ hcre hcim,
          dzConformal_dbarConformal_eq_quarter_laplacian μ hcre hcim]
      have hlap0 : conformalLaplacian μ (fun _ : OrbitPlane => (0 : ℝ)) q = 0 :=
        conformalLaplacian_const_dv μ 0 q
      change (1 / 4 : ℂ) * ((conformalLaplacian μ ρ q : ℂ) +
        Complex.I * (conformalLaplacian μ (fun _ => (0 : ℝ)) q : ℂ)) = _
      rw [hlap0]; simp
    have hLap_diff : ComplexDiffAt (fun q => (conformalLaplacian μ ρ q : ℂ)) p := by
      have hd1 : DifferentiableAt ℝ (dxConformal (dxConformal ρ)) p :=
        (dir_contDiffAt_dv (k := 1) (directions 0)
          (dir_contDiffAt_dv (k := 2) (directions 0) hρc3)).differentiableAt (by decide)
      have hd2 : DifferentiableAt ℝ (dyConformal (dyConformal ρ)) p :=
        (dir_contDiffAt_dv (k := 1) (directions 1)
          (dir_contDiffAt_dv (k := 2) (directions 1) hρc3)).differentiableAt (by decide)
      exact ComplexDiffAt.ofReal (((differentiableAt_const (μ⁻¹ ^ 2)).fun_mul hd1).fun_add hd2)
    rw [dzConformal_congr_dv μ hev]
    exact dzConformal_const_mul μ (1 / 4 : ℂ) hLap_diff
  -- Differentiability of real-valued Wirtinger building blocks at p:
  have hCD_dz : ∀ {f : OrbitPlane → ℝ}, ContDiffAt ℝ 2 f p →
      ComplexDiffAt (dzConformal μ (fun q => (f q : ℂ))) p := fun hf2 =>
    ComplexDiffAt_dz_of_contDiffAt2 μ hf2 (by
      change ContDiffAt ℝ 2 (fun _ => (0 : ℝ)) p; exact contDiffAt_const)
  have hdbar_dz_real : ∀ {f : OrbitPlane → ℝ}, ContDiffAt ℝ 2 f p →
      dbarConformal μ (dzConformal μ (fun q => (f q : ℂ))) p =
        (1 / 4 : ℂ) * (conformalLaplacian μ f p : ℂ) := by
    intro f hf2
    have hcim : ContDiffAt ℝ 2 (fun _ : OrbitPlane => (0 : ℝ)) p := contDiffAt_const
    rw [dbarConformal_dzConformal_eq_dzConformal_dbarConformal μ hf2 hcim,
        dzConformal_dbarConformal_eq_quarter_laplacian μ hf2 hcim]
    have hlap0 : conformalLaplacian μ (fun _ : OrbitPlane => (0 : ℝ)) p = 0 :=
      conformalLaplacian_const_dv μ 0 p
    change (1 / 4 : ℂ) * ((conformalLaplacian μ f p : ℂ) +
      Complex.I * (conformalLaplacian μ (fun _ => (0 : ℝ)) p : ℂ)) = _
    rw [hlap0]; simp
  -- Expand dbar(Q) via ComplexDiffAt product/sum rules:
  have hCD_dzρ := hCD_dz hρc2
  have hCD_dzk := hCD_dz hkc2
  have hCD_dzu := hCD_dz huc2
  have hCD_dzY := hCD_dz hYc2
  have hm2u_diff : DifferentiableAt ℝ (fun q => -(2 * u q)) p :=
    ((differentiableAt_const (2 : ℝ)).fun_mul hud).fun_neg
  have hCD_exp_m2u : ComplexDiffAt (fun q => (Real.exp (-(2 * u q)) : ℂ)) p :=
    ComplexDiffAt.ofReal (Real.differentiable_exp.differentiableAt.comp p hm2u_diff)
  have hCD_dzdzρ : ComplexDiffAt (dzConformal μ (dzConformal μ (fun q => (ρ q : ℂ)))) p :=
    ComplexDiffAt_dz_of_contDiffAt2 μ hdz_ρ_c2.1 hdz_ρ_c2.2
  have hCD_u2 : ComplexDiffAt (fun q => (dzConformal μ (fun r => (u r : ℂ)) q) ^ 2) p := by
    have h : (fun q => (dzConformal μ (fun r => (u r : ℂ)) q) ^ 2) =
        fun q => dzConformal μ (fun r => (u r : ℂ)) q * dzConformal μ (fun r => (u r : ℂ)) q :=
      funext fun _ => sq _
    rw [h]
    exact hCD_dzu.mul hCD_dzu
  have hCD_Y2 : ComplexDiffAt (fun q => (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2) p := by
    have h : (fun q => (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2) =
        fun q => dzConformal μ (fun r => (Y r : ℂ)) q * dzConformal μ (fun r => (Y r : ℂ)) q :=
      funext fun _ => sq _
    rw [h]
    exact hCD_dzY.mul hCD_dzY
  have hCD_expY2 : ComplexDiffAt
      (fun q => (Real.exp (-(2 * u q)) : ℂ) * (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2) p :=
    hCD_exp_m2u.mul hCD_Y2
  have hCD_inner : ComplexDiffAt
      (fun q => (dzConformal μ (fun r => (u r : ℂ)) q) ^ 2 +
        (Real.exp (-(2 * u q)) : ℂ) * (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2) p :=
    hCD_u2.add hCD_expY2
  have hCD_ρ : ComplexDiffAt (fun q => (ρ q : ℂ)) p := ComplexDiffAt.ofReal hρd
  have hCD_ρ_inner : ComplexDiffAt
      (fun q => (ρ q : ℂ) * ((dzConformal μ (fun r => (u r : ℂ)) q) ^ 2 +
        (Real.exp (-(2 * u q)) : ℂ) * (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2)) p :=
    hCD_ρ.mul hCD_inner
  -- Compute dbar(Q) term by term:
  have hQ_eq : routhianQuadraticDiffQ μ ρ k u Y =
      fun q => (dzConformal μ (dzConformal μ (fun r => (ρ r : ℂ))) q -
        (2 : ℂ) * (dzConformal μ (fun r => (ρ r : ℂ)) q * dzConformal μ (fun r => (k r : ℂ)) q)) +
        (1 / 2 : ℂ) * ((ρ q : ℂ) * ((dzConformal μ (fun r => (u r : ℂ)) q) ^ 2 +
          (Real.exp (-(2 * u q)) : ℂ) * (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2)) := by
    ext q; unfold routhianQuadraticDiffQ; ring
  have hCD_prod_ρk : ComplexDiffAt
      (fun q => dzConformal μ (fun r => (ρ r : ℂ)) q * dzConformal μ (fun r => (k r : ℂ)) q) p :=
    hCD_dzρ.mul hCD_dzk
  have hCD_2prod_ρk : ComplexDiffAt
      (fun q => (2 : ℂ) * (dzConformal μ (fun r => (ρ r : ℂ)) q * dzConformal μ (fun r => (k r : ℂ)) q)) p :=
    (ComplexDiffAt.const (2 : ℂ) p).mul hCD_prod_ρk
  have hCD_3 : ComplexDiffAt
      (fun q => (1 / 2 : ℂ) * ((ρ q : ℂ) * ((dzConformal μ (fun r => (u r : ℂ)) q) ^ 2 +
        (Real.exp (-(2 * u q)) : ℂ) * (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2))) p :=
    (ComplexDiffAt.const (1 / 2 : ℂ) p).mul hCD_ρ_inner
  rw [hQ_eq,
      dbarConformal_add μ (hCD_dzdzρ.sub hCD_2prod_ρk) hCD_3,
      dbarConformal_sub μ hCD_dzdzρ hCD_2prod_ρk,
      hdbar_dzdzρ,
      dbarConformal_const_mul μ (2 : ℂ) hCD_prod_ρk,
      dbarConformal_mul μ hCD_dzρ hCD_dzk,
      dbarConformal_const_mul μ (1 / 2 : ℂ) hCD_ρ_inner,
      dbarConformal_mul μ hCD_ρ hCD_inner,
      dbarConformal_add μ hCD_u2 hCD_expY2,
      dbarConformal_mul μ hCD_exp_m2u hCD_Y2,
      show dbarConformal μ (fun q => (dzConformal μ (fun r => (u r : ℂ)) q) ^ 2) p =
        2 * dzConformal μ (fun r => (u r : ℂ)) p *
          dbarConformal μ (dzConformal μ (fun r => (u r : ℂ))) p by
        have h : (fun q => (dzConformal μ (fun r => (u r : ℂ)) q) ^ 2) =
            fun q => dzConformal μ (fun r => (u r : ℂ)) q * dzConformal μ (fun r => (u r : ℂ)) q :=
          funext fun _ => sq _
        rw [h, dbarConformal_mul μ hCD_dzu hCD_dzu]; ring,
      show dbarConformal μ (fun q => (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2) p =
        2 * dzConformal μ (fun r => (Y r : ℂ)) p *
          dbarConformal μ (dzConformal μ (fun r => (Y r : ℂ))) p by
        have h : (fun q => (dzConformal μ (fun r => (Y r : ℂ)) q) ^ 2) =
            fun q => dzConformal μ (fun r => (Y r : ℂ)) q * dzConformal μ (fun r => (Y r : ℂ)) q :=
          funext fun _ => sq _
        rw [h, dbarConformal_mul μ hCD_dzY hCD_dzY]; ring,
      hdbar_dz_real hρc2, hdbar_dz_real hkc2, hdbar_dz_real huc2, hdbar_dz_real hYc2,
      dbarConformal_exp_ofReal μ hm2u_diff]
  -- Also expand `dzConformal μ (fun q => (routhianELk μ Λ ρ k u q : ℂ)) p` and `conformalDiv` terms:
  have hELk_dz :
      dzConformal μ (fun q => (routhianELk μ Λ ρ k u q : ℂ)) p =
        -dzConformal μ (fun q => (conformalLaplacian μ ρ q : ℂ)) p -
          2 * (Λ : ℂ) * (Real.exp (2 * k p - u p) : ℂ) *
            (dzConformal μ (fun q => (ρ q : ℂ)) p +
              (ρ p : ℂ) * (2 * dzConformal μ (fun q => (k q : ℂ)) p -
                dzConformal μ (fun q => (u q : ℂ)) p)) := by
    have hLap_d : DifferentiableAt ℝ (conformalLaplacian μ ρ) p := by
      have hd1 : DifferentiableAt ℝ (dxConformal (dxConformal ρ)) p :=
        (dir_contDiffAt_dv (k := 1) (directions 0)
          (dir_contDiffAt_dv (k := 2) (directions 0) hρc3)).differentiableAt (by decide)
      have hd2 : DifferentiableAt ℝ (dyConformal (dyConformal ρ)) p :=
        (dir_contDiffAt_dv (k := 1) (directions 1)
          (dir_contDiffAt_dv (k := 2) (directions 1) hρc3)).differentiableAt (by decide)
      exact ((differentiableAt_const (μ⁻¹ ^ 2)).fun_mul hd1).fun_add hd2
    have h2k_d : DifferentiableAt ℝ (fun q => 2 * k q) p :=
      (differentiableAt_const (2 : ℝ)).fun_mul hkd
    have h2ku_d : DifferentiableAt ℝ (fun q => 2 * k q - u q) p := h2k_d.fun_sub hud
    have hexp_d : DifferentiableAt ℝ (fun q => Real.exp (2 * k q - u q)) p :=
      Real.differentiable_exp.differentiableAt.comp p h2ku_d
    unfold routhianELk
    rw [dzConformal_ofReal,
        show (fun q => -conformalLaplacian μ ρ q - 2 * Λ * ρ q * Real.exp (2 * k q - u q)) =
          fun q => -conformalLaplacian μ ρ q - (2 * Λ) * (ρ q * Real.exp (2 * k q - u q)) by
          ext q; ring]
    unfold dxConformal dyConformal
    rw [directional_sub_real (directions 0) hLap_d.fun_neg
          ((differentiableAt_const (2 * Λ)).fun_mul (hρd.fun_mul hexp_d)),
        directional_sub_real (directions 1) hLap_d.fun_neg
          ((differentiableAt_const (2 * Λ)).fun_mul (hρd.fun_mul hexp_d)),
        dir_neg_dv (directions 0), dir_neg_dv (directions 1),
        dir_const_mul_dv (directions 0) (2 * Λ) (hρd.fun_mul hexp_d),
        dir_const_mul_dv (directions 1) (2 * Λ) (hρd.fun_mul hexp_d),
        directional_mul_real (directions 0) hρd hexp_d,
        directional_mul_real (directions 1) hρd hexp_d,
        dir_exp_dv (directions 0) h2ku_d,
        dir_exp_dv (directions 1) h2ku_d,
        directional_sub_real (directions 0) h2k_d hud,
        directional_sub_real (directions 1) h2k_d hud,
        dir_const_mul_dv (directions 0) 2 hkd,
        dir_const_mul_dv (directions 1) 2 hkd]
    rw [dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal, dzConformal_ofReal]
    unfold dxConformal dyConformal
    push_cast; ring
  have hdbar_m2u :
      dbarConformal μ (fun q => ((-(2 * u q) : ℝ) : ℂ)) p =
        -2 * dbarConformal μ (fun q => (u q : ℂ)) p := by
    rw [dbarConformal_ofReal, dbarConformal_ofReal]
    unfold dxConformal dyConformal
    rw [dir_neg_dv (directions 0), dir_neg_dv (directions 1),
        dir_const_mul_dv (directions 0) 2 hud,
        dir_const_mul_dv (directions 1) 2 hud]
    push_cast; ring
  have hdiv_u_expand :
      conformalDiv μ ρ u p =
        conformalDot μ ρ u p + ρ p * conformalLaplacian μ u p := by
    have hudx : DifferentiableAt ℝ (dxConformal u) p :=
      (dir_contDiffAt_dv (k := 1) (directions 0) huc2).differentiableAt (by decide)
    have hudy : DifferentiableAt ℝ (dyConformal u) p :=
      (dir_contDiffAt_dv (k := 1) (directions 1) huc2).differentiableAt (by decide)
    unfold conformalDiv
    change μ⁻¹ ^ 2 * directional (directions 0) (fun q => ρ q * dxConformal u q) p +
      directional (directions 1) (fun q => ρ q * dyConformal u q) p = _
    rw [directional_mul_real (directions 0) hρd hudx,
        directional_mul_real (directions 1) hρd hudy]
    unfold conformalDot conformalLaplacian dxConformal dyConformal
    ring
  have hdiv_Y_expand :
      conformalDiv μ (fun q => ρ q * Real.exp (-(2 * u q))) Y p =
        Real.exp (-(2 * u p)) *
          (conformalDot μ ρ Y p - 2 * ρ p * conformalDot μ u Y p +
            ρ p * conformalLaplacian μ Y p) := by
    have hYdx : DifferentiableAt ℝ (dxConformal Y) p :=
      (dir_contDiffAt_dv (k := 1) (directions 0) hYc2).differentiableAt (by decide)
    have hYdy : DifferentiableAt ℝ (dyConformal Y) p :=
      (dir_contDiffAt_dv (k := 1) (directions 1) hYc2).differentiableAt (by decide)
    have hexpu : DifferentiableAt ℝ (fun q => Real.exp (-(2 * u q))) p :=
      Real.differentiable_exp.differentiableAt.comp p hm2u_diff
    unfold conformalDiv
    change μ⁻¹ ^ 2 * directional (directions 0) (fun q => (ρ q * Real.exp (-(2 * u q))) * dxConformal Y q) p +
      directional (directions 1) (fun q => (ρ q * Real.exp (-(2 * u q))) * dyConformal Y q) p = _
    rw [directional_mul_real (directions 0) (hρd.fun_mul hexpu) hYdx,
        directional_mul_real (directions 1) (hρd.fun_mul hexpu) hYdy,
        directional_mul_real (directions 0) hρd hexpu,
        directional_mul_real (directions 1) hρd hexpu,
        dir_exp_dv (directions 0) hm2u_diff,
        dir_exp_dv (directions 1) hm2u_diff,
        dir_neg_dv (directions 0), dir_neg_dv (directions 1),
        dir_const_mul_dv (directions 0) 2 hud,
        dir_const_mul_dv (directions 1) 2 hud]
    unfold conformalDot conformalLaplacian dxConformal dyConformal
    ring
  rw [hELk_dz, hdbar_m2u]
  unfold routhianELk routhianConstraintC routhianELu routhianELY
  rw [hdiv_u_expand, hdiv_Y_expand]
  unfold conformalDot
  simp_rw [dzConformal_ofReal, dbarConformal_ofReal]
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring
  push_cast
  field_simp [hμ_ne]
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

end TruthMines.Results.KerrDeSitterUniqueness
