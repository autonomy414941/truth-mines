module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-Spin Dual Routhian Variational Principle (`𝒬_{z̄} = 0` Noether Identity & `k`-Elimination Concavity) and Concrete Static Nariai Two-Horizon Satisfiability Witness

Establishes two foundational pieces for `TruthMines.Results.KerrDeSitterUniqueness`:

1. **All-Spin Dual Routhian Variational Principle**:
   - Exact equivalence (`routhian_euler_lagrange_and_virasoro_equivalence`) between the conformal
     Einstein equations `(conformalEqV, conformalEqU, conformalEqY, conformalEqA)` and the four
     Routhian multiplier Euler–Lagrange residuals `(routhianConstraintC, routhianELk, routhianELu,
     routhianELY)` under `ρ = U V`, `k = a + ln V`, `u = 2 ln V`, together with the exact
     Virasoro stress-energy identification
     `routhianQuadraticDiffQ μ ρ k u Y = -(1 / 4) (virasoroSym + i · virasoroIm)`.
   - Exact off-shell Noether Cauchy–Riemann identity (`dbar_routhianQuadraticDiffQ_noether_identity`)
     on any open domain `S` and **any trial conformal modulus `μ ≠ 0`**:
     `∂̄_μ 𝒬 = -(1 / 4) ∂_μ E_k + (1 / 2) ((∂_μ k) E_k - (∂_μ ρ) C_{1/2} + (∂_μ u) E_u + (∂_μ Y) E_Y)`,
     so every critical point `(E_k, C_{1/2}, E_u, E_Y) = 0` has holomorphic quadratic differential
     `∂̄_μ 𝒬 = 0` prior to imposing Virasoro.
   - Exact global pointwise `k`-maximization and Bregman concavity gap
     (`dual_functional_pointwise_k_maximization`) for the linear-in-`k` multiplier density
     `q k - Λ ρ e^{2k - u}` (`q = -Δ_μ ρ > 0`).

2. **Concrete Non-Vacuity Witness for `SmoothTwoHorizonConformalEinstein`**:
   - Proves (`staticNariai_smoothTwoHorizon_witness`) that for every `0 < Λ`, Static Nariai
     (`μ = 1`, `U = Λ^{-1/2} sin x`, `V = Λ^{-1/2} sin y`, `a = -(1/2) ln Λ`, `Y = 0`, `lam = 0`)
     satisfies `SmoothTwoHorizonConformalEinstein 1 Λ U V a 0 0`, has strut-free `2π`-periodic
     polar axes (`V = e^a sin y`), equal horizon areas `A_b = A_c = 4 π / Λ`, and constant
     self-dual Weyl scalar `E = Λ / 3 > 0`.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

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

private theorem dz_dz_ofReal_eq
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

/-! ### 4. Global Pointwise `k`-Elimination and Strict Bregman Concavity of `𝓛_ℓ` in `k` -/

/-- **Pointwise `k`-Maximization and Strict Bregman Concavity (`Piece A` of `𝒢_ℓ(ρ)`)**:
For any `0 < Λ`, `0 < ρ`, `0 < q` (`q = -Δ_μ ρ`), and `u, k : ℝ`, the multiplier integrand
`q k - Λ ρ e^{2k - u}` achieves its unique global maximum at
`k_star = (1 / 2) u + (1 / 2) ln(q / (2 Λ ρ))`, where `q - 2 Λ ρ e^{2 k_star - u} = 0`,
with exact Bregman concavity gap
`((1/2) q u + (1/2) q (ln(q / (2 Λ ρ)) - 1)) - (q k - Λ ρ e^{2k - u}) = (q / 2) (e^{2(k - k_star)} - 1 - 2(k - k_star)) ≥ 0`
(vanishing if and only if `k = k_star`). -/
public theorem dual_functional_pointwise_k_maximization
    {Λ ρ q : ℝ} (hΛ : 0 < Λ) (hρ : 0 < ρ) (hq : 0 < q) (u k : ℝ) :
    let k_star := (1 / 2) * u + (1 / 2) * Real.log (q / (2 * Λ * ρ))
    let max_val := (1 / 2) * q * u + (1 / 2) * q * (Real.log (q / (2 * Λ * ρ)) - 1)
    q - 2 * Λ * ρ * Real.exp (2 * k_star - u) = 0 ∧
    q * k_star - Λ * ρ * Real.exp (2 * k_star - u) = max_val ∧
    max_val - (q * k - Λ * ρ * Real.exp (2 * k - u)) =
      (q / 2) * (Real.exp (2 * (k - k_star)) - (1 + 2 * (k - k_star))) ∧
    q * k - Λ * ρ * Real.exp (2 * k - u) ≤ max_val ∧
    (q * k - Λ * ρ * Real.exp (2 * k - u) = max_val ↔ k = k_star) := by
  dsimp only
  set k_star := (1 / 2) * u + (1 / 2) * Real.log (q / (2 * Λ * ρ))
  set max_val := (1 / 2) * q * u + (1 / 2) * q * (Real.log (q / (2 * Λ * ρ)) - 1)
  have h2Λρ : 0 < 2 * Λ * ρ := by positivity
  have hrat_pos : 0 < q / (2 * Λ * ρ) := div_pos hq h2Λρ
  have h2ks_u : 2 * k_star - u = Real.log (q / (2 * Λ * ρ)) := by
    dsimp only [k_star]; ring
  have hexp_ks : Real.exp (2 * k_star - u) = q / (2 * Λ * ρ) := by
    rw [h2ks_u, Real.exp_log hrat_pos]
  have hstat : q - 2 * Λ * ρ * Real.exp (2 * k_star - u) = 0 := by
    rw [hexp_ks]
    have hne : 2 * Λ * ρ ≠ 0 := h2Λρ.ne'
    field_simp [hne]; ring
  have hval_ks : q * k_star - Λ * ρ * Real.exp (2 * k_star - u) = max_val := by
    rw [hexp_ks]
    dsimp only [k_star, max_val]
    have hne : 2 * Λ * ρ ≠ 0 := h2Λρ.ne'
    field_simp [hne]; ring
  have hexp_k : Real.exp (2 * k - u) = (q / (2 * Λ * ρ)) * Real.exp (2 * (k - k_star)) := by
    have hsplit : 2 * k - u = (2 * k_star - u) + 2 * (k - k_star) := by ring
    rw [hsplit, Real.exp_add, hexp_ks]
  have hgap : max_val - (q * k - Λ * ρ * Real.exp (2 * k - u)) =
      (q / 2) * (Real.exp (2 * (k - k_star)) - (1 + 2 * (k - k_star))) := by
    rw [← hval_ks, hexp_k, hexp_ks]
    have hne : 2 * Λ * ρ ≠ 0 := h2Λρ.ne'
    field_simp [hne]; ring
  have hnn : 0 ≤ Real.exp (2 * (k - k_star)) - (1 + 2 * (k - k_star)) := by
    linarith [Real.add_one_le_exp (2 * (k - k_star))]
  have hle : q * k - Λ * ρ * Real.exp (2 * k - u) ≤ max_val := by
    have hprod : 0 ≤ (q / 2) * (Real.exp (2 * (k - k_star)) - (1 + 2 * (k - k_star))) :=
      mul_nonneg (by positivity) hnn
    linarith [hgap]
  refine ⟨hstat, hval_ks, hgap, hle, ?_⟩
  constructor
  · intro heq
    have hz : (q / 2) * (Real.exp (2 * (k - k_star)) - (1 + 2 * (k - k_star))) = 0 := by
      linarith [hgap]
    have hexp_eq1 : Real.exp (2 * (k - k_star)) = 1 + 2 * (k - k_star) := by
      have hq2 : q / 2 ≠ 0 := by positivity
      linarith [(mul_eq_zero.mp hz).resolve_left hq2]
    have h20 : 2 * (k - k_star) = 0 := by
      by_contra hne0
      have hlt : 2 * (k - k_star) + 1 < Real.exp (2 * (k - k_star)) :=
        Real.add_one_lt_exp hne0
      linarith
    linarith
  · intro hk_eq
    rw [hk_eq, hval_ks]

/-! ### 5. Concrete Static Nariai Non-Vacuity Witness for `SmoothTwoHorizonConformalEinstein` -/

private theorem dx_sin_fst (p : OrbitPlane) :
    dxConformal (fun q : OrbitPlane => Real.sin q.1) p = Real.cos p.1 ∧
    dyConformal (fun q : OrbitPlane => Real.sin q.1) p = 0 ∧
    dxConformal (fun q : OrbitPlane => Real.cos q.1) p = -Real.sin p.1 := by
  have hfst : HasFDerivAt (fun q : OrbitPlane => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (fun q : OrbitPlane => Real.sin q.1)
      (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hfst
  have hc : HasFDerivAt (fun q : OrbitPlane => Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hfst
  unfold dxConformal dyConformal directional
  rw [hs.fderiv, hc.fderiv]
  simp [directions, Prolate.radial, Prolate.polar]

private theorem dy_sin_snd (p : OrbitPlane) :
    dxConformal (fun q : OrbitPlane => Real.sin q.2) p = 0 ∧
    dyConformal (fun q : OrbitPlane => Real.sin q.2) p = Real.cos p.2 ∧
    dyConformal (fun q : OrbitPlane => Real.cos q.2) p = -Real.sin p.2 ∧
    dxConformal (fun q : OrbitPlane => Real.cos q.2) p = 0 := by
  have hsnd : HasFDerivAt (fun q : OrbitPlane => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hs : HasFDerivAt (fun q : OrbitPlane => Real.sin q.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hsnd
  have hc : HasFDerivAt (fun q : OrbitPlane => Real.cos q.2)
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hsnd
  unfold dxConformal dyConformal directional
  rw [hs.fderiv, hc.fderiv]
  simp [directions, Prolate.radial, Prolate.polar]

/-- **Concrete Static Nariai Non-Vacuity Witness for `SmoothTwoHorizonConformalEinstein`**:
For every `0 < Λ`, Static Nariai (`dS₂ × S²`, `μ = 1`, `U = Λ^{-1/2} sin x`, `V = Λ^{-1/2} sin y`,
`a = -(1/2) ln Λ`, `Y = 0`, `lam = 0`) satisfies `SmoothTwoHorizonConformalEinstein 1 Λ U V a 0 0`,
has strut-free `2π`-periodic polar axes `V(x, y) = e^{a(x, y)} sin y`, exact horizon areas
`A_b = A_c = 4 π / Λ`, and constant self-dual Weyl scalar `E(p) = Λ / 3 > 0` on `(0, π)²`. -/
public theorem staticNariai_smoothTwoHorizon_witness
    {Λ : ℝ} (hΛ : 0 < Λ) :
    SmoothTwoHorizonConformalEinstein 1 Λ
      (staticNariaiU Λ) (staticNariaiV Λ) (staticNariaiA Λ) (fun _ => 0) (fun _ => 0) ∧
    (∀ p : OrbitPlane,
      staticNariaiV Λ p = Real.exp (staticNariaiA Λ p) * Real.sin p.2) ∧
    horizonAreaFromConformal 0 Real.pi 0 (staticNariaiV Λ) (staticNariaiA Λ) =
      4 * Real.pi / Λ ∧
    horizonAreaFromConformal 0 Real.pi Real.pi (staticNariaiV Λ) (staticNariaiA Λ) =
      4 * Real.pi / Λ ∧
    (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      wirtingerSelfDualWeyl 1 Λ
        (staticNariaiU Λ) (staticNariaiV Λ) (staticNariaiA Λ) (fun _ => 0) p =
        ((Λ / 3 : ℝ) : ℂ)) := by
  let c : ℝ := (Real.sqrt Λ)⁻¹
  have hsqrt_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have hc_pos : 0 < c := inv_pos.mpr hsqrt_pos
  have hc2 : c * c = Λ⁻¹ := by
    dsimp only [c]
    rw [← mul_inv, Real.mul_self_sqrt hΛ.le]
  have hexp_2a : Real.exp (2 * (-(1 / 2) * Real.log Λ)) = Λ⁻¹ := by
    have h : 2 * (-(1 / 2) * Real.log Λ) = -Real.log Λ := by ring
    rw [h, Real.exp_neg, Real.exp_log hΛ]
  have hexp_a : Real.exp (-(1 / 2) * Real.log Λ) = c := by
    have hsq : Real.exp (-(1 / 2) * Real.log Λ) * Real.exp (-(1 / 2) * Real.log Λ) = c * c := by
      rw [← Real.exp_add,
          show -(1 / 2) * Real.log Λ + -(1 / 2) * Real.log Λ = 2 * (-(1 / 2) * Real.log Λ) by ring,
          hexp_2a, hc2]
    exact (mul_self_inj (Real.exp_pos _).le hc_pos.le).mp hsq
  -- Derivatives of staticNariaiU and staticNariaiV everywhere on OrbitPlane:
  have hdiff_sin1 : ∀ p : OrbitPlane, DifferentiableAt ℝ (fun q : OrbitPlane => Real.sin q.1) p :=
    fun p => ((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst).differentiableAt
  have hdiff_cos1 : ∀ p : OrbitPlane, DifferentiableAt ℝ (fun q : OrbitPlane => Real.cos q.1) p :=
    fun p => ((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst).differentiableAt
  have hdiff_sin2 : ∀ p : OrbitPlane, DifferentiableAt ℝ (fun q : OrbitPlane => Real.sin q.2) p :=
    fun p => ((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd).differentiableAt
  have hdiff_cos2 : ∀ p : OrbitPlane, DifferentiableAt ℝ (fun q : OrbitPlane => Real.cos q.2) p :=
    fun p => ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hasFDerivAt_snd).differentiableAt
  have hU_dx : dxConformal (staticNariaiU Λ) = fun p => c * Real.cos p.1 := by
    ext p
    change directional (directions 0) (fun q : OrbitPlane => c * Real.sin q.1) p = c * Real.cos p.1
    rw [dir_const_mul_dv (directions 0) c (hdiff_sin1 p)]
    exact congrArg (c * ·) (dx_sin_fst p).1
  have hU_dy : dyConformal (staticNariaiU Λ) = fun _ => 0 := by
    ext p
    change directional (directions 1) (fun q : OrbitPlane => c * Real.sin q.1) p = 0
    rw [dir_const_mul_dv (directions 1) c (hdiff_sin1 p)]
    rw [show directional (directions 1) (fun q : OrbitPlane => Real.sin q.1) p = 0 from (dx_sin_fst p).2.1,
        mul_zero]
  have hU_dxx : ∀ p, dxConformal (dxConformal (staticNariaiU Λ)) p = -staticNariaiU Λ p := by
    intro p; rw [hU_dx]
    change directional (directions 0) (fun q : OrbitPlane => c * Real.cos q.1) p = -(c * Real.sin p.1)
    rw [dir_const_mul_dv (directions 0) c (hdiff_cos1 p)]
    rw [show directional (directions 0) (fun q : OrbitPlane => Real.cos q.1) p = -Real.sin p.1 from (dx_sin_fst p).2.2]
    ring
  have hV_dx : dxConformal (staticNariaiV Λ) = fun _ => 0 := by
    ext p
    change directional (directions 0) (fun q : OrbitPlane => c * Real.sin q.2) p = 0
    rw [dir_const_mul_dv (directions 0) c (hdiff_sin2 p)]
    rw [show directional (directions 0) (fun q : OrbitPlane => Real.sin q.2) p = 0 from (dy_sin_snd p).1,
        mul_zero]
  have hV_dy : dyConformal (staticNariaiV Λ) = fun p => c * Real.cos p.2 := by
    ext p
    change directional (directions 1) (fun q : OrbitPlane => c * Real.sin q.2) p = c * Real.cos p.2
    rw [dir_const_mul_dv (directions 1) c (hdiff_sin2 p)]
    exact congrArg (c * ·) (dy_sin_snd p).2.1
  have hV_dyy : ∀ p, dyConformal (dyConformal (staticNariaiV Λ)) p = -staticNariaiV Λ p := by
    intro p; rw [hV_dy]
    change directional (directions 1) (fun q : OrbitPlane => c * Real.cos q.2) p = -(c * Real.sin p.2)
    rw [dir_const_mul_dv (directions 1) c (hdiff_cos2 p)]
    rw [show directional (directions 1) (fun q : OrbitPlane => Real.cos q.2) p = -Real.sin p.2 from (dy_sin_snd p).2.2.1]
    ring
  have hV_dxy : ∀ p, dxConformal (dyConformal (staticNariaiV Λ)) p = 0 := by
    intro p; rw [hV_dy]
    change directional (directions 0) (fun q : OrbitPlane => c * Real.cos q.2) p = 0
    rw [dir_const_mul_dv (directions 0) c (hdiff_cos2 p)]
    rw [show directional (directions 0) (fun q : OrbitPlane => Real.cos q.2) p = 0 from (dy_sin_snd p).2.2.2,
        mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) SmoothTwoHorizonConformalEinstein 1 Λ U V a 0 0:
    refine ⟨one_ne_zero, hΛ, univ, (fun _ => c), (fun _ => c), (fun _ => 0), (fun _ => 0), (fun _ => 0),
      isOpen_univ, subset_univ _,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const,
      (fun _ _ => hc_pos), (fun _ _ => hc_pos),
      (fun p _ => by unfold staticNariaiU; dsimp only [c]; ring),
      (fun p _ => by unfold staticNariaiV; dsimp only [c]; ring),
      (fun _ _ => by simp),
      (fun _ _ => by unfold dxConformal; simp [directional_const]),
      (fun _ _ => by unfold dyConformal; simp [directional_const]),
      (fun _ _ => by unfold staticNariaiA dxConformal; simp [directional_const]),
      (fun _ _ => by unfold staticNariaiA dyConformal; simp [directional_const]),
      (fun _ _ => by unfold dxConformal; simp [directional_const]),
      (fun _ _ => by unfold dyConformal; simp [directional_const]),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      (fun _ _ => by unfold staticNariaiA; exact ⟨hexp_a.symm, hexp_a.symm⟩)⟩
    · intro p _
      unfold conformalEqV conformalLaplacian conformalDot staticNariaiA
      rw [hV_dx, hV_dyy p, hU_dy, hexp_2a]
      unfold dxConformal dyConformal
      simp only [directional_const, mul_zero, zero_mul, add_zero, zero_add, zero_div]
      field_simp [hΛ.ne']; ring
    · intro p _
      unfold conformalEqU conformalLaplacian conformalDot staticNariaiA
      rw [hU_dxx p, hU_dy, hV_dx, hexp_2a]
      unfold dxConformal dyConformal
      simp only [directional_const, mul_zero, zero_mul, add_zero, zero_div,
        inv_one, one_pow, one_mul]
      field_simp [hΛ.ne']; ring
    · intro p _
      unfold conformalEqY conformalDiv
      have h0x : dxConformal (fun _ : OrbitPlane => (0 : ℝ)) = fun _ => 0 :=
        funext fun _ => by unfold dxConformal; simp [directional_const]
      have h0y : dyConformal (fun _ : OrbitPlane => (0 : ℝ)) = fun _ => 0 :=
        funext fun _ => by unfold dyConformal; simp [directional_const]
      rw [h0x, h0y]
      simp_rw [mul_zero]
      unfold dxConformal dyConformal
      simp [directional_const]
    · intro p _
      unfold conformalEqA conformalDot
      rw [show conformalLaplacian 1 (staticNariaiA Λ) p = 0 from
        conformalLaplacian_const_dv 1 (-(1 / 2) * Real.log Λ) p, hU_dy, hV_dx]
      unfold dxConformal dyConformal
      simp [directional_const]
    · intro p _
      unfold virasoroSym staticNariaiA
      rw [hU_dxx p, hU_dy, hV_dx, hV_dyy p]
      unfold dxConformal dyConformal
      simp only [directional_const, mul_zero, zero_mul, sub_zero,
        inv_one, one_pow, one_mul, add_zero]
      ring
    · intro p _
      unfold virasoroIm staticNariaiA
      rw [hV_dxy p, hU_dy, hV_dx]
      unfold dxConformal dyConformal
      simp [directional_const]
    · intro p _
      unfold coulombGaugeEq
      rw [conformalLaplacian_const_dv 1 0 p]
      unfold dxConformal dyConformal
      simp [directional_const]
  · -- (2) Strut-free 2π-periodic polar axes: V(p) = exp(a(p)) * sin(p.2)
    intro p
    unfold staticNariaiV staticNariaiA
    rw [hexp_a]
  · -- (3) Horizon area A_b at x = 0 equals 4 π / Λ:
    unfold horizonAreaFromConformal staticNariaiV staticNariaiA
    rw [hexp_a]
    dsimp only [c] at hc2 ⊢
    have hint : (∫ y in (0 : ℝ)..Real.pi, (Real.sqrt Λ)⁻¹ * Real.sin y * (Real.sqrt Λ)⁻¹) = Λ⁻¹ * 2 := by
      have hcongr : (fun y : ℝ => (Real.sqrt Λ)⁻¹ * Real.sin y * (Real.sqrt Λ)⁻¹) =
          fun y => Λ⁻¹ * Real.sin y := by
        ext y; rw [show (Real.sqrt Λ)⁻¹ * Real.sin y * (Real.sqrt Λ)⁻¹ =
          ((Real.sqrt Λ)⁻¹ * (Real.sqrt Λ)⁻¹) * Real.sin y by ring, hc2]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin,
          Real.cos_zero, Real.cos_pi]
      ring
    rw [hint]; field_simp [hΛ.ne']; ring
  · -- (4) Horizon area A_c at x = π equals 4 π / Λ:
    unfold horizonAreaFromConformal staticNariaiV staticNariaiA
    rw [hexp_a]
    dsimp only [c] at hc2 ⊢
    have hint : (∫ y in (0 : ℝ)..Real.pi, (Real.sqrt Λ)⁻¹ * Real.sin y * (Real.sqrt Λ)⁻¹) = Λ⁻¹ * 2 := by
      have hcongr : (fun y : ℝ => (Real.sqrt Λ)⁻¹ * Real.sin y * (Real.sqrt Λ)⁻¹) =
          fun y => Λ⁻¹ * Real.sin y := by
        ext y; rw [show (Real.sqrt Λ)⁻¹ * Real.sin y * (Real.sqrt Λ)⁻¹ =
          ((Real.sqrt Λ)⁻¹ * (Real.sqrt Λ)⁻¹) * Real.sin y by ring, hc2]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_sin,
          Real.cos_zero, Real.cos_pi]
      ring
    rw [hint]; field_simp [hΛ.ne']; ring
  · -- (5) Exact self-dual Weyl scalar E(p) = Λ / 3 on (0, π)²:
    intro p hp
    have hsin1 : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
    have hsin2 : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
    have hsqrtC : (Real.sqrt Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hdzU : dzConformal 1 (fun q => (staticNariaiU Λ q : ℂ)) p / (staticNariaiU Λ p : ℂ) =
        (1 / 2 : ℂ) * ((Real.cos p.1 / Real.sin p.1 : ℝ) : ℂ) := by
      rw [dzConformal_ofReal, hU_dx, hU_dy]
      unfold staticNariaiU
      dsimp only [c]
      have hsC : (Real.sin p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin1.ne'
      push_cast; field_simp [hsqrtC, hsC]; ring
    have hdzV : dzConformal 1 (fun q => (staticNariaiV Λ q : ℂ)) p / (staticNariaiV Λ p : ℂ) =
        -(Complex.I / 2) * ((Real.cos p.2 / Real.sin p.2 : ℝ) : ℂ) := by
      rw [dzConformal_ofReal, hV_dx, hV_dy]
      unfold staticNariaiV
      dsimp only [c]
      have hsC : (Real.sin p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin2.ne'
      push_cast; field_simp [hsqrtC, hsC]; ring
    have hjz0 : wirtingerTwist 1 (staticNariaiV Λ) (fun _ => 0) p = 0 := by
      unfold wirtingerTwist
      rw [dzConformal_const, zero_div]
    set ct1 : ℝ := Real.cos p.1 / Real.sin p.1
    set ct2 : ℝ := Real.cos p.2 / Real.sin p.2
    have hL : wirtingerAreaGrad 1 (staticNariaiU Λ) (staticNariaiV Λ) p =
        (((1 / 2) * ct1 : ℝ) : ℂ) + (((-(1 / 2)) * ct2 : ℝ) : ℂ) * Complex.I := by
      unfold wirtingerAreaGrad; rw [hdzU, hdzV]; push_cast; ring
    have hSz : wirtingerRatioGrad 1 (staticNariaiU Λ) (staticNariaiV Λ) p =
        (((-(1 / 2)) * ct1 : ℝ) : ℂ) + (((-(1 / 2)) * ct2 : ℝ) : ℂ) * Complex.I := by
      unfold wirtingerRatioGrad; rw [hdzV, hdzU]; push_cast; ring
    have hnormL : Complex.normSq (wirtingerAreaGrad 1 (staticNariaiU Λ) (staticNariaiV Λ) p) =
        (1 / 4) * (ct1 ^ 2 + ct2 ^ 2) := by
      rw [hL, Complex.normSq_add_mul_I]; ring
    have hconjSz : starRingEnd ℂ (wirtingerRatioGrad 1 (staticNariaiU Λ) (staticNariaiV Λ) p) =
        (((-(1 / 2)) * ct1 : ℝ) : ℂ) - (((-(1 / 2)) * ct2 : ℝ) : ℂ) * Complex.I := by
      rw [hSz, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    unfold wirtingerSelfDualWeyl wirtingerCosmoWeightSq
    rw [hjz0, hnormL, hconjSz, hSz]
    unfold staticNariaiA
    have hexp_neg2a : Real.exp (-(2 * (-(1 / 2) * Real.log Λ))) = Λ := by
      have h : -(2 * (-(1 / 2) * Real.log Λ)) = Real.log Λ := by ring
      rw [h, Real.exp_log hΛ]
    rw [hexp_2a, hexp_neg2a]
    simp only [mul_zero, add_zero, map_zero]
    push_cast
    have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
    field_simp [hΛC]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-! ### 6. Dual Second-Variation Steklov Coercivity (`λ > 1`), Exact Lukewarm Kerr–Nariai Pitchfork Spin (`a / r_0 = √2 - 1`), and `ĥ = ρ² h₂` Factor-of-2 Diameter Law -/

/-- **Dual Second-Variation Steklov Coercivity (`λ > 1`)**:
For the dual functional `𝓕_ℓ(ρ) = 𝒢_ℓ(ρ) - ∑_{i=b,c} ∫_{H_i} h (ln h - ln κ_i - 1) dy`,
whose second variation is `D²𝓕_ℓ(ρ)[δρ, δρ] = D²𝒢_ℓ(ρ)[δρ, δρ] - B(δh)` with
`B(δh) = ∮_H (δh)² / h dy ≥ 0`, any Steklov lower bound `D²𝒢_ℓ ≥ lam · B` with eigenvalue
`1 < lam` renders `D²𝓕_ℓ` strictly coercive in the boundary flux seminorm (`D²𝓕_ℓ ≥ (lam - 1) B ≥ 0`),
vanishing if and only if both `D²𝒢_ℓ = 0` and `B = 0`. -/
public theorem dual_functional_second_variation_steklov_coercivity
    {D2G B lam : ℝ} (hB_nn : 0 ≤ B) (hlam : 1 < lam) (hSteklov : lam * B ≤ D2G) :
    (lam - 1) * B ≤ D2G - B ∧
    0 ≤ D2G - B ∧
    (D2G - B = 0 ↔ D2G = 0 ∧ B = 0) := by
  have h1 : (lam - 1) * B ≤ D2G - B := by linarith
  have hpos : 0 < lam - 1 := by linarith
  have h2 : 0 ≤ D2G - B := le_trans (mul_nonneg hpos.le hB_nn) h1
  refine ⟨h1, h2, ?_⟩
  constructor
  · intro hz
    have hB0 : B = 0 := by
      have hle0 : (lam - 1) * B ≤ 0 := by linarith
      have hge0 : 0 ≤ (lam - 1) * B := mul_nonneg hpos.le hB_nn
      have heq0 : (lam - 1) * B = 0 := le_antisymm hle0 hge0
      exact (mul_eq_zero.mp heq0).resolve_left hpos.ne'
    exact ⟨by linarith, hB0⟩
  · rintro ⟨hD0, hB0⟩
    linarith

/-- **Exact Algebraic Lukewarm Kerr–Nariai Pitchfork Spin Threshold (`a / r_0 = √2 - 1`)**:
Along the Rotating Kerr–Nariai family (`r_+ = r_c = r_0 > 0`, inner root ratio `s_m = r_- / r_0 ∈ [0, 1)`,
dimensionless cosmological scale `L_0 = (Λ / 3) r_0² > 0`, dimensionless spin `b = a / r_0 ≥ 0`),
the exact 4-root Vieta equations together with the transverse lukewarm surface-gravity bifurcation
condition `1 / (1 - s_m) + 1 / (3 + s_m) = 2 / (1 + b²)` (at which the temperature-fixed dual
Steklov eigenvalue `λ_1(fixed κ)` crosses `1`) hold **if and only if**
`b = √2 - 1`, `L_0 = (2 √2 - 1) / 7`, and `(s_m + 1)² = 4 (√2 - 1)`. -/
public theorem lukewarm_kerrNariai_pitchfork_spin_threshold
    {L₀ b s_m : ℝ} (hb : 0 ≤ b) (hsm_nn : 0 ≤ s_m) (hsm_lt : s_m < 1) :
    (1 = L₀ * (s_m ^ 2 + 2 * s_m + 3) + L₀ ^ 2 * s_m * (s_m + 2) ∧
     b ^ 2 = L₀ * s_m * (s_m + 2) ∧
     1 / (1 - s_m) + 1 / (3 + s_m) = 2 / (1 + b ^ 2)) ↔
    (b = Real.sqrt 2 - 1 ∧
     L₀ = (2 * Real.sqrt 2 - 1) / 7 ∧
     (s_m + 1) ^ 2 = 4 * (Real.sqrt 2 - 1)) := by
  have h1m_pos : 0 < 1 - s_m := by linarith
  have h3p_pos : 0 < 3 + s_m := by linarith
  have h1b_pos : 0 < 1 + b ^ 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rintro ⟨hVieta, hb2, hPitch⟩
    have hsm_rel : s_m * (s_m + 2) = 1 - 2 * b ^ 2 := by
      have hp := hPitch
      field_simp [h1m_pos.ne', h3p_pos.ne', h1b_pos.ne'] at hp
      linarith
    have hb2_le : b ^ 2 ≤ 1 / 2 := by
      have hnn : 0 ≤ s_m * (s_m + 2) := mul_nonneg hsm_nn (by linarith)
      linarith
    have hL_lin : 1 = L₀ * (4 - b ^ 2) := by
      have hsub : s_m ^ 2 + 2 * s_m + 3 = 4 - 2 * b ^ 2 := by linarith
      have hL2 : L₀ ^ 2 * s_m * (s_m + 2) = L₀ * b ^ 2 := by
        linear_combination -L₀ * hb2
      rw [hVieta, hsub, hL2]; ring
    have hquartic : (3 - b ^ 2) ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      have hmul : 1 - 2 * b ^ 2 = b ^ 2 * (4 - b ^ 2) := by
        calc 1 - 2 * b ^ 2 = 1 * (s_m * (s_m + 2)) := by linarith
          _ = (L₀ * (4 - b ^ 2)) * (s_m * (s_m + 2)) := by rw [← hL_lin]
          _ = (L₀ * s_m * (s_m + 2)) * (4 - b ^ 2) := by ring
          _ = b ^ 2 * (4 - b ^ 2) := by rw [← hb2]
      linear_combination hmul - 4 * hsq2
    have h3mb : 3 - b ^ 2 = 2 * Real.sqrt 2 := by
      have hposL : 0 ≤ 3 - b ^ 2 := by linarith
      have hposR : 0 ≤ 2 * Real.sqrt 2 := by positivity
      exact (sq_eq_sq₀ hposL hposR).mp hquartic
    have hb_sq : b ^ 2 = (Real.sqrt 2 - 1) ^ 2 := by
      linear_combination -h3mb - hsq2
    have hb_val : b = Real.sqrt 2 - 1 :=
      (sq_eq_sq₀ hb (by linarith)).mp hb_sq
    have hL_val : L₀ = (2 * Real.sqrt 2 - 1) / 7 := by
      have h4mb : 4 - b ^ 2 = 1 + 2 * Real.sqrt 2 := by linarith
      have h4pos : 0 < 4 - b ^ 2 := by linarith
      have hprod : (4 - b ^ 2) * ((2 * Real.sqrt 2 - 1) / 7) = 1 := by
        rw [h4mb]
        linear_combination (4 / 7 : ℝ) * hsq2
      have hL_eq : L₀ * (4 - b ^ 2) = ((2 * Real.sqrt 2 - 1) / 7) * (4 - b ^ 2) := by
        linarith
      exact mul_right_cancel₀ h4pos.ne' hL_eq
    have hsm_val : (s_m + 1) ^ 2 = 4 * (Real.sqrt 2 - 1) := by
      have h1 : (s_m + 1) ^ 2 = s_m * (s_m + 2) + 1 := by ring
      rw [h1, hsm_rel]
      linarith
    exact ⟨hb_val, hL_val, hsm_val⟩
  · rintro ⟨hb_val, hL_val, hsm_val⟩
    have hsm_prod : s_m * (s_m + 2) = 4 * Real.sqrt 2 - 5 := by
      linear_combination hsm_val
    have hsm_quad : s_m ^ 2 + 2 * s_m + 3 = 4 * Real.sqrt 2 - 2 := by
      linear_combination hsm_val
    have hsq2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hsq2]
    refine ⟨?_, ?_, ?_⟩
    · rw [hL_val, hsm_quad,
          show ((2 * Real.sqrt 2 - 1) / 7) ^ 2 * s_m * (s_m + 2) =
            ((2 * Real.sqrt 2 - 1) / 7) ^ 2 * (s_m * (s_m + 2)) by ring,
          hsm_prod]
      ring_nf; simp only [hsq2, hsq2_3]; ring
    · rw [hb_val, hL_val,
          show (2 * Real.sqrt 2 - 1) / 7 * s_m * (s_m + 2) =
            ((2 * Real.sqrt 2 - 1) / 7) * (s_m * (s_m + 2)) by ring,
          hsm_prod]
      ring_nf; simp only [hsq2]; ring
    · field_simp [h1m_pos.ne', h3p_pos.ne', h1b_pos.ne']
      have hden : (1 - s_m) * (3 + s_m) = 3 - s_m * (s_m + 2) := by ring
      rw [hden, hsm_prod, hb_val]
      linear_combination (4 : ℝ) * hsq2

/-- **Gaussian Curvature of `ĥ = ρ² h₂` (`Re E`-Canceling Exact Identity) and Factor-of-2
Polar-Axis-Collapse Diameter Law**:
1. For any `C²` solution `(U, V, a, Y)` of `(conformalEqV, conformalEqU, conformalEqA) = 0` on an
   open set `S` (`U > 0`, `V > 0`, `ρ = U V`), the Gaussian curvature
   `K(ρ² h₂) = -e^{-2a} ρ⁻² Δ_μ(a + ln ρ)` of the area-squared orbit metric
   `ĥ = ρ² h₂ = e^{2(a + ln ρ)} (μ² dx² + dy²)` satisfies the exact `Re E`-free identity
   `-e^{-2a} ρ⁻² Δ_μ(a + ln(U V)) = ρ⁻² [ 2 Λ + e^{-2a} ( (3/4)|∇(UV)/(UV)|_μ² + (1/4)|∇V/V - ∇U/U|_μ² - (1/4) V⁻⁴ |∇Y|_μ² ) ]`,
   which is strictly bounded below by `((2 - θ) Λ) / ρ_max² > 0` whenever
   `e^{-2a} V⁻⁴ |∇Y|_μ² ≤ 4 θ Λ` (`θ < 2`) and `ρ ≤ ρ_max`.
2. Because `ρ = 0` collapses the polar axes (and horizons) to a zero-distance boundary locus `B`
   in the metric completion of `(D, ĥ)`, bounding the interior normal-ray distance from every point
   to `B` by `R₀` (`R₀ = π / √κ₀` under Bonnet–Myers) and applying the triangle inequality through
   the collapsed locus yields the sharp **factor-of-`2` diameter bound** `dist_h(p, q) ≤ 2 R₀`
   (attained on Static Nariai where `sup dist_ĥ(·, ∂D) = 1` and `diam(D, ĥ) = 2`). -/
public theorem areaSquaredConformalMetric_gaussianCurvature_and_factor_of_two_diameter
    {μ Λ : ℝ} {S : Set OrbitPlane} (hO : IsOpen S)
    {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ S)
    (hU2 : ContDiffOn ℝ 2 U S) (hV2 : ContDiffOn ℝ 2 V S)
    (ha2 : ContDiffOn ℝ 2 a S)
    (hU_pos : ∀ q ∈ S, 0 < U q) (hV_pos : ∀ q ∈ S, 0 < V q)
    (hEqV : conformalEqV μ Λ U V a Y p = 0)
    (hEqU : conformalEqU μ Λ U V a Y p = 0)
    (hEqA : conformalEqA μ U V a Y p = 0) :
    let ρ : OrbitPlane → ℝ := fun q => U q * V q
    (-Real.exp (-(2 * a p)) / (ρ p) ^ 2 *
        conformalLaplacian μ (fun q => a q + Real.log (ρ q)) p =
      (1 / (ρ p) ^ 2) *
        (2 * Λ +
          Real.exp (-(2 * a p)) *
            ((3 / 4) *
                (μ⁻¹ ^ 2 * (dxConformal U p / U p + dxConformal V p / V p) ^ 2 +
                  (dyConformal U p / U p + dyConformal V p / V p) ^ 2) +
              (1 / 4) *
                (μ⁻¹ ^ 2 * (dxConformal V p / V p - dxConformal U p / U p) ^ 2 +
                  (dyConformal V p / V p - dyConformal U p / U p) ^ 2) -
              (1 / 4) * (conformalDot μ Y Y p / (V p) ^ 4)))) ∧
    (∀ {θ ρ_max : ℝ},
      0 < Λ → θ < 2 → ρ p ≤ ρ_max →
      Real.exp (-(2 * a p)) * (conformalDot μ Y Y p / (V p) ^ 4) ≤ 4 * θ * Λ →
      ((2 - θ) * Λ) / ρ_max ^ 2 ≤
        -Real.exp (-(2 * a p)) / (ρ p) ^ 2 *
          conformalLaplacian μ (fun q => a q + Real.log (ρ q)) p) ∧
    (∀ {X : Type*} (dist_h : X → X → ℝ) (B : Set X) (R₀ : ℝ),
      (∀ x y, dist_h x y = dist_h y x) →
      (∀ x y z, dist_h x z ≤ dist_h x y + dist_h y z) →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, dist_h b₁ b₂ = 0) →
      (∀ x : X, ∃ b ∈ B, dist_h x b ≤ R₀) →
      ∀ x y : X, dist_h x y ≤ 2 * R₀) := by
  dsimp only
  set ρ : OrbitPlane → ℝ := fun q => U q * V q
  have hnh : S ∈ 𝓝 p := hO.mem_nhds hp
  have hUp : 0 < U p := hU_pos p hp
  have hVp : 0 < V p := hV_pos p hp
  have hρp : 0 < ρ p := mul_pos hUp hVp
  have hUd : DifferentiableAt ℝ U p := (hU2.contDiffAt hnh).differentiableAt (by decide)
  have hVd : DifferentiableAt ℝ V p := (hV2.contDiffAt hnh).differentiableAt (by decide)
  have hUdx : DifferentiableAt ℝ (dxConformal U) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) (hU2.contDiffAt hnh)).differentiableAt (by decide)
  have hUdy : DifferentiableAt ℝ (dyConformal U) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) (hU2.contDiffAt hnh)).differentiableAt (by decide)
  have hVdx : DifferentiableAt ℝ (dxConformal V) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) (hV2.contDiffAt hnh)).differentiableAt (by decide)
  have hVdy : DifferentiableAt ℝ (dyConformal V) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) (hV2.contDiffAt hnh)).differentiableAt (by decide)
  have hadx : DifferentiableAt ℝ (dxConformal a) p :=
    (dir_contDiffAt_dv (k := 1) (directions 0) (ha2.contDiffAt hnh)).differentiableAt (by decide)
  have hady : DifferentiableAt ℝ (dyConformal a) p :=
    (dir_contDiffAt_dv (k := 1) (directions 1) (ha2.contDiffAt hnh)).differentiableAt (by decide)
  have hdx_on : ∀ q ∈ S,
      dxConformal (fun r => a r + Real.log (ρ r)) q =
        dxConformal a q + (dxConformal U q / U q + dxConformal V q / V q) := by
    intro q hq
    have haq := (ha2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hUq := (hU2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hVq := (hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hρq_pos : 0 < ρ q := mul_pos (hU_pos q hq) (hV_pos q hq)
    have hlogρ : DifferentiableAt ℝ (fun r => Real.log (ρ r)) q :=
      (hUq.fun_mul hVq).log hρq_pos.ne'
    unfold dxConformal
    rw [directional_add_real (directions 0) haq hlogρ,
        dir_log_dv (directions 0) (hUq.fun_mul hVq) hρq_pos.ne',
        directional_mul_real (directions 0) hUq hVq]
    have hUne := (hU_pos q hq).ne'
    have hVne := (hV_pos q hq).ne'
    field_simp [hUne, hVne]
  have hdy_on : ∀ q ∈ S,
      dyConformal (fun r => a r + Real.log (ρ r)) q =
        dyConformal a q + (dyConformal U q / U q + dyConformal V q / V q) := by
    intro q hq
    have haq := (ha2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hUq := (hU2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hVq := (hV2.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hρq_pos : 0 < ρ q := mul_pos (hU_pos q hq) (hV_pos q hq)
    have hlogρ : DifferentiableAt ℝ (fun r => Real.log (ρ r)) q :=
      (hUq.fun_mul hVq).log hρq_pos.ne'
    unfold dyConformal
    rw [directional_add_real (directions 1) haq hlogρ,
        dir_log_dv (directions 1) (hUq.fun_mul hVq) hρq_pos.ne',
        directional_mul_real (directions 1) hUq hVq]
    have hUne := (hU_pos q hq).ne'
    have hVne := (hV_pos q hq).ne'
    field_simp [hUne, hVne]
  have hdxx :
      dxConformal (dxConformal (fun r => a r + Real.log (ρ r))) p =
        dxConformal (dxConformal a) p +
          (dxConformal (dxConformal U) p * U p - (dxConformal U p) ^ 2) / (U p) ^ 2 +
          (dxConformal (dxConformal V) p * V p - (dxConformal V p) ^ 2) / (V p) ^ 2 := by
    have hev := Filter.eventually_of_mem hnh hdx_on
    change directional (directions 0) (dxConformal (fun r => a r + Real.log (ρ r))) p = _
    rw [directional_congr (directions 0) hev,
        directional_add_real (directions 0) hadx
          ((diffAt_div_dv hUdx hUd hUp.ne').fun_add (diffAt_div_dv hVdx hVd hVp.ne')),
        directional_add_real (directions 0)
          (diffAt_div_dv hUdx hUd hUp.ne') (diffAt_div_dv hVdx hVd hVp.ne'),
        dir_div_dv (directions 0) hUdx hUd hUp.ne',
        dir_div_dv (directions 0) hVdx hVd hVp.ne']
    unfold dxConformal; ring
  have hdyy :
      dyConformal (dyConformal (fun r => a r + Real.log (ρ r))) p =
        dyConformal (dyConformal a) p +
          (dyConformal (dyConformal U) p * U p - (dyConformal U p) ^ 2) / (U p) ^ 2 +
          (dyConformal (dyConformal V) p * V p - (dyConformal V p) ^ 2) / (V p) ^ 2 := by
    have hev := Filter.eventually_of_mem hnh hdy_on
    change directional (directions 1) (dyConformal (fun r => a r + Real.log (ρ r))) p = _
    rw [directional_congr (directions 1) hev,
        directional_add_real (directions 1) hady
          ((diffAt_div_dv hUdy hUd hUp.ne').fun_add (diffAt_div_dv hVdy hVd hVp.ne')),
        directional_add_real (directions 1)
          (diffAt_div_dv hUdy hUd hUp.ne') (diffAt_div_dv hVdy hVd hVp.ne'),
        dir_div_dv (directions 1) hUdy hUd hUp.ne',
        dir_div_dv (directions 1) hVdy hVd hVp.ne']
    unfold dyConformal; ring
  have hK_id :
      -Real.exp (-(2 * a p)) / (ρ p) ^ 2 *
          conformalLaplacian μ (fun q => a q + Real.log (ρ q)) p =
        (1 / (ρ p) ^ 2) *
          (2 * Λ +
            Real.exp (-(2 * a p)) *
              ((3 / 4) *
                  (μ⁻¹ ^ 2 * (dxConformal U p / U p + dxConformal V p / V p) ^ 2 +
                    (dyConformal U p / U p + dyConformal V p / V p) ^ 2) +
                (1 / 4) *
                  (μ⁻¹ ^ 2 * (dxConformal V p / V p - dxConformal U p / U p) ^ 2 +
                    (dyConformal V p / V p - dyConformal U p / U p) ^ 2) -
                (1 / 4) * (conformalDot μ Y Y p / (V p) ^ 4))) := by
    unfold conformalLaplacian conformalDot
    rw [hdxx, hdyy]
    have hLap_split :
        μ⁻¹ ^ 2 *
            (dxConformal (dxConformal a) p +
              (dxConformal (dxConformal U) p * U p - dxConformal U p ^ 2) / U p ^ 2 +
              (dxConformal (dxConformal V) p * V p - dxConformal V p ^ 2) / V p ^ 2) +
          (dyConformal (dyConformal a) p +
            (dyConformal (dyConformal U) p * U p - dyConformal U p ^ 2) / U p ^ 2 +
            (dyConformal (dyConformal V) p * V p - dyConformal V p ^ 2) / V p ^ 2) =
        conformalLaplacian μ a p +
          conformalLaplacian μ U p / U p +
          conformalLaplacian μ V p / V p -
          (μ⁻¹ ^ 2 * dxConformal U p ^ 2 + dyConformal U p ^ 2) / U p ^ 2 -
          (μ⁻¹ ^ 2 * dxConformal V p ^ 2 + dyConformal V p ^ 2) / V p ^ 2 := by
      unfold conformalLaplacian
      have hUne := hUp.ne'
      have hVne := hVp.ne'
      field_simp [hUne, hVne]; ring
    rw [hLap_split]
    have hA : conformalLaplacian μ a p =
        conformalDot μ U V p / (U p * V p) + conformalDot μ Y Y p / (4 * V p ^ 4) := by
      unfold conformalEqA at hEqA; linarith
    have hV : conformalLaplacian μ V p =
        -(conformalDot μ U V p / U p + conformalDot μ Y Y p / (2 * V p ^ 3) +
          Λ * Real.exp (2 * a p) * V p) := by
      unfold conformalEqV at hEqV; linarith
    have hU : conformalLaplacian μ U p =
        -(conformalDot μ U V p / V p - U p * conformalDot μ Y Y p / (2 * V p ^ 4) +
          Λ * Real.exp (2 * a p) * U p) := by
      unfold conformalEqU at hEqU; linarith
    rw [hA, hU, hV]
    unfold conformalDot
    have hUne := hUp.ne'
    have hVne := hVp.ne'
    have hexp_ne : Real.exp (2 * a p) ≠ 0 := (Real.exp_pos _).ne'
    have hρeq : ρ p = U p * V p := rfl
    rw [hρeq, Real.exp_neg]
    field_simp [hUne, hVne, hexp_ne]
    ring
  refine ⟨hK_id, ?_, ?_⟩
  · intro θ ρ_max hΛ hθ hρ_max htwist
    rw [hK_id]
    have hgrad_nn :
        0 ≤ Real.exp (-(2 * a p)) *
          ((3 / 4) *
              (μ⁻¹ ^ 2 * (dxConformal U p / U p + dxConformal V p / V p) ^ 2 +
                (dyConformal U p / U p + dyConformal V p / V p) ^ 2) +
            (1 / 4) *
              (μ⁻¹ ^ 2 * (dxConformal V p / V p - dxConformal U p / U p) ^ 2 +
                (dyConformal V p / V p - dyConformal U p / U p) ^ 2)) := by
      positivity
    have hnum_pos : 0 < (2 - θ) * Λ := mul_pos (by linarith) hΛ
    have hnum_le : (2 - θ) * Λ ≤
        2 * Λ +
          Real.exp (-(2 * a p)) *
            ((3 / 4) *
                (μ⁻¹ ^ 2 * (dxConformal U p / U p + dxConformal V p / V p) ^ 2 +
                  (dyConformal U p / U p + dyConformal V p / V p) ^ 2) +
              (1 / 4) *
                (μ⁻¹ ^ 2 * (dxConformal V p / V p - dxConformal U p / U p) ^ 2 +
                  (dyConformal V p / V p - dyConformal U p / U p) ^ 2) -
              (1 / 4) * (conformalDot μ Y Y p / (V p) ^ 4)) := by
      linarith
    have hρmax_pos : 0 < ρ_max := lt_of_lt_of_le hρp hρ_max
    have hsq_le : (ρ p) ^ 2 ≤ ρ_max ^ 2 := sq_le_sq' (by linarith) hρ_max
    calc ((2 - θ) * Λ) / ρ_max ^ 2
        ≤ ((2 - θ) * Λ) / (ρ p) ^ 2 :=
          div_le_div_of_nonneg_left hnum_pos.le (sq_pos_of_pos hρp) hsq_le
      _ = (1 / (ρ p) ^ 2) * ((2 - θ) * Λ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum_le (by positivity)
  · intro X dist_h B R₀ hsym htri hB0 hray x y
    rcases hray x with ⟨bx, hbxB, hxb⟩
    rcases hray y with ⟨by_, hbyB, hyb⟩
    have h1 : dist_h x y ≤ dist_h x bx + dist_h bx y := htri x bx y
    have h2 : dist_h bx y ≤ dist_h bx by_ + dist_h by_ y := htri bx by_ y
    have h3 : dist_h bx by_ = 0 := hB0 bx hbxB by_ hbyB
    have h4 : dist_h by_ y = dist_h y by_ := hsym by_ y
    linarith

/-- Both horizon areas `A_b = 2π ∫_0^π V(0, y) e^{a(0, y)} dy` and
`A_c = 2π ∫_0^π V(π, y) e^{a(π, y)} dy` are automatically strictly positive on every
`SmoothTwoHorizonConformalEinstein` exterior. -/
public theorem smoothTwoHorizon_horizonAreas_pos
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    0 < horizonAreaFromConformal 0 Real.pi 0 V a ∧
    0 < horizonAreaFromConformal 0 Real.pi Real.pi V a := by
  rcases hS with ⟨_, _, Ω, _, v₀, _, _, _, _, hSub, _, hv₀_c3, ha_c3, _, _, _, _,
    _, hv₀_pos, _, hV_fac, _⟩
  have harea_at : ∀ x₀ ∈ Icc (0 : ℝ) Real.pi,
      0 < horizonAreaFromConformal 0 Real.pi x₀ V a := by
    intro x₀ hx₀
    unfold horizonAreaFromConformal
    have hmap : Continuous (fun y : ℝ => ((x₀, y) : OrbitPlane)) :=
      continuous_const.prodMk continuous_id
    have hmapsTo : MapsTo (fun y : ℝ => ((x₀, y) : OrbitPlane)) (Icc 0 Real.pi) Ω :=
      fun y hy => hSub ⟨hx₀, hy⟩
    have hv₀_cont : ContinuousOn (fun y : ℝ => v₀ (x₀, y)) (Icc 0 Real.pi) :=
      hv₀_c3.continuousOn.comp hmap.continuousOn hmapsTo
    have ha_cont : ContinuousOn (fun y : ℝ => a (x₀, y)) (Icc 0 Real.pi) :=
      ha_c3.continuousOn.comp hmap.continuousOn hmapsTo
    have hV_cont : ContinuousOn (fun y : ℝ => V (x₀, y)) (Icc 0 Real.pi) :=
      (Real.continuous_sin.continuousOn.mul hv₀_cont).congr
        (fun y hy => hV_fac (x₀, y) (hSub ⟨hx₀, hy⟩))
    have hint_cont : ContinuousOn (fun y : ℝ => V (x₀, y) * Real.exp (a (x₀, y)))
        (Icc 0 Real.pi) :=
      hV_cont.mul (Real.continuous_exp.comp_continuousOn ha_cont)
    have hint_pos : 0 < ∫ y in (0 : ℝ)..Real.pi, V (x₀, y) * Real.exp (a (x₀, y)) := by
      refine intervalIntegral.integral_pos Real.pi_pos hint_cont ?_ ?_
      · intro y hy
        rw [hV_fac (x₀, y) (hSub ⟨hx₀, ⟨hy.1.le, hy.2⟩⟩)]
        exact mul_nonneg
          (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1.le hy.2)
            (hv₀_pos (x₀, y) ⟨hx₀, ⟨hy.1.le, hy.2⟩⟩).le)
          (Real.exp_pos _).le
      · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
        have hmem : ((x₀, Real.pi / 2) : OrbitPlane) ∈ orbitRect 0 Real.pi 0 Real.pi :=
          ⟨hx₀, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
        rw [hV_fac (x₀, Real.pi / 2) (hSub hmem), Real.sin_pi_div_two, one_mul]
        exact mul_pos (hv₀_pos (x₀, Real.pi / 2) hmem) (Real.exp_pos _)
    exact mul_pos (by positivity) hint_pos
  exact ⟨harea_at 0 ⟨le_refl 0, Real.pi_pos.le⟩,
         harea_at Real.pi ⟨Real.pi_pos.le, le_refl Real.pi⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness
end
