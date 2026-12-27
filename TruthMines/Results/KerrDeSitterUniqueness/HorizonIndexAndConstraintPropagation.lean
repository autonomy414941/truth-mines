module

public import TruthMines.Results.KerrDeSitterUniqueness.DualVariationalAndWitness
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Horizon Geodesic-Index Action-Angle Identity (`Λ A_i ≤ 12 π`), `γ`-Hessian Wronskian Positivity, and `χ = μ⁻¹ ∂_x ρ` Augmented Fredholm Virasoro Constraint Propagation (Theorems 37–39)

Machine-verifies in Lean 4 the three core analytic identities closing the horizon-index and
Fredholm constraint-propagation pillars of the all-spin dual-Routhian uniqueness programme:

1. **Theorem 37(a) — Exact Horizon Second-Variation Action-Angle Identity**:
   Transforms the conformal horizon length second-variation integrand `e^k (F'² + k_{XX} F²)` into
   the `h₂`-unit-normal displacement `ψ = e^a F` and squared axial-radius profile `P = V² = e^{2w}`
   with exact boundary derivative `-∂_y (e^k a' F²)` (vanishing at `y = 0, π`).
2. **Theorem 37(b) — `P`-Canceling Half-Horizon Linear Trial Identity & Sharp `Λ A_i ≤ 12 π` Ceiling**:
   For any `C²` profile `P` with `P(0) = 0` and `P'(0) = 2` (strut-free `2π`-periodic axis) and
   `ψ(t) = 1 - t / T` on `[0, T]` (`T = A_i / (4 π)`), `P(t)` cancels identically under two
   integrations by parts, leaving `1 - Λ T / 3 - ∫_0^T J_tw (1 - t / T)² dt` and proving
   `0 ≤ I_half(ψ) ⟹ Λ T ≤ 3` (`Λ A_i ≤ 12 π`).
3. **Theorem 38 — Exact `γ = e^{2k} γ_μ` Covariant Hessian of `ρ` & `+`-Sign Wronskian Positivity**:
   From `C_{1/2} = 0`, `E_k = 0`, and `𝒬 = 0`, proves that along every unit-`γ_μ` direction
   `T = (cos α, sin α)` with normal `N = (-sin α, cos α)`,
   `Hess_γ(ρ)(T, T) + (-Δ_μ k) ρ = +(1 / 2) |dΨ(N)|_{ℍ²}² ρ ≥ 0`.
4. **Theorem 39 — Off-Shell `χ = μ⁻¹ ∂_x ρ` Augmented Fredholm Virasoro Constraint Propagation**:
   From `dbar_routhianQuadraticDiffQ_noether_identity`, proves that any zero of `(E_k, E_u, E_Y)`
   with `C_{1/2} = λ_V (μ⁻¹ ∂_x ρ)` satisfies
   `μ⁻¹ ∂_x (4 Re 𝒬) - ∂_y (4 Im 𝒬) = -2 λ_V (μ⁻¹ ∂_x ρ)²`, forcing `λ_V = 0` whenever the
   divergence integral vanishes and `∫ (μ⁻¹ ∂_x ρ)² > 0`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Theorem 37(a) — Exact Horizon Second-Variation Action-Angle Identity -/

/-- **Theorem 37(a) — Exact Horizon Second-Variation Action-Angle Divergence Identity**:
For any `C²` functions `a, w : ℝ → ℝ` and `C¹` displacement `F : ℝ → ℝ` at `y ∈ ℝ`, setting
`k = a + w`, `V = exp w`, `ψ = exp a · F`, and `k_XX = -k''(y) - Λ e^{2 a(y)} - w'(y)² - jy² / 4`,
the conformal horizon second-variation density `e^{k(y)} (F'(y)² + k_XX F(y)²)` equals the
action-angle MOTS/geodesic-index density in `ψ` and `P = V²` minus `d/dy (e^{k(y)} a'(y) F(y)²)`. -/
public theorem horizon_second_variation_action_angle_identity
    (Λ jy : ℝ) {a w F : ℝ → ℝ} {y : ℝ}
    (ha2 : ContDiffAt ℝ 2 a y) (hw2 : ContDiffAt ℝ 2 w y) (hF1 : DifferentiableAt ℝ F y) :
    let k : ℝ → ℝ := fun η => a η + w η
    let V : ℝ → ℝ := fun η => Real.exp (w η)
    let ψ : ℝ → ℝ := fun η => Real.exp (a η) * F η
    let dP_dt : ℝ → ℝ := fun η => Real.exp (-k η) * deriv (fun ζ => (V ζ) ^ 2) η
    let k_XX : ℝ := -deriv (deriv k) y - Λ * Real.exp (2 * a y) - (deriv w y) ^ 2 - jy ^ 2 / 4
    Real.exp (k y) * ((deriv F y) ^ 2 + k_XX * (F y) ^ 2) =
      Real.exp (k y) *
        ((V y) ^ 2 * (Real.exp (-k y) * deriv ψ y) ^ 2 +
          (-(1 / 2) * Real.exp (-k y) * deriv dP_dt y -
            Λ - jy ^ 2 / (4 * Real.exp (2 * a y))) * (ψ y) ^ 2) -
        deriv (fun η => Real.exp (k η) * deriv a η * (F η) ^ 2) y := by
  dsimp only
  have had : DifferentiableAt ℝ a y := ha2.differentiableAt (by decide)
  have hwd : DifferentiableAt ℝ w y := hw2.differentiableAt (by decide)
  have had' : DifferentiableAt ℝ (deriv a) y := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ a) y := ha2.fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp y h1).differentiableAt (by decide)
  have hwd' : DifferentiableAt ℝ (deriv w) y := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ w) y := hw2.fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp y h1).differentiableAt (by decide)
  -- Derivative of `k = a + w` and `deriv k = deriv a + deriv w` near `y`:
  have hk_ev : ∀ᶠ η in 𝓝 y, deriv (fun ζ => a ζ + w ζ) η = deriv a η + deriv w η := by
    filter_upwards [ha2.eventually (by norm_num), hw2.eventually (by norm_num)] with η haη hwη
    exact ((haη.differentiableAt (by decide)).hasDerivAt.add
      (hwη.differentiableAt (by decide)).hasDerivAt).deriv
  have hddk : deriv (deriv (fun ζ => a ζ + w ζ)) y = deriv (deriv a) y + deriv (deriv w) y := by
    rw [Filter.EventuallyEq.deriv_eq hk_ev]
    exact (had'.hasDerivAt.add hwd'.hasDerivAt).deriv
  -- Derivative of `ψ = exp a * F` at `y`:
  have hψ_deriv : deriv (fun η => Real.exp (a η) * F η) y =
      Real.exp (a y) * deriv a y * F y + Real.exp (a y) * deriv F y := by
    have h1 : HasDerivAt (fun η => Real.exp (a η)) (Real.exp (a y) * deriv a y) y :=
      had.hasDerivAt.exp
    exact (h1.fun_mul hF1.hasDerivAt).deriv
  -- Derivative of `dP_dt = exp(-(a + w)) * deriv(exp(w)^2)` near `y`:
  have hdP_ev : ∀ᶠ η in 𝓝 y,
      Real.exp (-(a η + w η)) * deriv (fun ζ => (Real.exp (w ζ)) ^ 2) η =
        2 * Real.exp (w η - a η) * deriv w η := by
    filter_upwards [hw2.eventually (by norm_num)] with η hwη
    have hwd_η : HasDerivAt w (deriv w η) η := (hwη.differentiableAt (by decide)).hasDerivAt
    have hew_η : HasDerivAt (fun ζ => Real.exp (w ζ)) (Real.exp (w η) * deriv w η) η := hwd_η.exp
    have hV2_η : HasDerivAt (fun ζ => (Real.exp (w ζ)) ^ 2)
        (Real.exp (w η) * deriv w η * Real.exp (w η) +
          Real.exp (w η) * (Real.exp (w η) * deriv w η)) η := by
      simpa only [sq] using hew_η.fun_mul hew_η
    rw [hV2_η.deriv]
    have hexp_eq : Real.exp (-(a η + w η)) *
        (Real.exp (w η) * deriv w η * Real.exp (w η) +
          Real.exp (w η) * (Real.exp (w η) * deriv w η)) =
        2 * (Real.exp (-(a η + w η)) * Real.exp (w η) * Real.exp (w η)) * deriv w η := by ring
    rw [hexp_eq, ← Real.exp_add, ← Real.exp_add]
    have hlin : -(a η + w η) + w η + w η = w η - a η := by ring
    rw [hlin]
  have hddP :
      deriv (fun η => Real.exp (-(a η + w η)) * deriv (fun ζ => (Real.exp (w ζ)) ^ 2) η) y =
        2 * Real.exp (w y - a y) * ((deriv w y - deriv a y) * deriv w y + deriv (deriv w) y) := by
    rw [Filter.EventuallyEq.deriv_eq hdP_ev]
    have hsub : HasDerivAt (fun η => w η - a η) (deriv w y - deriv a y) y :=
      hwd.hasDerivAt.sub had.hasDerivAt
    have hexp_sub : HasDerivAt (fun η => 2 * Real.exp (w η - a η))
        (2 * (Real.exp (w y - a y) * (deriv w y - deriv a y))) y :=
      hsub.exp.const_mul 2
    have hprod := hexp_sub.fun_mul hwd'.hasDerivAt
    rw [hprod.deriv]
    ring
  -- Boundary term `deriv (fun η => exp(a + w) * deriv a * F^2) y`:
  have hbdy :
      deriv (fun η => Real.exp (a η + w η) * deriv a η * (F η) ^ 2) y =
        Real.exp (a y + w y) *
          (((deriv a y + deriv w y) * deriv a y + deriv (deriv a) y) * (F y) ^ 2 +
            2 * deriv a y * F y * deriv F y) := by
    have hexp_k : HasDerivAt (fun η => Real.exp (a η + w η))
        (Real.exp (a y + w y) * (deriv a y + deriv w y)) y :=
      (had.hasDerivAt.add hwd.hasDerivAt).exp
    have hF2 : HasDerivAt (fun η => (F η) ^ 2) (deriv F y * F y + F y * deriv F y) y := by
      simpa only [sq] using hF1.hasDerivAt.fun_mul hF1.hasDerivAt
    have htot := (hexp_k.fun_mul had'.hasDerivAt).fun_mul hF2
    rw [htot.deriv]
    ring
  rw [hddk, hψ_deriv, hddP, hbdy]
  have hea_pos : (Real.exp (a y)) ≠ 0 := (Real.exp_pos _).ne'
  have he2a_pos : (Real.exp (2 * a y)) ≠ 0 := (Real.exp_pos _).ne'
  have hek_eq : Real.exp (-(a y + w y)) = (Real.exp (a y) * Real.exp (w y))⁻¹ := by
    rw [← Real.exp_add, Real.exp_neg]
  have hewa_eq : Real.exp (w y - a y) = Real.exp (w y) / Real.exp (a y) := Real.exp_sub (w y) (a y)
  have hek_pos : Real.exp (a y + w y) = Real.exp (a y) * Real.exp (w y) := Real.exp_add (a y) (w y)
  have he2a_sq : Real.exp (2 * a y) = (Real.exp (a y)) ^ 2 := by
    rw [two_mul, Real.exp_add]; ring
  rw [hek_eq, hewa_eq, hek_pos, he2a_sq]
  have hew_pos : (Real.exp (w y)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hea_pos, hew_pos]
  ring

/-! ### 2. Theorem 37(b) — `P`-Canceling Half-Horizon Linear Trial Identity & Sharp `Λ A_i ≤ 12 π` Ceiling -/

/-- **Theorem 37(b) — Universal `P`-Canceling Half-Horizon Trial Identity & `Λ A ≤ 12 π` Ceiling**:
For any `0 < T` (`T = A / (4 π)`), any `C²` axial-square profile `P : ℝ → ℝ` with strut-free
`2π`-periodic axis values `P 0 = 0` and `deriv P 0 = 2`, and any continuous nonnegative twist
density `J_tw : ℝ → ℝ` on `[0, T]`, testing the half-horizon second variation against the linear
midpoint-vanishing trial `ψ(t) = 1 - t / T` cancels `P` identically and yields
`1 - Λ * (T / 3) - ∫ t in 0..T, J_tw t * (1 - t / T) ^ 2`; in particular, half-horizon
nonnegativity forces `Λ * T ≤ 3` (hence `Λ * A ≤ 12 * π` when `T = A / (4 * π)`). -/
public theorem half_horizon_linear_trial_twelve_pi_ceiling
    {Λ T A : ℝ} (hT : 0 < T) (hA : T = A / (4 * Real.pi))
    {P J_tw : ℝ → ℝ}
    (hP2 : ContDiff ℝ 2 P)
    (hP0 : P 0 = 0) (hdP0 : deriv P 0 = 2)
    (hJ_cont : ContinuousOn J_tw (Icc 0 T))
    (hJ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ J_tw t) :
    let I_half : ℝ :=
      ∫ t in (0 : ℝ)..T,
        (P t * (-1 / T) ^ 2 +
          (-(1 / 2) * deriv (deriv P) t - Λ - J_tw t) * (1 - t / T) ^ 2)
    I_half = 1 - Λ * (T / 3) - ∫ t in (0 : ℝ)..T, J_tw t * (1 - t / T) ^ 2 ∧
    (0 ≤ I_half → Λ * T ≤ 3 ∧ Λ * A ≤ 12 * Real.pi) := by
  dsimp only
  have hT_ne : T ≠ 0 := hT.ne'
  have hP_d1 : ContDiff ℝ 1 (deriv P) := by
    simpa using (hP2.iterate_deriv' 1 1)
  have hP_d2 : Continuous (deriv (deriv P)) := by
    have h0 : ContDiff ℝ 0 (deriv (deriv P)) := by
      simpa [Function.iterate_succ, Function.comp_apply] using (hP2.iterate_deriv' 0 2)
    exact h0.continuous
  let G : ℝ → ℝ := fun s =>
    -(1 / 2) * deriv P s * (1 - s / T) ^ 2 - (1 / T) * P s * (1 - s / T) -
      -(Λ * (T / 3)) * (1 - s / T) ^ 3
  have hG_deriv : ∀ s : ℝ,
      HasDerivAt G
        (P s * (-1 / T) ^ 2 + (-(1 / 2) * deriv (deriv P) s - Λ) * (1 - s / T) ^ 2) s := by
    intro s
    have hdP : HasDerivAt P (deriv P s) s := (hP2.differentiable (by decide) s).hasDerivAt
    have hddP : HasDerivAt (deriv P) (deriv (deriv P) s) s :=
      (hP_d1.differentiable (by decide) s).hasDerivAt
    have hlin : HasDerivAt (fun u => 1 - u / T) (-(1 / T)) s := by
      simpa using ((hasDerivAt_id s).div_const T).const_sub 1
    have hlin2 : HasDerivAt (fun u => (1 - u / T) ^ 2)
        (-(1 / T) * (1 - s / T) + (1 - s / T) * -(1 / T)) s := by
      simpa only [sq] using hlin.fun_mul hlin
    have hlin3 : HasDerivAt (fun u => (1 - u / T) ^ 3)
        ((-(1 / T) * (1 - s / T) + (1 - s / T) * -(1 / T)) * (1 - s / T) +
          (1 - s / T) ^ 2 * -(1 / T)) s := by
      have h3eq : (fun u => (1 - u / T) ^ 3) = fun u => (1 - u / T) ^ 2 * (1 - u / T) :=
        funext fun _ => pow_succ _ 2
      rw [h3eq]
      exact hlin2.fun_mul hlin
    have h1 := (hddP.const_mul (-(1 / 2))).fun_mul hlin2
    have h2 := (hdP.const_mul (1 / T)).fun_mul hlin
    have h3 := hlin3.const_mul (-(Λ * (T / 3)))
    convert (h1.sub h2).sub h3 using 1
    field_simp [hT_ne]
    ring
  have hG_int : IntervalIntegrable
      (fun s => P s * (-1 / T) ^ 2 + (-(1 / 2) * deriv (deriv P) s - Λ) * (1 - s / T) ^ 2)
      volume 0 T := by
    refine Continuous.intervalIntegrable ?_ 0 T
    exact ((hP2.continuous.mul continuous_const).add
      (((continuous_const.mul hP_d2).sub continuous_const).mul
        ((continuous_const.sub (continuous_id.div_const T)).pow 2)))
  have hJ_int : IntervalIntegrable (fun s => J_tw s * (1 - s / T) ^ 2) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT.le]
    exact hJ_cont.mul ((continuousOn_const.sub (continuousOn_id.div_const T)).pow 2)
  have hftc :
      (∫ s in (0 : ℝ)..T,
        (P s * (-1 / T) ^ 2 + (-(1 / 2) * deriv (deriv P) s - Λ) * (1 - s / T) ^ 2)) =
        G T - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG_deriv s) hG_int
  have hG_eval : G T - G 0 = 1 - Λ * (T / 3) := by
    dsimp only [G]
    rw [div_self hT_ne, sub_self, hP0, hdP0]
    ring
  have hsplit :
      (∫ s in (0 : ℝ)..T,
        (P s * (-1 / T) ^ 2 +
          (-(1 / 2) * deriv (deriv P) s - Λ - J_tw s) * (1 - s / T) ^ 2)) =
        (∫ s in (0 : ℝ)..T,
          (P s * (-1 / T) ^ 2 + (-(1 / 2) * deriv (deriv P) s - Λ) * (1 - s / T) ^ 2)) -
        (∫ s in (0 : ℝ)..T, J_tw s * (1 - s / T) ^ 2) := by
    rw [← intervalIntegral.integral_sub hG_int hJ_int]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  rw [hsplit, hftc, hG_eval]
  refine ⟨rfl, fun hI_nonneg => ?_⟩
  have hJ_int_nonneg : 0 ≤ ∫ s in (0 : ℝ)..T, J_tw s * (1 - s / T) ^ 2 := by
    refine intervalIntegral.integral_nonneg hT.le fun s hs => ?_
    exact mul_nonneg (hJ_nonneg s hs) (sq_nonneg _)
  have hLT : Λ * T ≤ 3 := by linarith
  have hLA : Λ * A ≤ 12 * Real.pi := by
    have hA_eq : A = 4 * Real.pi * T := by
      rw [hA]; field_simp [Real.pi_ne_zero]
    rw [hA_eq]
    nlinarith [Real.pi_pos, hLT]
  exact ⟨hLT, hLA⟩

/-! ### 3. Theorem 38 — Exact `γ = e^{2k} γ_μ` Covariant Hessian of `ρ` & Wronskian Positivity -/

private theorem dz_dz_re_im_hicp
    (μ : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane} (hf : ContDiffAt ℝ 2 f p) :
    (dzConformal μ (dzConformal μ (fun q => (f q : ℂ))) p).re =
      (1 / 4) * (μ⁻¹ ^ 2 * dxConformal (dxConformal f) p - dyConformal (dyConformal f) p) ∧
    (dzConformal μ (dzConformal μ (fun q => (f q : ℂ))) p).im =
      -(1 / 2) * (μ⁻¹ * dxConformal (dyConformal f) p) := by
  have hre : (fun q => (dzConformal μ (fun r => (f r : ℂ)) q).re) =
      fun q => (1 / 2) * (μ⁻¹ * dxConformal f q) := by
    ext q; rw [dzConformal_ofReal]
    simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  have him : (fun q => (dzConformal μ (fun r => (f r : ℂ)) q).im) =
      fun q => -(1 / 2) * dyConformal f q := by
    ext q; rw [dzConformal_ofReal]
    simp [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  have hcomm : dyConformal (dxConformal f) p = dxConformal (dyConformal f) p := by
    have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
    have hd (u' w' : OrbitPlane) :
        directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
      directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    unfold dxConformal dyConformal
    rw [hd (directions 1) (directions 0), hd (directions 0) (directions 1),
      hsym.eq (directions 1) (directions 0)]
  have hdx1 : DifferentiableAt ℝ (dxConformal f) p := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (directions 0)).contDiff.contDiffAt.comp p h1).differentiableAt (by decide)
  have hdy1 : DifferentiableAt ℝ (dyConformal f) p := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (m := 1) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (directions 1)).contDiff.contDiffAt.comp p h1).differentiableAt (by decide)
  have hcmul (v : OrbitPlane) (c : ℝ) {g : OrbitPlane → ℝ} (hg : DifferentiableAt ℝ g p) :
      directional v (fun q => c * g q) p = c * directional v g p := by
    rw [directional_mul_real v (differentiableAt_const c) hg, directional_const, zero_mul, zero_add]
  nth_rw 1 [dzConformal]
  nth_rw 1 [dzConformal]
  rw [hre, him]
  unfold dxConformal at hdx1
  unfold dyConformal at hdy1
  unfold dxConformal dyConformal at hcomm ⊢
  rw [hcmul (directions 0) (1 / 2) ((differentiableAt_const μ⁻¹).fun_mul hdx1),
      hcmul (directions 0) μ⁻¹ hdx1,
      hcmul (directions 1) (1 / 2) ((differentiableAt_const μ⁻¹).fun_mul hdx1),
      hcmul (directions 1) μ⁻¹ hdx1,
      hcmul (directions 0) (-(1 / 2)) hdy1,
      hcmul (directions 1) (-(1 / 2)) hdy1,
      hcomm]
  constructor <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im] <;> ring

/-- **Theorem 38 — Exact `γ = e^{2k} γ_μ` Covariant Hessian of `ρ` & `+`-Sign Wronskian Positivity**:
At any point `p` where `ρ` is `C²` and `(ρ, k, u, Y)` satisfies `routhianConstraintC μ Λ k u Y p = 0`,
`routhianELk μ Λ ρ k u p = 0`, and `routhianQuadraticDiffQ μ ρ k u Y p = 0`, the directional
`γ`-covariant second derivative of `ρ` along `(cos α, sin α)` plus `(-Δ_μ k(p)) ρ(p)` equals
`+(1 / 2) |dΨ(N)|_{ℍ²}² ρ(p) ≥ 0` (for `0 ≤ ρ(p)`), where `N = (-sin α, cos α)`. -/
public theorem gamma_hessian_rho_and_gauss_curvature_wronskian_positivity
    (μ Λ α : ℝ) {ρ k u Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hρ2 : ContDiffAt ℝ 2 ρ p) (hρ_nonneg : 0 ≤ ρ p)
    (hC : routhianConstraintC μ Λ k u Y p = 0)
    (hEk : routhianELk μ Λ ρ k u p = 0)
    (hQ : routhianQuadraticDiffQ μ ρ k u Y p = 0) :
    let Hess_XX : ℝ :=
      μ⁻¹ ^ 2 * dxConformal (dxConformal ρ) p -
        (μ⁻¹ * dxConformal k p * (μ⁻¹ * dxConformal ρ p) - dyConformal k p * dyConformal ρ p)
    let Hess_yy : ℝ :=
      dyConformal (dyConformal ρ) p -
        (-(μ⁻¹ * dxConformal k p * (μ⁻¹ * dxConformal ρ p)) + dyConformal k p * dyConformal ρ p)
    let Hess_Xy : ℝ :=
      μ⁻¹ * dxConformal (dyConformal ρ) p -
        (dyConformal k p * (μ⁻¹ * dxConformal ρ p) + μ⁻¹ * dxConformal k p * dyConformal ρ p)
    let rho_TT : ℝ :=
      (Real.cos α) ^ 2 * Hess_XX + 2 * Real.sin α * Real.cos α * Hess_Xy +
        (Real.sin α) ^ 2 * Hess_yy
    let e2k_Kgamma : ℝ := -conformalLaplacian μ k p
    let dPsi_N_sq : ℝ :=
      (-Real.sin α * (μ⁻¹ * dxConformal u p) + Real.cos α * dyConformal u p) ^ 2 +
      Real.exp (-(2 * u p)) *
        (-Real.sin α * (μ⁻¹ * dxConformal Y p) + Real.cos α * dyConformal Y p) ^ 2
    e2k_Kgamma =
      Λ * Real.exp (2 * k p - u p) +
        (1 / 4) * (conformalDot μ u u p + Real.exp (-(2 * u p)) * conformalDot μ Y Y p) ∧
    rho_TT + e2k_Kgamma * ρ p = (1 / 2) * dPsi_N_sq * ρ p ∧
    0 ≤ rho_TT + e2k_Kgamma * ρ p := by
  dsimp only
  have hQ_re : (routhianQuadraticDiffQ μ ρ k u Y p).re = 0 := by rw [hQ]; rfl
  have hQ_im : (routhianQuadraticDiffQ μ ρ k u Y p).im = 0 := by rw [hQ]; rfl
  unfold routhianQuadraticDiffQ at hQ_re hQ_im
  have hdz2 := dz_dz_re_im_hicp μ hρ2
  simp only [dzConformal_ofReal, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
    hdz2.1, hdz2.2] at hQ_re hQ_im
  norm_num at hQ_re hQ_im
  unfold routhianConstraintC conformalDot at hC
  unfold routhianELk conformalLaplacian at hEk
  have hK : -conformalLaplacian μ k p =
      Λ * Real.exp (2 * k p - u p) +
        (1 / 4) * (conformalDot μ u u p + Real.exp (-(2 * u p)) * conformalDot μ Y Y p) := by
    unfold conformalDot; linarith
  have htrig : (Real.cos α) ^ 2 + (Real.sin α) ^ 2 = 1 := by
    rw [add_comm]; exact Real.sin_sq_add_cos_sq α
  have hid :
      ((Real.cos α) ^ 2 *
          (μ⁻¹ ^ 2 * dxConformal (dxConformal ρ) p -
            (μ⁻¹ * dxConformal k p * (μ⁻¹ * dxConformal ρ p) - dyConformal k p * dyConformal ρ p)) +
        2 * Real.sin α * Real.cos α *
          (μ⁻¹ * dxConformal (dyConformal ρ) p -
            (dyConformal k p * (μ⁻¹ * dxConformal ρ p) + μ⁻¹ * dxConformal k p * dyConformal ρ p)) +
        (Real.sin α) ^ 2 *
          (dyConformal (dyConformal ρ) p -
            (-(μ⁻¹ * dxConformal k p * (μ⁻¹ * dxConformal ρ p)) + dyConformal k p * dyConformal ρ p))) +
        (-conformalLaplacian μ k p) * ρ p =
      (1 / 2) *
        ((-Real.sin α * (μ⁻¹ * dxConformal u p) + Real.cos α * dyConformal u p) ^ 2 +
          Real.exp (-(2 * u p)) *
            (-Real.sin α * (μ⁻¹ * dxConformal Y p) + Real.cos α * dyConformal Y p) ^ 2) *
        ρ p := by
    rw [hK]
    unfold conformalDot
    linear_combination
      2 * ((Real.cos α) ^ 2 - (Real.sin α) ^ 2) * hQ_re -
      4 * Real.sin α * Real.cos α * hQ_im -
      (1 / 2) * ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) * hEk +
      (2 * Λ * Real.exp (2 * k p - u p) * ρ p +
        (1 / 4) * (μ⁻¹ ^ 2 * (dxConformal u p) ^ 2 + (dyConformal u p) ^ 2 +
          Real.exp (-(2 * u p)) *
            (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2)) * ρ p -
        Λ * Real.exp (2 * k p - u p) * ρ p) * (htrig.symm)
  refine ⟨hK, hid, ?_⟩
  rw [hid]
  have hdPsi_nonneg :
      0 ≤ (-Real.sin α * (μ⁻¹ * dxConformal u p) + Real.cos α * dyConformal u p) ^ 2 +
        Real.exp (-(2 * u p)) *
          (-Real.sin α * (μ⁻¹ * dxConformal Y p) + Real.cos α * dyConformal Y p) ^ 2 := by
    positivity
  positivity

/-! ### 4. Theorem 39 — Off-Shell `χ = μ⁻¹ ∂_x ρ` Augmented Fredholm Virasoro Propagation -/

/-- **Theorem 39 — Off-Shell `χ = μ⁻¹ ∂_x ρ` Augmented Fredholm Virasoro Constraint Propagation**:
For any `C³` `ρ` and `C²` `(k, u, Y)` on an open set `S` (`μ ≠ 0`) solving `routhianELk = 0` on
`S`, `routhianELu p = 0`, `routhianELY p = 0`, and `routhianConstraintC p = lamV * (μ⁻¹ ∂_x ρ(p))`,
the Cauchy–Riemann divergence of `4 𝒬` satisfies
`μ⁻¹ ∂_x (4 Re 𝒬) - ∂_y (4 Im 𝒬) = -2 lamV (μ⁻¹ ∂_x ρ)²`; hence vanishing of the integrated
divergence together with `0 < I_grad_sq` forces `lamV = 0`. -/
public theorem augmented_fredholm_virasoro_constraint_propagation
    {μ Λ lamV : ℝ} (hμ : μ ≠ 0) {S : Set OrbitPlane} (hO : IsOpen S)
    {ρ k u Y : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ S)
    (hρ3 : ContDiffOn ℝ 3 ρ S) (hk2 : ContDiffOn ℝ 2 k S)
    (hu2 : ContDiffOn ℝ 2 u S) (hY2 : ContDiffOn ℝ 2 Y S)
    (hEk : ∀ q ∈ S, routhianELk μ Λ ρ k u q = 0)
    (hEu : routhianELu μ Λ ρ k u Y p = 0)
    (hEY : routhianELY μ ρ u Y p = 0)
    (hC : routhianConstraintC μ Λ k u Y p = lamV * (μ⁻¹ * dxConformal ρ p)) :
    let Q := routhianQuadraticDiffQ μ ρ k u Y
    (μ⁻¹ * dxConformal (fun q => 4 * (Q q).re) p -
      dyConformal (fun q => 4 * (Q q).im) p =
        -2 * lamV * (μ⁻¹ * dxConformal ρ p) ^ 2) ∧
    (∀ {D : Set OrbitPlane},
      MeasurableSet D →
      (∫ q in D, (μ⁻¹ * dxConformal (fun r => 4 * (Q r).re) q -
        dyConformal (fun r => 4 * (Q r).im) q)) = 0 →
      (∀ q ∈ D,
        μ⁻¹ * dxConformal (fun r => 4 * (Q r).re) q -
          dyConformal (fun r => 4 * (Q r).im) q =
            -2 * lamV * (μ⁻¹ * dxConformal ρ q) ^ 2) →
      0 < (∫ q in D, (μ⁻¹ * dxConformal ρ q) ^ 2) →
      lamV = 0) := by
  dsimp only
  have hnoeth := dbar_routhianQuadraticDiffQ_noether_identity (Λ := Λ) hμ hO hp hρ3 hk2 hu2 hY2
  have hev0 : (fun q => (routhianELk μ Λ ρ k u q : ℂ)) =ᶠ[𝓝 p] fun _ => (0 : ℂ) := by
    filter_upwards [hO.mem_nhds hp] with q hq
    simp [hEk q hq]
  have hdz_Ek0 : dzConformal μ (fun q => (routhianELk μ Λ ρ k u q : ℂ)) p = 0 := by
    have hre : (fun q => ((routhianELk μ Λ ρ k u q : ℂ)).re) =ᶠ[𝓝 p] fun _ => 0 :=
      hev0.fun_comp Complex.re
    have him : (fun q => ((routhianELk μ Λ ρ k u q : ℂ)).im) =ᶠ[𝓝 p] fun _ => 0 :=
      hev0.fun_comp Complex.im
    unfold dzConformal dxConformal dyConformal
    rw [directional_congr (directions 0) hre,
        directional_congr (directions 0) him,
        directional_congr (directions 1) hre,
        directional_congr (directions 1) him]
    simp [directional_const]
  rw [hdz_Ek0, hEk p hp, hEu, hEY, hC] at hnoeth
  have hre_noeth := congrArg Complex.re hnoeth
  -- Relate `(dbarConformal μ Q p).re` to `μ⁻¹ ∂_x (4 Re Q) - ∂_y (4 Im Q)`:
  let Q := routhianQuadraticDiffQ μ ρ k u Y
  have hQ_diff : DifferentiableAt ℝ (fun q => (Q q).re) p ∧
      DifferentiableAt ℝ (fun q => (Q q).im) p := by
    have hnh : S ∈ 𝓝 p := hO.mem_nhds hp
    have hρc3 : ContDiffAt ℝ 3 ρ p := hρ3.contDiffAt hnh
    have hρc2 : ContDiffAt ℝ 2 ρ p := hρc3.of_le (by norm_num)
    have hkc2 : ContDiffAt ℝ 2 k p := hk2.contDiffAt hnh
    have huc2 : ContDiffAt ℝ 2 u p := hu2.contDiffAt hnh
    have hYc2 : ContDiffAt ℝ 2 Y p := hY2.contDiffAt hnh
    have hd1 {f : OrbitPlane → ℝ} (v : OrbitPlane) (hf : ContDiffAt ℝ 2 f p) :
        DifferentiableAt ℝ (directional v f) p := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (m := 1) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p h1).differentiableAt (by decide)
    have hd2 (u1 u2 : OrbitPlane) :
        DifferentiableAt ℝ (directional u1 (directional u2 ρ)) p := by
      have h1 : ContDiffAt ℝ 2 (fderiv ℝ ρ) p := hρc3.fderiv_right (m := 2) (by norm_num)
      have h2 : ContDiffAt ℝ 2 (directional u2 ρ) p :=
        (ContinuousLinearMap.apply ℝ ℝ u2).contDiff.contDiffAt.comp p h1
      exact hd1 u1 h2
    have hQ_ev : ∀ᶠ q in 𝓝 p,
        (Q q).re =
          (1 / 4) * (μ⁻¹ ^ 2 * dxConformal (dxConformal ρ) q - dyConformal (dyConformal ρ) q) -
          (1 / 2) * (μ⁻¹ * dxConformal ρ q * (μ⁻¹ * dxConformal k q) -
            dyConformal ρ q * dyConformal k q) +
          (1 / 8) * ρ q *
            (((μ⁻¹ * dxConformal u q) ^ 2 - (dyConformal u q) ^ 2) +
              Real.exp (-(2 * u q)) * ((μ⁻¹ * dxConformal Y q) ^ 2 - (dyConformal Y q) ^ 2)) ∧
        (Q q).im =
          -(1 / 2) * (μ⁻¹ * dxConformal (dyConformal ρ) q) +
          (1 / 2) * (μ⁻¹ * dxConformal ρ q * dyConformal k q +
            dyConformal ρ q * (μ⁻¹ * dxConformal k q)) -
          (1 / 4) * ρ q *
            (μ⁻¹ * dxConformal u q * dyConformal u q +
              Real.exp (-(2 * u q)) * (μ⁻¹ * dxConformal Y q * dyConformal Y q)) := by
      filter_upwards [hnh] with q hq
      have hρq2 : ContDiffAt ℝ 2 ρ q := (hρ3.contDiffAt (hO.mem_nhds hq)).of_le (by norm_num)
      have hdz2q := dz_dz_re_im_hicp μ hρq2
      dsimp only [Q]
      unfold routhianQuadraticDiffQ
      simp only [dzConformal_ofReal, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, sq, Complex.ofReal_re, Complex.ofReal_im,
        hdz2q.1, hdz2q.2]
      norm_num
      constructor <;> ring
    have hρd : DifferentiableAt ℝ ρ p := hρc2.differentiableAt (by decide)
    have hud : DifferentiableAt ℝ u p := huc2.differentiableAt (by decide)
    have hexp_u : DifferentiableAt ℝ (fun q => Real.exp (-(2 * u q))) p :=
      Real.differentiable_exp.differentiableAt.comp p
        (((differentiableAt_const (2 : ℝ)).fun_mul hud).fun_neg)
    have hρx := hd1 (directions 0) hρc2
    have hρy := hd1 (directions 1) hρc2
    have hkx := hd1 (directions 0) hkc2
    have hky := hd1 (directions 1) hkc2
    have hux := hd1 (directions 0) huc2
    have huy := hd1 (directions 1) huc2
    have hYx := hd1 (directions 0) hYc2
    have hYy := hd1 (directions 1) hYc2
    have hρxx := hd2 (directions 0) (directions 0)
    have hρyy := hd2 (directions 1) (directions 1)
    have hρxy := hd2 (directions 0) (directions 1)
    unfold dxConformal dyConformal at hQ_ev
    refine ⟨?_, ?_⟩
    · have hev1 : (fun q => (Q q).re) =ᶠ[𝓝 p] _ := hQ_ev.mono fun _ h => h.1
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev1
      exact (((differentiableAt_const _).fun_mul
          (((differentiableAt_const _).fun_mul hρxx).fun_sub hρyy)).fun_sub
        ((differentiableAt_const _).fun_mul
          ((((differentiableAt_const _).fun_mul hρx).fun_mul
            ((differentiableAt_const _).fun_mul hkx)).fun_sub (hρy.fun_mul hky)))).fun_add
        (((differentiableAt_const _).fun_mul hρd).fun_mul
          (((((differentiableAt_const _).fun_mul hux).pow 2).fun_sub (huy.pow 2)).fun_add
            (hexp_u.fun_mul
              (((((differentiableAt_const _).fun_mul hYx).pow 2).fun_sub (hYy.pow 2))))))
    · have hev2 : (fun q => (Q q).im) =ᶠ[𝓝 p] _ := hQ_ev.mono fun _ h => h.2
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev2
      exact (((differentiableAt_const _).fun_mul
          ((differentiableAt_const _).fun_mul hρxy)).fun_add
        ((differentiableAt_const _).fun_mul
          ((((differentiableAt_const _).fun_mul hρx).fun_mul hky).fun_add
            (hρy.fun_mul ((differentiableAt_const _).fun_mul hkx))))).fun_sub
        (((differentiableAt_const _).fun_mul hρd).fun_mul
          ((((differentiableAt_const _).fun_mul hux).fun_mul huy).fun_add
            (hexp_u.fun_mul (((differentiableAt_const _).fun_mul hYx).fun_mul hYy))))
  have hcmul4 (v : OrbitPlane) {g : OrbitPlane → ℝ} (hg : DifferentiableAt ℝ g p) :
      directional v (fun q => 4 * g q) p = 4 * directional v g p := by
    rw [directional_mul_real v (differentiableAt_const 4) hg, directional_const, zero_mul, zero_add]
  have hdbar_re :
      (dbarConformal μ Q p).re =
        (1 / 2) * (μ⁻¹ * dxConformal (fun q => (Q q).re) p -
          dyConformal (fun q => (Q q).im) p) := by
    unfold dbarConformal
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    norm_num
    ring
  have hdzρ_re : (dzConformal μ (fun q => (ρ q : ℂ)) p).re = (1 / 2) * (μ⁻¹ * dxConformal ρ p) := by
    rw [dzConformal_ofReal]
    simp [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  change (dbarConformal μ Q p).re = _ at hre_noeth
  rw [hdbar_re] at hre_noeth
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
    Complex.neg_re, Complex.neg_im, hdzρ_re] at hre_noeth
  norm_num at hre_noeth
  have hdiv4 :
      μ⁻¹ * dxConformal (fun q => 4 * (Q q).re) p -
        dyConformal (fun q => 4 * (Q q).im) p =
          -2 * lamV * (μ⁻¹ * dxConformal ρ p) ^ 2 := by
    unfold dxConformal dyConformal
    rw [hcmul4 (directions 0) hQ_diff.1, hcmul4 (directions 1) hQ_diff.2]
    unfold dxConformal dyConformal at hre_noeth
    nlinarith [hre_noeth]
  refine ⟨hdiv4, fun {D} hD_meas hint_zero hpt hpos => ?_⟩
  have hcongr :
      (∫ q in D, (μ⁻¹ * dxConformal (fun r => 4 * (Q r).re) q -
        dyConformal (fun r => 4 * (Q r).im) q)) =
      (-2 * lamV) * (∫ q in D, (μ⁻¹ * dxConformal ρ q) ^ 2) := by
    calc
      (∫ q in D, (μ⁻¹ * dxConformal (fun r => 4 * (Q r).re) q -
          dyConformal (fun r => 4 * (Q r).im) q)) =
        (∫ q in D, (-2 * lamV) * (μ⁻¹ * dxConformal ρ q) ^ 2) := by
          refine MeasureTheory.setIntegral_congr_fun hD_meas fun q hq => ?_
          simpa only [neg_mul] using hpt q hq
      _ = (-2 * lamV) * (∫ q in D, (μ⁻¹ * dxConformal ρ q) ^ 2) :=
          MeasureTheory.integral_const_mul (-2 * lamV) _
  rw [hint_zero] at hcongr
  nlinarith [hcongr, hpos]

end TruthMines.Results.KerrDeSitterUniqueness
end
