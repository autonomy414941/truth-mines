module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import TruthMines.Results.KerrDeSitterUniqueness.LinearDiracAndAreaUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.StaticAndConnectedRigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-Spin Global Conservation Laws, Ultracold Neck Spin Ceiling, Doubly Extremal Soliton Core Elimination, and Self-Contained Linearized Type-D Decoupling (Theorems 21, 24, 25, 29, 31, 33)

Establishes five self-contained pillars for global compactness and non-bifurcation across all
subextremal spins `0 ≤ Λ |J| < Λ J_max = (1 / 4) √(2 √3 - 3)` on `N = 2` stationary axisymmetric
(`Ric(g) = Λ g`, `Λ > 0`) black hole exteriors:

1. **Theorem 24(2) & Theorem 31(1) — Global Area–Modulus–Spin Conservation (`4 π²`), Nariai Area
   Ceiling (`Λ min(A_b, A_c) ≤ 4 π`), Dual Surface-Gravity Divergence Law, and Principal-Eigenvalue
   Conformal Scale Floor (`∃ p₀ ∈ (0, π)², μ⁻² + 1 ≤ 2 Λ e^{2 a(p₀)}`)**:
   Proves the exact `V`- and `U`-divergence identities from `(conformalEqV, conformalEqU,
   conformalEqA) = 0` and integrates them end-to-end across `[0, π]²` on every
   `SmoothTwoHorizonConformalEinstein` exterior using strut-free `2π`-periodic polar axes
   (`v₀(x, 0) = e^{a(x, 0)}`, `v₀(x, π) = e^{a(x, π)}`).
2. **Theorem 33 — Strut-Free `S²`-Weighted Balance Identity Breaking `KdS / ℤ_k` Lens-Space Scaling**:
   Proves end-to-end on every `SmoothTwoHorizonConformalEinstein` exterior that
   `∫_{(0,π)²} sin y (Λ e^{2a} - 1 + |∇_μ ln(V / sin y)|² + |∇_μ Y|² / (4 V⁴)) =
    ∫_{(0,π)²} sin y (a - ln(V / sin y)) ≥ -2 π`.
3. **Theorem 24(4) & Theorem 25(2) — Closed-Form 1D Neck Ultracold Spin Ceiling
   `Λ |J|(u) ≤ (1 / 4) √(2 √3 - 3)`, Strict Cold-Throat Area Excess `8 π |J|(u) < A_throat(u)`,
   and Intrinsic `ℍ²`-Geodesic Convexity Throat Comparison (`u(1) - u(0) ≤ u'(0)`)**.
4. **Theorem 29 — Doubly Extremal Soliton Core Elimination on `ℝ × [a₂, b₂]`**:
   Proves the universal throat Virasoro slice decomposition of `4 Re 𝒬` relative to any
   `x`-independent throat `(a₀, u₀, Y₀, S₀)` (with zero `c₁` restriction) together with
   infinite-strip Routhian geodesic flux elimination forcing `(U₁ V₁) · F'(0) ≡ 0`.
5. **Theorem 21 Step 1(2) — Self-Contained Analytic Linearized Type-D Antisymmetric Mode
   Harmonic Decoupling (`4 ∂_μ ∂̄_μ f = 0 ⟹ δM_+ = δM_- = δT₁ = δT₂ ≡ 0`)**.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Directional Derivative Helpers -/

private theorem dir_contDiffAt_ac {k : ℕ} {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (v : OrbitPlane) (hf : ContDiffAt ℝ (k + 1 : ℕ) f p) :
    ContDiffAt ℝ k (directional v f) p := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ f) p :=
    hf.fderiv_right (m := k) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p h1

private theorem dir_exp_ac (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => Real.exp (f q)) p = Real.exp (f p) * directional v f p := by
  have h : HasFDerivAt (fun q => Real.exp (f q)) (Real.exp (f p) • fderiv ℝ f p) p :=
    (Real.hasDerivAt_exp (f p)).comp_hasFDerivAt p hf.hasFDerivAt
  unfold directional
  rw [h.fderiv, smul_apply, smul_eq_mul]

private theorem dir_log_ac (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hne : f p ≠ 0) :
    directional v (fun q => Real.log (f q)) p = directional v f p / f p := by
  have h : HasFDerivAt (fun q => Real.log (f q)) ((f p)⁻¹ • fderiv ℝ f p) p :=
    (Real.hasDerivAt_log hne).comp_hasFDerivAt p hf.hasFDerivAt
  unfold directional
  rw [h.fderiv, smul_apply, smul_eq_mul, inv_mul_eq_div]

private theorem dir_neg_ac (v : OrbitPlane) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    directional v (fun q => -f q) p = -directional v f p := by
  unfold directional; rw [fderiv_fun_neg]; rfl

private theorem dir_sin_fst_dx (p : OrbitPlane) :
    dxConformal (fun q : OrbitPlane => Real.sin q.1) p = Real.cos p.1 := by
  have h : HasFDerivAt (fun q : OrbitPlane => Real.sin q.1)
      (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold dxConformal directional
  rw [h.fderiv]
  simp [directions, radial]

private theorem dir_sin_fst_dy (p : OrbitPlane) :
    dyConformal (fun q : OrbitPlane => Real.sin q.1) p = 0 := by
  have h : HasFDerivAt (fun q : OrbitPlane => Real.sin q.1)
      (Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold dyConformal directional
  rw [h.fderiv]
  simp [directions, polar]

private theorem dir_cos_fst_dx (p : OrbitPlane) :
    dxConformal (fun q : OrbitPlane => Real.cos q.1) p = -Real.sin p.1 := by
  have h : HasFDerivAt (fun q : OrbitPlane => Real.cos q.1)
      ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold dxConformal directional
  rw [h.fderiv]
  simp [directions, radial]

private theorem dir_sin_snd_dx (p : OrbitPlane) :
    dxConformal (fun q : OrbitPlane => Real.sin q.2) p = 0 := by
  have h : HasFDerivAt (fun q : OrbitPlane => Real.sin q.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  unfold dxConformal directional
  rw [h.fderiv]
  simp [directions, radial]

private theorem dir_sin_snd_dy (p : OrbitPlane) :
    dyConformal (fun q : OrbitPlane => Real.sin q.2) p = Real.cos p.2 := by
  have h : HasFDerivAt (fun q : OrbitPlane => Real.sin q.2)
      (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  unfold dyConformal directional
  rw [h.fderiv]
  simp [directions, polar]

private theorem dir_cos_snd_dy (p : OrbitPlane) :
    dyConformal (fun q : OrbitPlane => Real.cos q.2) p = -Real.sin p.2 := by
  have h : HasFDerivAt (fun q : OrbitPlane => Real.cos q.2)
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  unfold dyConformal directional
  rw [h.fderiv]
  simp [directions, polar]

/-! ### 2. Theorem 24(2) & Theorem 31(1) — Global Area–Modulus–Spin Conservation & Conformal Scale Floor -/

/-- **Theorem 24(2a) — Exact Pointwise Area–Modulus–Spin & Dual Surface-Gravity Divergence Laws**:
From `(conformalEqV, conformalEqU, conformalEqA) = 0`,
`μ⁻² ∂_x(e^{-a}(V ∂_x a + ∂_x V)) + ∂_y(e^{-a}(V ∂_y a + ∂_y V)) = -Λ V e^a - V e^{-a} |∇_μ a|² - e^{-a} |∇_μ Y|² / (4 V³)`
and
`μ⁻² ∂_x(e^{-a}(U ∂_x a + ∂_x U)) + ∂_y(e^{-a}(U ∂_y a + ∂_y U)) = -Λ U e^a - U e^{-a} |∇_μ a|² + (3 / 4) U e^{-a} |∇_μ Y|² / V⁴`. -/
public theorem pointwise_area_modulus_and_surface_gravity_divergences
    {μ Λ : ℝ} {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU2 : ContDiffAt ℝ 2 U p) (hV2 : ContDiffAt ℝ 2 V p) (ha2 : ContDiffAt ℝ 2 a p)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0)
    (heqV : conformalEqV μ Λ U V a Y p = 0)
    (heqU : conformalEqU μ Λ U V a Y p = 0)
    (heqA : conformalEqA μ U V a Y p = 0) :
    (μ⁻¹ ^ 2 * dxConformal (fun q => Real.exp (-a q) * (V q * dxConformal a q + dxConformal V q)) p +
        dyConformal (fun q => Real.exp (-a q) * (V q * dyConformal a q + dyConformal V q)) p =
      -(Λ * V p * Real.exp (a p) +
        V p * Real.exp (-a p) * conformalDot μ a a p +
        Real.exp (-a p) * conformalDot μ Y Y p / (4 * (V p) ^ 3))) ∧
    (μ⁻¹ ^ 2 * dxConformal (fun q => Real.exp (-a q) * (U q * dxConformal a q + dxConformal U q)) p +
        dyConformal (fun q => Real.exp (-a q) * (U q * dyConformal a q + dyConformal U q)) p =
      -(Λ * U p * Real.exp (a p) +
        U p * Real.exp (-a p) * conformalDot μ a a p -
        (3 / 4) * U p * Real.exp (-a p) * conformalDot μ Y Y p / (V p) ^ 4)) := by
  have hUd : DifferentiableAt ℝ U p := hU2.differentiableAt (by decide)
  have hVd : DifferentiableAt ℝ V p := hV2.differentiableAt (by decide)
  have had : DifferentiableAt ℝ a p := ha2.differentiableAt (by decide)
  have hnad : DifferentiableAt ℝ (fun q => -a q) p := had.fun_neg
  have hexp_d : DifferentiableAt ℝ (fun q => Real.exp (-a q)) p := Real.differentiable_exp.differentiableAt.comp p hnad
  have hUdx : DifferentiableAt ℝ (dxConformal U) p :=
    (dir_contDiffAt_ac (k := 1) (directions 0) hU2).differentiableAt (by decide)
  have hUdy : DifferentiableAt ℝ (dyConformal U) p :=
    (dir_contDiffAt_ac (k := 1) (directions 1) hU2).differentiableAt (by decide)
  have hVdx : DifferentiableAt ℝ (dxConformal V) p :=
    (dir_contDiffAt_ac (k := 1) (directions 0) hV2).differentiableAt (by decide)
  have hVdy : DifferentiableAt ℝ (dyConformal V) p :=
    (dir_contDiffAt_ac (k := 1) (directions 1) hV2).differentiableAt (by decide)
  have hadx : DifferentiableAt ℝ (dxConformal a) p :=
    (dir_contDiffAt_ac (k := 1) (directions 0) ha2).differentiableAt (by decide)
  have hady : DifferentiableAt ℝ (dyConformal a) p :=
    (dir_contDiffAt_ac (k := 1) (directions 1) ha2).differentiableAt (by decide)
  have hexp_dx : dxConformal (fun q => Real.exp (-a q)) p = -Real.exp (-a p) * dxConformal a p := by
    unfold dxConformal
    rw [dir_exp_ac (directions 0) hnad, dir_neg_ac]
    ring
  have hexp_dy : dyConformal (fun q => Real.exp (-a q)) p = -Real.exp (-a p) * dyConformal a p := by
    unfold dyConformal
    rw [dir_exp_ac (directions 1) hnad, dir_neg_ac]
    ring
  have hLapA : conformalLaplacian μ a p =
      conformalDot μ U V p / (U p * V p) + conformalDot μ Y Y p / (4 * (V p) ^ 4) := by
    unfold conformalEqA at heqA; linarith
  have hLapV : conformalLaplacian μ V p =
      -(conformalDot μ U V p / U p + conformalDot μ Y Y p / (2 * (V p) ^ 3) +
        Λ * Real.exp (2 * a p) * V p) := by
    unfold conformalEqV at heqV; linarith
  have hLapU : conformalLaplacian μ U p =
      -(conformalDot μ U V p / V p - U p * conformalDot μ Y Y p / (2 * (V p) ^ 4) +
        Λ * Real.exp (2 * a p) * U p) := by
    unfold conformalEqU at heqU; linarith
  have hexp_prod : Real.exp (-a p) * Real.exp (2 * a p) = Real.exp (a p) := by
    rw [← Real.exp_add]; ring_nf
  constructor
  · have hVx : dxConformal (fun q => Real.exp (-a q) * (V q * dxConformal a q + dxConformal V q)) p =
        -Real.exp (-a p) * dxConformal a p * (V p * dxConformal a p + dxConformal V p) +
          Real.exp (-a p) * (dxConformal V p * dxConformal a p + V p * dxConformal (dxConformal a) p +
            dxConformal (dxConformal V) p) := by
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) hexp_d ((hVd.fun_mul hadx).fun_add hVdx),
          directional_add_real (directions 0) (hVd.fun_mul hadx) hVdx,
          directional_mul_real (directions 0) hVd hadx]
      change dxConformal (fun q => Real.exp (-a q)) p * _ + _ = _
      rw [hexp_dx]; unfold dxConformal; ring
    have hVy : dyConformal (fun q => Real.exp (-a q) * (V q * dyConformal a q + dyConformal V q)) p =
        -Real.exp (-a p) * dyConformal a p * (V p * dyConformal a p + dyConformal V p) +
          Real.exp (-a p) * (dyConformal V p * dyConformal a p + V p * dyConformal (dyConformal a) p +
            dyConformal (dyConformal V) p) := by
      change directional (directions 1) _ p = _
      rw [directional_mul_real (directions 1) hexp_d ((hVd.fun_mul hady).fun_add hVdy),
          directional_add_real (directions 1) (hVd.fun_mul hady) hVdy,
          directional_mul_real (directions 1) hVd hady]
      change dyConformal (fun q => Real.exp (-a q)) p * _ + _ = _
      rw [hexp_dy]; unfold dyConformal; ring
    rw [hVx, hVy]
    have hcomb :
        μ⁻¹ ^ 2 *
            (-Real.exp (-a p) * dxConformal a p * (V p * dxConformal a p + dxConformal V p) +
              Real.exp (-a p) * (dxConformal V p * dxConformal a p + V p * dxConformal (dxConformal a) p +
                dxConformal (dxConformal V) p)) +
          (-Real.exp (-a p) * dyConformal a p * (V p * dyConformal a p + dyConformal V p) +
            Real.exp (-a p) * (dyConformal V p * dyConformal a p + V p * dyConformal (dyConformal a) p +
              dyConformal (dyConformal V) p)) =
        Real.exp (-a p) * (V p * conformalLaplacian μ a p + conformalLaplacian μ V p -
          V p * conformalDot μ a a p) := by
      unfold conformalLaplacian conformalDot; ring
    rw [hcomb, hLapA, hLapV]
    have hV4 : (V p) ^ 4 ≠ 0 := pow_ne_zero 4 hVne
    have hV3 : (V p) ^ 3 ≠ 0 := pow_ne_zero 3 hVne
    have halg :
        Real.exp (-a p) *
          (V p * (conformalDot μ U V p / (U p * V p) + conformalDot μ Y Y p / (4 * (V p) ^ 4)) +
            -(conformalDot μ U V p / U p + conformalDot μ Y Y p / (2 * (V p) ^ 3) +
              Λ * Real.exp (2 * a p) * V p) -
            V p * conformalDot μ a a p) =
        -(Λ * V p * (Real.exp (-a p) * Real.exp (2 * a p)) +
          V p * Real.exp (-a p) * conformalDot μ a a p +
          Real.exp (-a p) * conformalDot μ Y Y p / (4 * (V p) ^ 3)) := by
      field_simp [hUne, hVne]; ring
    rw [halg, hexp_prod]
  · have hUx : dxConformal (fun q => Real.exp (-a q) * (U q * dxConformal a q + dxConformal U q)) p =
        -Real.exp (-a p) * dxConformal a p * (U p * dxConformal a p + dxConformal U p) +
          Real.exp (-a p) * (dxConformal U p * dxConformal a p + U p * dxConformal (dxConformal a) p +
            dxConformal (dxConformal U) p) := by
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) hexp_d ((hUd.fun_mul hadx).fun_add hUdx),
          directional_add_real (directions 0) (hUd.fun_mul hadx) hUdx,
          directional_mul_real (directions 0) hUd hadx]
      change dxConformal (fun q => Real.exp (-a q)) p * _ + _ = _
      rw [hexp_dx]; unfold dxConformal; ring
    have hUy : dyConformal (fun q => Real.exp (-a q) * (U q * dyConformal a q + dyConformal U q)) p =
        -Real.exp (-a p) * dyConformal a p * (U p * dyConformal a p + dyConformal U p) +
          Real.exp (-a p) * (dyConformal U p * dyConformal a p + U p * dyConformal (dyConformal a) p +
            dyConformal (dyConformal U) p) := by
      change directional (directions 1) _ p = _
      rw [directional_mul_real (directions 1) hexp_d ((hUd.fun_mul hady).fun_add hUdy),
          directional_add_real (directions 1) (hUd.fun_mul hady) hUdy,
          directional_mul_real (directions 1) hUd hady]
      change dyConformal (fun q => Real.exp (-a q)) p * _ + _ = _
      rw [hexp_dy]; unfold dyConformal; ring
    rw [hUx, hUy]
    have hcomb :
        μ⁻¹ ^ 2 *
            (-Real.exp (-a p) * dxConformal a p * (U p * dxConformal a p + dxConformal U p) +
              Real.exp (-a p) * (dxConformal U p * dxConformal a p + U p * dxConformal (dxConformal a) p +
                dxConformal (dxConformal U) p)) +
          (-Real.exp (-a p) * dyConformal a p * (U p * dyConformal a p + dyConformal U p) +
            Real.exp (-a p) * (dyConformal U p * dyConformal a p + U p * dyConformal (dyConformal a) p +
              dyConformal (dyConformal U) p)) =
        Real.exp (-a p) * (U p * conformalLaplacian μ a p + conformalLaplacian μ U p -
          U p * conformalDot μ a a p) := by
      unfold conformalLaplacian conformalDot; ring
    rw [hcomb, hLapA, hLapU]
    have halg :
        Real.exp (-a p) *
          (U p * (conformalDot μ U V p / (U p * V p) + conformalDot μ Y Y p / (4 * (V p) ^ 4)) +
            -(conformalDot μ U V p / V p - U p * conformalDot μ Y Y p / (2 * (V p) ^ 4) +
              Λ * Real.exp (2 * a p) * U p) -
            U p * conformalDot μ a a p) =
        -(Λ * U p * (Real.exp (-a p) * Real.exp (2 * a p)) +
          U p * Real.exp (-a p) * conformalDot μ a a p -
          (3 / 4) * U p * Real.exp (-a p) * conformalDot μ Y Y p / (V p) ^ 4) := by
      field_simp [hUne, hVne]; ring
    rw [halg, hexp_prod]

/-- **Theorem 24(2b) — End-to-End Global Area–Modulus–Spin Conservation Law (`4 π²`) and
Universal Nariai Area Ceiling on `SmoothTwoHorizonConformalEinstein`**:
On every smooth strut-free (`2π`-periodic polar axis) two-horizon exterior
`SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam`:
1. `Λ ∫_0^π A(x) dx + 2π ∫_{(0,π)²} e^{-a}(V |∇_μ a|² + |∇_μ Y|² / (4 V³)) = 4 π²`;
2. `Λ ∫_0^π A(x) dx ≤ 4 π²`;
3. Whenever `min(A_b, A_c) ≤ A(x)` for all `x ∈ [0, π]` (Theorem 13 slice area comparison),
   `Λ min(A_b, A_c) ≤ 4 π`. -/
public theorem smoothTwoHorizon_global_area_modulus_spin_conservation
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    (Λ * (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) +
        2 * Real.pi *
          (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
            Real.exp (-a p) *
              (V p * conformalDot μ a a p + conformalDot μ Y Y p / (4 * (V p) ^ 3))) =
      4 * Real.pi ^ 2) ∧
    (Λ * (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) ≤
      4 * Real.pi ^ 2) ∧
    ((∀ x ∈ Icc (0 : ℝ) Real.pi,
        min (horizonAreaFromConformal 0 Real.pi 0 V a)
            (horizonAreaFromConformal 0 Real.pi Real.pi V a) ≤
          horizonAreaFromConformal 0 Real.pi x V a) →
      Λ * min (horizonAreaFromConformal 0 Real.pi 0 V a)
              (horizonAreaFromConformal 0 Real.pi Real.pi V a) ≤
        4 * Real.pi) := by
  rcases hS with ⟨_hμ, hΛ, Ω, u₀, v₀, _lam₀, jx₀, jy₀, hO, hSub, hu₀_c3, hv₀_c3, ha_c3,
    _hlam₀_c3, hjx_c1, hjy_c1, _hY_c3, hu₀_pos, hv₀_pos, hU_fac, hV_fac, _hlam_fac,
    hjx_fac, hjy_fac, ha_nx, _ha_ny, hv₀_nx, _hu₀_ny, heqV, heqU, _heqY, heqA,
    _hvirS, _hvirI, _hCoul, hAxis2pi⟩
  let D := orbitRect 0 Real.pi 0 Real.pi
  let D_oo := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hsin1_c3 : ContDiffOn ℝ 3 (fun p : OrbitPlane => Real.sin p.1) Ω :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hsin2_c3 : ContDiffOn ℝ 3 (fun p : OrbitPlane => Real.sin p.2) Ω :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  have hU_c3 : ContDiffOn ℝ 3 U Ω := (hsin1_c3.mul hu₀_c3).congr (fun p hp => hU_fac p hp)
  have hV_c3 : ContDiffOn ℝ 3 V Ω := (hsin2_c3.mul hv₀_c3).congr (fun p hp => hV_fac p hp)
  let Gx : OrbitPlane → ℝ := fun q =>
    μ⁻¹ ^ 2 * (Real.exp (-a q) * (V q * dxConformal a q + dxConformal V q))
  let Gy : OrbitPlane → ℝ := fun q =>
    Real.exp (-a q) * (V q * dyConformal a q + dyConformal V q)
  have hexp_na_c2 : ContDiffOn ℝ 2 (fun q => Real.exp (-a q)) Ω :=
    Real.contDiff_exp.comp_contDiffOn (ha_c3.of_le (by norm_num)).neg
  have hGx_c1 : ContDiffOn ℝ 1 Gx Ω := by
    refine contDiffOn_const.mul ((hexp_na_c2.of_le (by norm_num)).mul ?_)
    exact ((hV_c3.of_le (by norm_num)).mul
      ((contDiffOn_dxConformal (k := 2) hO ha_c3).of_le (by norm_num))).add
      ((contDiffOn_dxConformal (k := 2) hO hV_c3).of_le (by norm_num))
  have hGy_c1 : ContDiffOn ℝ 1 Gy Ω := by
    refine (hexp_na_c2.of_le (by norm_num)).mul ?_
    exact ((hV_c3.of_le (by norm_num)).mul
      ((contDiffOn_dyConformal (k := 2) hO ha_c3).of_le (by norm_num))).add
      ((contDiffOn_dyConformal (k := 2) hO hV_c3).of_le (by norm_num))
  -- Continuous global source representation on `D`:
  let S_area : OrbitPlane → ℝ := fun p => Λ * V p * Real.exp (a p)
  let S_def : OrbitPlane → ℝ := fun p =>
    Real.exp (-a p) *
      (V p * conformalDot μ a a p +
        (1 / 4) * V p *
          (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 +
            (Real.sin p.2 * jy₀ p) ^ 2))
  have hS_area_cont : ContinuousOn S_area D := by
    refine (continuousOn_const.mul (hV_c3.continuousOn.mono hSub)).mul ?_
    exact Real.continuous_exp.comp_continuousOn (ha_c3.continuousOn.mono hSub)
  have hdot_a_cont : ContinuousOn (conformalDot μ a a) D := by
    unfold conformalDot
    have hdx_a := (contDiffOn_dxConformal (k := 2) hO ha_c3).continuousOn.mono hSub
    have hdy_a := (contDiffOn_dyConformal (k := 2) hO ha_c3).continuousOn.mono hSub
    exact (continuousOn_const.mul (hdx_a.mul hdx_a)).add (hdy_a.mul hdy_a)
  have hS_def_cont : ContinuousOn S_def D := by
    have hexp_c := Real.continuous_exp.comp_continuousOn (ha_c3.continuousOn.mono hSub).neg
    have hVc := hV_c3.continuousOn.mono hSub
    have hs1 : ContinuousOn (fun p : OrbitPlane => Real.sin p.1) D :=
      (Real.continuous_sin.comp continuous_fst).continuousOn
    have hs2 : ContinuousOn (fun p : OrbitPlane => Real.sin p.2) D :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have hjx_c := hjx_c1.continuousOn.mono hSub
    have hjy_c := hjy_c1.continuousOn.mono hSub
    refine hexp_c.mul ((hVc.mul hdot_a_cont).add ((continuousOn_const.mul hVc).mul ?_))
    exact (continuousOn_const.mul (((hs1.mul hs2).mul hjx_c).pow 2)).add
      ((hs2.mul hjy_c).pow 2)
  have hdiv_cont : ContinuousOn (fun p => dxConformal Gx p + dyConformal Gy p) D :=
    ((contDiffOn_dxConformal (k := 0) hO hGx_c1).continuousOn.mono hSub).add
      ((contDiffOn_dyConformal (k := 0) hO hGy_c1).continuousOn.mono hSub)
  -- Pointwise identity on `D_oo`, extended to `D` by continuity:
  have hdiv_ioo : ∀ p ∈ D_oo,
      dxConformal Gx p + dyConformal Gy p = -(S_area p + S_def p) := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hUp : 0 < U p := by
      rw [hU_fac p hpΩ]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (hu₀_pos p hpD)
    have hVp : 0 < V p := by
      rw [hV_fac p hpΩ]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hpt := (pointwise_area_modulus_and_surface_gravity_divergences
      ((hU_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num))
      ((hV_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num))
      ((ha_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num))
      hUp.ne' hVp.ne' (heqV p hp) (heqU p hp) (heqA p hp)).1
    have hGx_dx : dxConformal Gx p =
        μ⁻¹ ^ 2 * dxConformal (fun q => Real.exp (-a q) * (V q * dxConformal a q + dxConformal V q)) p := by
      have hd : DifferentiableAt ℝ
          (fun q => Real.exp (-a q) * (V q * dxConformal a q + dxConformal V q)) p := by
        have hc1 : ContDiffOn ℝ 1
            (fun q => Real.exp (-a q) * (V q * dxConformal a q + dxConformal V q)) Ω :=
          (hexp_na_c2.of_le (by norm_num)).mul
            (((hV_c3.of_le (by norm_num)).mul
              ((contDiffOn_dxConformal (k := 2) hO ha_c3).of_le (by norm_num))).add
              ((contDiffOn_dxConformal (k := 2) hO hV_c3).of_le (by norm_num)))
        exact (hc1.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hd, directional_const]
      unfold dxConformal; ring
    have hj_id : conformalDot μ Y Y p / (4 * (V p) ^ 3) =
        (1 / 4) * V p *
          (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 +
            (Real.sin p.2 * jy₀ p) ^ 2) := by
      have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) := by
        have h := hjx_fac p hp
        have hV2ne : (V p) ^ 2 ≠ 0 := pow_ne_zero 2 hVp.ne'
        exact (div_eq_iff hV2ne).mp h |>.trans (mul_comm _ _)
      have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) := by
        have h := hjy_fac p hp
        have hV2ne : (V p) ^ 2 ≠ 0 := pow_ne_zero 2 hVp.ne'
        exact (div_eq_iff hV2ne).mp h |>.trans (mul_comm _ _)
      unfold conformalDot
      rw [hxY, hyY]
      have hVne := hVp.ne'
      field_simp [hVne]
    dsimp only [Gy, S_area, S_def] at hpt ⊢
    rw [hGx_dx, hpt]
    have hmul : Real.exp (-a p) * conformalDot μ Y Y p / (4 * (V p) ^ 3) =
        Real.exp (-a p) * (conformalDot μ Y Y p / (4 * (V p) ^ 3)) := by ring
    rw [hmul, hj_id]; ring
  have hdiv_D : ∀ p ∈ D, dxConformal Gx p + dyConformal Gy p = -(S_area p + S_def p) :=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos hdiv_cont
      (hS_area_cont.add hS_def_cont).neg hdiv_ioo
  -- Boundary values of `Gx` on `{0, π} × [0, π]` and `Gy` on `[0, π] × {0, π}`:
  have hV_dx_eq : ∀ q ∈ Ω, dxConformal V q = Real.sin q.2 * dxConformal v₀ q := by
    intro q hq
    have hev : V =ᶠ[𝓝 q] fun r => Real.sin r.2 * v₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hq) hV_fac
    have hs_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
      (hsin2_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hv_d : DifferentiableAt ℝ v₀ q :=
      (hv₀_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    change directional (directions 0) V q = Real.sin q.2 * dxConformal v₀ q
    rw [directional_congr (directions 0) hev, directional_mul_real (directions 0) hs_d hv_d]
    change dxConformal (fun r : OrbitPlane => Real.sin r.2) q * v₀ q +
      Real.sin q.2 * dxConformal v₀ q = _
    rw [dir_sin_snd_dx]; ring
  have hV_dy_eq : ∀ q ∈ Ω,
      dyConformal V q = Real.cos q.2 * v₀ q + Real.sin q.2 * dyConformal v₀ q := by
    intro q hq
    have hev : V =ᶠ[𝓝 q] fun r => Real.sin r.2 * v₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hq) hV_fac
    have hs_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
      (hsin2_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hv_d : DifferentiableAt ℝ v₀ q :=
      (hv₀_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    change directional (directions 1) V q = Real.cos q.2 * v₀ q + Real.sin q.2 * dyConformal v₀ q
    rw [directional_congr (directions 1) hev, directional_mul_real (directions 1) hs_d hv_d]
    change dyConformal (fun r : OrbitPlane => Real.sin r.2) q * v₀ q +
      Real.sin q.2 * dyConformal v₀ q = _
    rw [dir_sin_snd_dy]
  have hGx_bnd : ∀ y ∈ Icc (0 : ℝ) Real.pi, Gx (Real.pi, y) - Gx (0, y) = 0 := by
    intro y hy
    have h0Ω : ((0, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩
    have hπΩ : ((Real.pi, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩
    dsimp only [Gx]
    rw [(ha_nx y hy).1, (ha_nx y hy).2, hV_dx_eq (0, y) h0Ω, hV_dx_eq (Real.pi, y) hπΩ,
        (hv₀_nx y hy).1, (hv₀_nx y hy).2]
    ring
  have hGy_bnd : ∀ x ∈ Icc (0 : ℝ) Real.pi, Gy (x, Real.pi) - Gy (x, 0) = -2 := by
    intro x hx
    have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨le_refl 0, hpi_le⟩⟩
    have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨hpi_le, le_refl _⟩⟩
    dsimp only [Gy]
    rw [hV_fac (x, 0) h0Ω, hV_fac (x, Real.pi) hπΩ,
        hV_dy_eq (x, 0) h0Ω, hV_dy_eq (x, Real.pi) hπΩ]
    simp only [Real.sin_zero, Real.sin_pi, Real.cos_zero, Real.cos_pi, zero_mul, add_zero, one_mul]
    rw [(hAxis2pi x hx).1, (hAxis2pi x hx).2]
    have h1 : Real.exp (-a (x, 0)) * Real.exp (a (x, 0)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : Real.exp (-a (x, Real.pi)) * (-1 * Real.exp (a (x, Real.pi))) = -1 := by
      calc Real.exp (-a (x, Real.pi)) * (-1 * Real.exp (a (x, Real.pi)))
          = -(Real.exp (-a (x, Real.pi)) * Real.exp (a (x, Real.pi))) := by ring
        _ = -1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  -- Integrate over `D = [0, π]²`:
  have hi_Gx : IntegrableOn (dxConformal Gx) D volume :=
    ((contDiffOn_dxConformal (k := 0) hO hGx_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_Gy : IntegrableOn (dyConformal Gy) D volume :=
    ((contDiffOn_dyConformal (k := 0) hO hGy_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_area : IntegrableOn S_area D volume :=
    hS_area_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_def : IntegrableOn S_def D volume :=
    hS_def_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hint_lhs :
      (∫ p in D, (dxConformal Gx p + dyConformal Gy p)) = -2 * Real.pi := by
    rw [integral_add hi_Gx hi_Gy,
        rect_integral_dxConformal_eq_boundary hpi_le hpi_le hO hSub hGx_c1,
        rect_integral_dyConformal_eq_boundary hpi_le hpi_le hO hSub hGy_c1]
    have hIx : (∫ y in (0 : ℝ)..Real.pi, (Gx (Real.pi, y) - Gx (0, y))) = 0 := by
      have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi, Gx (Real.pi, y) - Gx (0, y) = 0 := by
        intro y hy; rw [uIcc_of_le hpi_le] at hy; exact hGx_bnd y hy
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hIy : (∫ x in (0 : ℝ)..Real.pi, (Gy (x, Real.pi) - Gy (x, 0))) = -2 * Real.pi := by
      have hc : ∀ x ∈ uIcc (0 : ℝ) Real.pi, Gy (x, Real.pi) - Gy (x, 0) = (-2 : ℝ) := by
        intro x hx; rw [uIcc_of_le hpi_le] at hx; exact hGy_bnd x hx
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  have hint_rhs :
      (∫ p in D, (dxConformal Gx p + dyConformal Gy p)) =
        -((∫ p in D, S_area p) + (∫ p in D, S_def p)) := by
    rw [setIntegral_congr_fun (orbitRect_measurableSet 0 Real.pi 0 Real.pi) hdiv_D,
        integral_neg, integral_add hi_area hi_def]
  have hsum_eq : (∫ p in D, S_area p) + (∫ p in D, S_def p) = 2 * Real.pi := by
    linarith
  -- Relate `2π ∫_D S_area` to `Λ ∫_0^π horizonAreaFromConformal 0 π x V a dx`:
  have harea_fubini :
      2 * Real.pi * (∫ p in D, S_area p) =
        Λ * (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) := by
    have hfub : (∫ p in D, S_area p) =
        ∫ x in (0 : ℝ)..Real.pi, (Λ * ∫ y in (0 : ℝ)..Real.pi, V (x, y) * Real.exp (a (x, y))) := by
      dsimp only [D, orbitRect] at hi_area ⊢
      rw [Measure.volume_eq_prod ℝ ℝ] at hi_area ⊢
      rw [setIntegral_prod S_area hi_area, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hpi_le]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
      dsimp only [S_area]
      have heq_fn : (fun y : ℝ => Λ * V (x, y) * Real.exp (a (x, y))) =
          fun y : ℝ => Λ * (V (x, y) * Real.exp (a (x, y))) := by funext y; ring
      rw [heq_fn, intervalIntegral.integral_const_mul]
    rw [hfub]
    have hpull : (∫ x in (0 : ℝ)..Real.pi,
          Λ * ∫ y in (0 : ℝ)..Real.pi, V (x, y) * Real.exp (a (x, y))) =
        Λ * ∫ x in (0 : ℝ)..Real.pi,
          ∫ y in (0 : ℝ)..Real.pi, V (x, y) * Real.exp (a (x, y)) :=
      intervalIntegral.integral_const_mul Λ _
    rw [hpull]
    have h2pi : (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) =
        (2 * Real.pi) * ∫ x in (0 : ℝ)..Real.pi,
          ∫ y in (0 : ℝ)..Real.pi, V (x, y) * Real.exp (a (x, y)) := by
      unfold horizonAreaFromConformal
      exact intervalIntegral.integral_const_mul (2 * Real.pi) _
    rw [h2pi]; ring
  -- Relate `∫_D S_def` to `∫_{D_oo} e^{-a}(V |∇_μ a|² + |∇_μ Y|²/(4 V³))`:
  have hdef_ioo :
      (∫ p in D, S_def p) =
        ∫ p in D_oo,
          Real.exp (-a p) *
            (V p * conformalDot μ a a p + conformalDot μ Y Y p / (4 * (V p) ^ 3)) := by
    rw [← setIntegral_Ioo_prod_eq_orbitRect]
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hVp : 0 < V p := by
      rw [hV_fac p hpΩ]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) := by
      have h := hjx_fac p hp
      exact (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp h |>.trans (mul_comm _ _)
    have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) := by
      have h := hjy_fac p hp
      exact (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp h |>.trans (mul_comm _ _)
    dsimp only [S_def]
    unfold conformalDot
    rw [hxY, hyY]
    have hVne := hVp.ne'
    field_simp [hVne]
  have hmain_eq :
      Λ * (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) +
        2 * Real.pi *
          (∫ p in D_oo,
            Real.exp (-a p) *
              (V p * conformalDot μ a a p + conformalDot μ Y Y p / (4 * (V p) ^ 3))) =
      4 * Real.pi ^ 2 := by
    rw [← harea_fubini, ← hdef_ioo]
    nlinarith [hsum_eq]
  have hdef_nonneg : 0 ≤ ∫ p in D, S_def p := by
    refine setIntegral_nonneg (orbitRect_measurableSet 0 Real.pi 0 Real.pi) fun p hp => ?_
    dsimp only [S_def]
    have hVp_nn : 0 ≤ V p := by
      rw [hV_fac p (hSub hp)]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2) (hv₀_pos p hp).le
    have hdot_nn : 0 ≤ conformalDot μ a a p := by
      unfold conformalDot
      exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hj_nn : 0 ≤ (1 / 4) * V p *
        (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 + (Real.sin p.2 * jy₀ p) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hVp_nn)
        (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg hVp_nn hdot_nn) hj_nn)
  have harea_le :
      Λ * (∫ x in (0 : ℝ)..Real.pi, horizonAreaFromConformal 0 Real.pi x V a) ≤
        4 * Real.pi ^ 2 := by
    rw [← harea_fubini]
    nlinarith [hsum_eq, hdef_nonneg, Real.pi_pos]
  refine ⟨hmain_eq, harea_le, ?_⟩
  intro hSliceMin
  let Amin := min (horizonAreaFromConformal 0 Real.pi 0 V a)
                  (horizonAreaFromConformal 0 Real.pi Real.pi V a)
  let indA : OrbitPlane → ℝ := D.indicator S_area
  have hint_ind : Integrable indA (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (integrable_indicator_iff (orbitRect_measurableSet 0 Real.pi 0 Real.pi)).mpr hi_area
  have hi_slice_ind : IntegrableOn (fun x : ℝ => ∫ y : ℝ, indA (x, y)) (Icc 0 Real.pi) volume :=
    hint_ind.integral_prod_left.integrableOn
  have hi_slice : IntegrableOn
      (fun x : ℝ => ∫ y in Icc (0 : ℝ) Real.pi, S_area (x, y))
      (Icc 0 Real.pi) volume := by
    refine hi_slice_ind.congr_fun (fun x hx => ?_) measurableSet_Icc
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [indA, D, orbitRect]
    by_cases hy : y ∈ Icc (0 : ℝ) Real.pi
    · have hxy : (x, y) ∈ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi := ⟨hx, hy⟩
      rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hy]
    · have hnxy : (x, y) ∉ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi := fun h => hy h.2
      rw [Set.indicator_of_notMem hnxy, Set.indicator_of_notMem hy]
  have hi_c : IntegrableOn (fun _ : ℝ => (Λ / (2 * Real.pi)) * Amin) (Icc 0 Real.pi) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hslice_ge : ∀ x ∈ Icc (0 : ℝ) Real.pi,
      (Λ / (2 * Real.pi)) * Amin ≤ ∫ y in Icc (0 : ℝ) Real.pi, S_area (x, y) := by
    intro x hx
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
    dsimp only [S_area]
    have heq_fn : (fun y : ℝ => Λ * V (x, y) * Real.exp (a (x, y))) =
        fun y : ℝ => (Λ / (2 * Real.pi)) * ((2 * Real.pi) * (V (x, y) * Real.exp (a (x, y)))) := by
      funext y
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi_ne]
    rw [heq_fn, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hle := hSliceMin x hx
    unfold horizonAreaFromConformal at hle
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hmono_area :
      (∫ _ in Icc (0 : ℝ) Real.pi, (Λ / (2 * Real.pi)) * Amin) ≤
        ∫ x in Icc (0 : ℝ) Real.pi, ∫ y in Icc (0 : ℝ) Real.pi, S_area (x, y) :=
    setIntegral_mono_on hi_c hi_slice measurableSet_Icc hslice_ge
  have hfub_eq :
      (∫ x in Icc (0 : ℝ) Real.pi, ∫ y in Icc (0 : ℝ) Real.pi, S_area (x, y)) =
        ∫ p in D, S_area p := by
    dsimp only [D, orbitRect] at hi_area ⊢
    rw [Measure.volume_eq_prod ℝ ℝ] at hi_area ⊢
    exact (setIntegral_prod S_area hi_area).symm
  rw [hfub_eq, setIntegral_const, Real.volume_real_Icc_of_le hpi_le, sub_zero, smul_eq_mul] at hmono_area
  have h2pi_S : 2 * Real.pi * (∫ p in D, S_area p) ≤ 4 * Real.pi ^ 2 := by
    nlinarith [hsum_eq, hdef_nonneg, Real.pi_pos]
  have hcancel : 2 * Real.pi * (Real.pi * (Λ / (2 * Real.pi) * Amin)) = Real.pi * (Λ * Amin) := by
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi_ne]
  have hmul2pi := mul_le_mul_of_nonneg_left hmono_area (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [hcancel] at hmul2pi
  nlinarith [hmul2pi, h2pi_S, Real.pi_pos]

/-- **Theorem 31(1) — Universal Principal-Eigenvalue Conformal Scale Floor on
`SmoothTwoHorizonConformalEinstein`**:
Testing `-Δ_μ(U V) = 2 Λ e^{2a} (U V)` against the Dirichlet principal eigenfunction
`φ(x, y) = sin x sin y` on `[0, π]²` yields the exact identity
`∫_{[0,π]²} 2 Λ e^{2a} (U V) sin x sin y = (μ⁻² + 1) ∫_{[0,π]²} (U V) sin x sin y`
and proves `∃ p₀ ∈ (0, π)², μ⁻² + 1 ≤ 2 Λ e^{2 a(p₀)}`, ruling out global collapse of `e^{2a}`
across all spins `J` and conformal moduli `μ ≠ 0`. -/
public theorem smoothTwoHorizon_principal_eigenvalue_conformal_floor
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    ((∫ p in orbitRect 0 Real.pi 0 Real.pi,
        2 * Λ * Real.exp (2 * a p) * (U p * V p) * (Real.sin p.1 * Real.sin p.2)) =
      (μ⁻¹ ^ 2 + 1) *
        (∫ p in orbitRect 0 Real.pi 0 Real.pi,
          (U p * V p) * (Real.sin p.1 * Real.sin p.2))) ∧
    (∃ p₀ ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
      μ⁻¹ ^ 2 + 1 ≤ 2 * Λ * Real.exp (2 * a p₀)) := by
  rcases hS with ⟨_hμ, _hΛ, Ω, u₀, v₀, _lam₀, _jx₀, _jy₀, hO, hSub, hu₀_c3, hv₀_c3, ha_c3,
    _hlam₀_c3, _hjx_c1, _hjy_c1, _hY_c3, hu₀_pos, hv₀_pos, hU_fac, hV_fac, _hlam_fac,
    _hjx_fac, _hjy_fac, _ha_nx, _ha_ny, _hv₀_nx, _hu₀_ny, heqV, heqU, _heqY, _heqA,
    _hvirS, _hvirI, _hCoul, _hAxis2pi⟩
  let D := orbitRect 0 Real.pi 0 Real.pi
  let D_oo := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hsin1_c3 : ContDiffOn ℝ 3 (fun p : OrbitPlane => Real.sin p.1) Ω :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hsin2_c3 : ContDiffOn ℝ 3 (fun p : OrbitPlane => Real.sin p.2) Ω :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  have hU_c3 : ContDiffOn ℝ 3 U Ω := (hsin1_c3.mul hu₀_c3).congr (fun p hp => hU_fac p hp)
  have hV_c3 : ContDiffOn ℝ 3 V Ω := (hsin2_c3.mul hv₀_c3).congr (fun p hp => hV_fac p hp)
  let ρ : OrbitPlane → ℝ := fun q => U q * V q
  let φ : OrbitPlane → ℝ := fun q => Real.sin q.1 * Real.sin q.2
  have hρ_c3 : ContDiffOn ℝ 3 ρ Ω := hU_c3.mul hV_c3
  have hφ_c3 : ContDiffOn ℝ 3 φ Ω := hsin1_c3.mul hsin2_c3
  let Fx : OrbitPlane → ℝ := fun q => μ⁻¹ ^ 2 * (φ q * dxConformal ρ q - ρ q * dxConformal φ q)
  let Fy : OrbitPlane → ℝ := fun q => φ q * dyConformal ρ q - ρ q * dyConformal φ q
  have hFx_c1 : ContDiffOn ℝ 1 Fx Ω :=
    contDiffOn_const.mul
      (((hφ_c3.of_le (by norm_num)).mul ((contDiffOn_dxConformal (k := 2) hO hρ_c3).of_le (by norm_num))).sub
        ((hρ_c3.of_le (by norm_num)).mul ((contDiffOn_dxConformal (k := 2) hO hφ_c3).of_le (by norm_num))))
  have hFy_c1 : ContDiffOn ℝ 1 Fy Ω :=
    ((hφ_c3.of_le (by norm_num)).mul ((contDiffOn_dyConformal (k := 2) hO hρ_c3).of_le (by norm_num))).sub
      ((hρ_c3.of_le (by norm_num)).mul ((contDiffOn_dyConformal (k := 2) hO hφ_c3).of_le (by norm_num)))
  -- Pointwise Green identity on `D_oo`:
  have hGreen_ioo : ∀ p ∈ D_oo,
      dxConformal Fx p + dyConformal Fy p =
        ((μ⁻¹ ^ 2 + 1) - 2 * Λ * Real.exp (2 * a p)) * ρ p * φ p := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hUp : 0 < U p := by
      rw [hU_fac p hpΩ]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (hu₀_pos p hpD)
    have hVp : 0 < V p := by
      rw [hV_fac p hpΩ]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hU2 : ContDiffAt ℝ 2 U p := (hU_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num)
    have hV2 : ContDiffAt ℝ 2 V p := (hV_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num)
    have hρ2 : ContDiffAt ℝ 2 ρ p := (hρ_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num)
    have hφ2 : ContDiffAt ℝ 2 φ p := (hφ_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num)
    have hUd := hU2.differentiableAt (by decide)
    have hVd := hV2.differentiableAt (by decide)
    have hρd := hρ2.differentiableAt (by decide)
    have hφd := hφ2.differentiableAt (by decide)
    have hUdx : DifferentiableAt ℝ (dxConformal U) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hU2).differentiableAt (by decide)
    have hUdy : DifferentiableAt ℝ (dyConformal U) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hU2).differentiableAt (by decide)
    have hVdx : DifferentiableAt ℝ (dxConformal V) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hV2).differentiableAt (by decide)
    have hVdy : DifferentiableAt ℝ (dyConformal V) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hV2).differentiableAt (by decide)
    have hρdx : DifferentiableAt ℝ (dxConformal ρ) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hρ2).differentiableAt (by decide)
    have hρdy : DifferentiableAt ℝ (dyConformal ρ) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hρ2).differentiableAt (by decide)
    have hφdx : DifferentiableAt ℝ (dxConformal φ) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hφ2).differentiableAt (by decide)
    have hφdy : DifferentiableAt ℝ (dyConformal φ) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hφ2).differentiableAt (by decide)
    -- Compute `Δ_μ ρ = -2 Λ e^{2a} ρ` from `U * eq_V + V * eq_U = 0`:
    have hρ_dx_nh : dxConformal ρ =ᶠ[𝓝 p] fun q => dxConformal U q * V q + U q * dxConformal V q := by
      filter_upwards [hO.mem_nhds hpΩ] with q hq
      have hd1 := (hU_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
      have hd2 := (hV_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
      unfold dxConformal ρ
      exact directional_mul_real (directions 0) hd1 hd2
    have hρ_dy_nh : dyConformal ρ =ᶠ[𝓝 p] fun q => dyConformal U q * V q + U q * dyConformal V q := by
      filter_upwards [hO.mem_nhds hpΩ] with q hq
      have hd1 := (hU_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
      have hd2 := (hV_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
      unfold dyConformal ρ
      exact directional_mul_real (directions 1) hd1 hd2
    have hρ_dxx : dxConformal (dxConformal ρ) p =
        dxConformal (dxConformal U) p * V p + 2 * dxConformal U p * dxConformal V p +
          U p * dxConformal (dxConformal V) p := by
      change directional (directions 0) (dxConformal ρ) p = _
      rw [directional_congr (directions 0) hρ_dx_nh,
          directional_add_real (directions 0) (hUdx.fun_mul hVd) (hUd.fun_mul hVdx),
          directional_mul_real (directions 0) hUdx hVd,
          directional_mul_real (directions 0) hUd hVdx]
      unfold dxConformal; ring
    have hρ_dyy : dyConformal (dyConformal ρ) p =
        dyConformal (dyConformal U) p * V p + 2 * dyConformal U p * dyConformal V p +
          U p * dyConformal (dyConformal V) p := by
      change directional (directions 1) (dyConformal ρ) p = _
      rw [directional_congr (directions 1) hρ_dy_nh,
          directional_add_real (directions 1) (hUdy.fun_mul hVd) (hUd.fun_mul hVdy),
          directional_mul_real (directions 1) hUdy hVd,
          directional_mul_real (directions 1) hUd hVdy]
      unfold dyConformal; ring
    have hLap_ρ : conformalLaplacian μ ρ p = -2 * Λ * Real.exp (2 * a p) * ρ p := by
      have hv := heqV p hp
      have hu := heqU p hp
      unfold conformalEqV at hv
      unfold conformalEqU at hu
      unfold conformalLaplacian at hv hu ⊢
      unfold conformalDot at hv hu
      rw [hρ_dxx, hρ_dyy]
      dsimp only [ρ]
      have hUne := hUp.ne'
      have hVne := hVp.ne'
      have hcomb : U p * (μ⁻¹ ^ 2 * dxConformal (dxConformal V) p + dyConformal (dyConformal V) p +
            (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / U p +
            (μ⁻¹ ^ 2 * (dxConformal Y p * dxConformal Y p) + dyConformal Y p * dyConformal Y p) / (2 * (V p) ^ 3) +
            Λ * Real.exp (2 * a p) * V p) +
          V p * (μ⁻¹ ^ 2 * dxConformal (dxConformal U) p + dyConformal (dyConformal U) p +
            (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / V p -
            U p * (μ⁻¹ ^ 2 * (dxConformal Y p * dxConformal Y p) + dyConformal Y p * dyConformal Y p) / (2 * (V p) ^ 4) +
            Λ * Real.exp (2 * a p) * U p) = 0 := by
        rw [hv, hu]; ring
      have hsimp : U p * (μ⁻¹ ^ 2 * dxConformal (dxConformal V) p + dyConformal (dyConformal V) p +
            (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / U p +
            (μ⁻¹ ^ 2 * (dxConformal Y p * dxConformal Y p) + dyConformal Y p * dyConformal Y p) / (2 * (V p) ^ 3) +
            Λ * Real.exp (2 * a p) * V p) +
          V p * (μ⁻¹ ^ 2 * dxConformal (dxConformal U) p + dyConformal (dyConformal U) p +
            (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / V p -
            U p * (μ⁻¹ ^ 2 * (dxConformal Y p * dxConformal Y p) + dyConformal Y p * dyConformal Y p) / (2 * (V p) ^ 4) +
            Λ * Real.exp (2 * a p) * U p) =
          (μ⁻¹ ^ 2 * (dxConformal (dxConformal U) p * V p + 2 * dxConformal U p * dxConformal V p +
              U p * dxConformal (dxConformal V) p) +
            (dyConformal (dyConformal U) p * V p + 2 * dyConformal U p * dyConformal V p +
              U p * dyConformal (dyConformal V) p)) +
          2 * Λ * Real.exp (2 * a p) * (U p * V p) := by
        field_simp [hUne, hVne]; ring
      linarith
    -- Compute `Δ_μ φ = -(μ⁻² + 1) φ`:
    have hφ_dx_all : dxConformal φ = fun q => Real.cos q.1 * Real.sin q.2 := by
      funext q
      have hd1 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) q :=
        (Real.differentiable_sin.comp differentiable_fst).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
        (Real.differentiable_sin.comp differentiable_snd).differentiableAt
      change directional (directions 0) _ q = _
      rw [directional_mul_real (directions 0) hd1 hd2]
      change dxConformal (fun r : OrbitPlane => Real.sin r.1) q * Real.sin q.2 +
        Real.sin q.1 * dxConformal (fun r : OrbitPlane => Real.sin r.2) q = _
      rw [dir_sin_fst_dx, dir_sin_snd_dx]; ring
    have hφ_dy_all : dyConformal φ = fun q => Real.sin q.1 * Real.cos q.2 := by
      funext q
      have hd1 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) q :=
        (Real.differentiable_sin.comp differentiable_fst).differentiableAt
      have hd2 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
        (Real.differentiable_sin.comp differentiable_snd).differentiableAt
      change directional (directions 1) _ q = _
      rw [directional_mul_real (directions 1) hd1 hd2]
      change dyConformal (fun r : OrbitPlane => Real.sin r.1) q * Real.sin q.2 +
        Real.sin q.1 * dyConformal (fun r : OrbitPlane => Real.sin r.2) q = _
      rw [dir_sin_fst_dy, dir_sin_snd_dy]; ring
    have hLap_φ : conformalLaplacian μ φ p = -(μ⁻¹ ^ 2 + 1) * φ p := by
      unfold conformalLaplacian
      rw [hφ_dx_all, hφ_dy_all]
      have hd_c1 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.cos r.1) p :=
        (Real.differentiable_cos.comp differentiable_fst).differentiableAt
      have hd_s2 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) p :=
        (Real.differentiable_sin.comp differentiable_snd).differentiableAt
      have hd_s1 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) p :=
        (Real.differentiable_sin.comp differentiable_fst).differentiableAt
      have hd_c2 : DifferentiableAt ℝ (fun r : OrbitPlane => Real.cos r.2) p :=
        (Real.differentiable_cos.comp differentiable_snd).differentiableAt
      have hdxx : dxConformal (fun q : OrbitPlane => Real.cos q.1 * Real.sin q.2) p = -φ p := by
        change directional (directions 0) _ p = _
        rw [directional_mul_real (directions 0) hd_c1 hd_s2]
        change dxConformal (fun r : OrbitPlane => Real.cos r.1) p * Real.sin p.2 +
          Real.cos p.1 * dxConformal (fun r : OrbitPlane => Real.sin r.2) p = _
        rw [dir_cos_fst_dx, dir_sin_snd_dx]; dsimp only [φ]; ring
      have hdyy : dyConformal (fun q : OrbitPlane => Real.sin q.1 * Real.cos q.2) p = -φ p := by
        change directional (directions 1) _ p = _
        rw [directional_mul_real (directions 1) hd_s1 hd_c2]
        change dyConformal (fun r : OrbitPlane => Real.sin r.1) p * Real.cos p.2 +
          Real.sin p.1 * dyConformal (fun r : OrbitPlane => Real.cos r.2) p = _
        rw [dir_sin_fst_dy, dir_cos_snd_dy]; dsimp only [φ]; ring
      rw [hdxx, hdyy]; ring
    -- Expand `∂_x Fx + ∂_y Fy = φ Δ_μ ρ - ρ Δ_μ φ`:
    have hFx_dx : dxConformal Fx p =
        μ⁻¹ ^ 2 * (φ p * dxConformal (dxConformal ρ) p - ρ p * dxConformal (dxConformal φ) p) := by
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _)
            ((hφd.fun_mul hρdx).fun_sub (hρd.fun_mul hφdx)),
          directional_const,
          directional_sub_real (directions 0) (hφd.fun_mul hρdx) (hρd.fun_mul hφdx),
          directional_mul_real (directions 0) hφd hρdx,
          directional_mul_real (directions 0) hρd hφdx]
      unfold dxConformal; ring
    have hFy_dy : dyConformal Fy p =
        φ p * dyConformal (dyConformal ρ) p - ρ p * dyConformal (dyConformal φ) p := by
      change directional (directions 1) _ p = _
      rw [directional_sub_real (directions 1) (hφd.fun_mul hρdy) (hρd.fun_mul hφdy),
          directional_mul_real (directions 1) hφd hρdy,
          directional_mul_real (directions 1) hρd hφdy]
      unfold dyConformal; ring
    rw [hFx_dx, hFy_dy]
    have hGreen :
        μ⁻¹ ^ 2 * (φ p * dxConformal (dxConformal ρ) p - ρ p * dxConformal (dxConformal φ) p) +
          (φ p * dyConformal (dyConformal ρ) p - ρ p * dyConformal (dyConformal φ) p) =
        φ p * conformalLaplacian μ ρ p - ρ p * conformalLaplacian μ φ p := by
      unfold conformalLaplacian; ring
    rw [hGreen, hLap_ρ, hLap_φ]; ring
  have hdiv_cont : ContinuousOn (fun p => dxConformal Fx p + dyConformal Fy p) D :=
    ((contDiffOn_dxConformal (k := 0) hO hFx_c1).continuousOn.mono hSub).add
      ((contDiffOn_dyConformal (k := 0) hO hFy_c1).continuousOn.mono hSub)
  have hA_cont : ContinuousOn (fun p => 2 * Λ * Real.exp (2 * a p) * ρ p * φ p) D :=
    ((continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (ha_c3.continuousOn.mono hSub)))).mul
      (hρ_c3.continuousOn.mono hSub)).mul (hφ_c3.continuousOn.mono hSub)
  have hB_cont : ContinuousOn (fun p => ρ p * φ p) D :=
    (hρ_c3.continuousOn.mono hSub).mul (hφ_c3.continuousOn.mono hSub)
  have hGreen_D : ∀ p ∈ D,
      dxConformal Fx p + dyConformal Fy p =
        (μ⁻¹ ^ 2 + 1) * (ρ p * φ p) - 2 * Λ * Real.exp (2 * a p) * ρ p * φ p := by
    refine continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos hdiv_cont
      ((continuousOn_const.mul hB_cont).sub hA_cont) fun p hp => ?_
    rw [hGreen_ioo p hp]; ring
  -- Boundary values of `Fx` and `Fy` vanish identically on `∂D` since `ρ = 0` and `φ = 0`:
  have hFx_bnd : ∀ y ∈ Icc (0 : ℝ) Real.pi, Fx (Real.pi, y) - Fx (0, y) = 0 := by
    intro y hy
    have h0Ω : ((0, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩
    have hπΩ : ((Real.pi, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩
    dsimp only [Fx, φ, ρ]
    rw [hU_fac (0, y) h0Ω, hU_fac (Real.pi, y) hπΩ]
    simp [Real.sin_zero, Real.sin_pi]
  have hFy_bnd : ∀ x ∈ Icc (0 : ℝ) Real.pi, Fy (x, Real.pi) - Fy (x, 0) = 0 := by
    intro x hx
    have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨le_refl 0, hpi_le⟩⟩
    have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨hpi_le, le_refl _⟩⟩
    dsimp only [Fy, φ, ρ]
    rw [hV_fac (x, 0) h0Ω, hV_fac (x, Real.pi) hπΩ]
    simp [Real.sin_zero, Real.sin_pi]
  have hi_Fx : IntegrableOn (dxConformal Fx) D volume :=
    ((contDiffOn_dxConformal (k := 0) hO hFx_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_Fy : IntegrableOn (dyConformal Fy) D volume :=
    ((contDiffOn_dyConformal (k := 0) hO hFy_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_A : IntegrableOn (fun p => 2 * Λ * Real.exp (2 * a p) * ρ p * φ p) D volume :=
    hA_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_B : IntegrableOn (fun p => (μ⁻¹ ^ 2 + 1) * (ρ p * φ p)) D volume :=
    (continuousOn_const.mul hB_cont).integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hint_zero : (∫ p in D, (dxConformal Fx p + dyConformal Fy p)) = 0 := by
    rw [integral_add hi_Fx hi_Fy,
        rect_integral_dxConformal_eq_boundary hpi_le hpi_le hO hSub hFx_c1,
        rect_integral_dyConformal_eq_boundary hpi_le hpi_le hO hSub hFy_c1]
    have hIx : (∫ y in (0 : ℝ)..Real.pi, (Fx (Real.pi, y) - Fx (0, y))) = 0 := by
      have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi, Fx (Real.pi, y) - Fx (0, y) = (0 : ℝ) := by
        intro y hy; rw [uIcc_of_le hpi_le] at hy; exact hFx_bnd y hy
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hIy : (∫ x in (0 : ℝ)..Real.pi, (Fy (x, Real.pi) - Fy (x, 0))) = 0 := by
      have hc : ∀ x ∈ uIcc (0 : ℝ) Real.pi, Fy (x, Real.pi) - Fy (x, 0) = (0 : ℝ) := by
        intro x hx; rw [uIcc_of_le hpi_le] at hx; exact hFy_bnd x hx
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    linarith
  have heq_int :
      (∫ p in D, 2 * Λ * Real.exp (2 * a p) * ρ p * φ p) =
        (μ⁻¹ ^ 2 + 1) * (∫ p in D, ρ p * φ p) := by
    rw [setIntegral_congr_fun (orbitRect_measurableSet 0 Real.pi 0 Real.pi) hGreen_D,
        integral_sub hi_B hi_A, integral_const_mul] at hint_zero
    linarith
  refine ⟨heq_int, ?_⟩
  by_contra hlt_all
  push Not at hlt_all
  let p_mid : OrbitPlane := (Real.pi / 2, Real.pi / 2)
  have hmid_oo : p_mid ∈ D_oo := by
    dsimp only [p_mid, D_oo]
    exact ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  have hmid_D : p_mid ∈ D := ⟨Ioo_subset_Icc_self hmid_oo.1, Ioo_subset_Icc_self hmid_oo.2⟩
  have hdiff_nn : ∀ p ∈ D,
      0 ≤ (μ⁻¹ ^ 2 + 1) * (ρ p * φ p) - 2 * Λ * Real.exp (2 * a p) * ρ p * φ p := by
    refine continuousOn_orbitRect_nonneg_of_Ioo_nonneg Real.pi_pos Real.pi_pos
      ((continuousOn_const.mul hB_cont).sub hA_cont) fun p hp => ?_
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hρφ_pos : 0 < ρ p * φ p := by
      dsimp only [ρ, φ]
      rw [hU_fac p hpΩ, hV_fac p hpΩ]
      have hs1 := Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
      have hs2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
      have hu := hu₀_pos p hpD
      have hv := hv₀_pos p hpD
      positivity
    have hlt := hlt_all p hp
    nlinarith
  have hdiff_int_zero :
      (∫ p in D, ((μ⁻¹ ^ 2 + 1) * (ρ p * φ p) - 2 * Λ * Real.exp (2 * a p) * ρ p * φ p)) = 0 := by
    rw [integral_sub hi_B hi_A, integral_const_mul, heq_int]; ring
  have hzero_mid : (μ⁻¹ ^ 2 + 1) * (ρ p_mid * φ p_mid) -
      2 * Λ * Real.exp (2 * a p_mid) * ρ p_mid * φ p_mid = 0 :=
    nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
      Real.pi_pos Real.pi_pos ((continuousOn_const.mul hB_cont).sub hA_cont) hdiff_nn hdiff_int_zero
      p_mid hmid_D
  have hρφ_mid : 0 < ρ p_mid * φ p_mid := by
    dsimp only [ρ, φ, p_mid]
    rw [hU_fac (Real.pi / 2, Real.pi / 2) (hSub hmid_D),
        hV_fac (Real.pi / 2, Real.pi / 2) (hSub hmid_D),
        Real.sin_pi_div_two]
    have hu := hu₀_pos p_mid hmid_D
    have hv := hv₀_pos p_mid hmid_D
    positivity
  have hlt_mid := hlt_all p_mid hmid_oo
  nlinarith

/-! ### 3. Theorem 33 — Strut-Free `S²`-Weighted Balance Identity Breaking `KdS / ℤ_k` Scaling -/

/-- **Theorem 33 — End-to-End Strut-Free `S²`-Weighted Balance Identity on
`SmoothTwoHorizonConformalEinstein`**:
On every smooth strut-free (`2π`-periodic polar axis) two-horizon exterior
`SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam`:
1. `∫_{(0,π)²} sin y (Λ e^{2a} - 1 + |∇_μ ln(V / sin y)|² + |∇_μ Y|² / (4 V⁴)) =
    ∫_{(0,π)²} sin y (a - ln(V / sin y))`
   (breaking the conical lens-space scaling `(U, V, a, Y) ↦ (U, ε V, a, ε² Y)` of `KdS / ℤ_k`
   exclusively via strut-free polar-axis regularity `ln(V / sin y)|_{y=0,π} = a|_{y=0,π}`);
2. `-2 π ≤ ∫_{(0,π)²} sin y (a - ln(V / sin y))`. -/
public theorem smoothTwoHorizon_strutFree_s2_balance_identity
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    ((∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.sin p.2 *
          (Λ * Real.exp (2 * a p) - 1 +
            conformalDot μ (fun q => Real.log (V q / Real.sin q.2))
                           (fun q => Real.log (V q / Real.sin q.2)) p +
            conformalDot μ Y Y p / (4 * (V p) ^ 4))) =
      ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.sin p.2 * (a p - Real.log (V p / Real.sin p.2))) ∧
    (-2 * Real.pi ≤
      ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
        Real.sin p.2 * (a p - Real.log (V p / Real.sin p.2))) := by
  rcases hS with ⟨_hμ, hΛ, Ω, u₀, v₀, _lam₀, jx₀, jy₀, hO, hSub, hu₀_c3, hv₀_c3, ha_c3,
    _hlam₀_c3, hjx_c1, hjy_c1, _hY_c3, hu₀_pos, hv₀_pos, hU_fac, hV_fac, _hlam_fac,
    hjx_fac, hjy_fac, ha_nx, _ha_ny, hv₀_nx, _hu₀_ny, heqV, _heqU, _heqY, heqA,
    _hvirS, _hvirI, _hCoul, hAxis2pi⟩
  let D := orbitRect 0 Real.pi 0 Real.pi
  let D_oo := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  -- Open neighborhood `Ω' = Ω ∩ {v₀ > 0}` containing `D` where `tw = ln v₀` is `C³`:
  let Ω' : Set OrbitPlane := Ω ∩ v₀ ⁻¹' Ioi (0 : ℝ)
  have hO' : IsOpen Ω' := hv₀_c3.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  have hSub' : D ⊆ Ω' := fun p hp => ⟨hSub hp, hv₀_pos p hp⟩
  let tw : OrbitPlane → ℝ := fun q => Real.log (v₀ q)
  let tk : OrbitPlane → ℝ := fun q => tw q + a q
  have hv₀_c3' : ContDiffOn ℝ 3 v₀ Ω' := hv₀_c3.mono inter_subset_left
  have ha_c3' : ContDiffOn ℝ 3 a Ω' := ha_c3.mono inter_subset_left
  have htw_c3 : ContDiffOn ℝ 3 tw Ω' := hv₀_c3'.log (fun q hq => hq.2.ne')
  have htk_c3 : ContDiffOn ℝ 3 tk Ω' := htw_c3.add ha_c3'
  have hsin1_c3 : ContDiffOn ℝ 3 (fun p : OrbitPlane => Real.sin p.1) Ω' :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hsin2_c3 : ContDiffOn ℝ 3 (fun p : OrbitPlane => Real.sin p.2) Ω' :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  have hcos2_c3 : ContDiffOn ℝ 3 (fun p : OrbitPlane => Real.cos p.2) Ω' :=
    (Real.contDiff_cos.comp contDiff_snd).contDiffOn
  have hU_c3 : ContDiffOn ℝ 3 U Ω' :=
    (hsin1_c3.mul (hu₀_c3.mono inter_subset_left)).congr (fun p hp => hU_fac p hp.1)
  have hV_c3 : ContDiffOn ℝ 3 V Ω' :=
    (hsin2_c3.mul hv₀_c3').congr (fun p hp => hV_fac p hp.1)
  let G0 : OrbitPlane → ℝ := fun q => μ⁻¹ ^ 2 * (Real.sin q.2 * dxConformal tk q)
  let G1 : OrbitPlane → ℝ := fun q =>
    Real.sin q.2 * dyConformal tk q + Real.cos q.2 * (tw q - a q)
  have hG0_c1 : ContDiffOn ℝ 1 G0 Ω' :=
    contDiffOn_const.mul
      ((hsin2_c3.of_le (by norm_num)).mul
        ((contDiffOn_dxConformal (k := 2) hO' htk_c3).of_le (by norm_num)))
  have hG1_c1 : ContDiffOn ℝ 1 G1 Ω' :=
    ((hsin2_c3.of_le (by norm_num)).mul
      ((contDiffOn_dyConformal (k := 2) hO' htk_c3).of_le (by norm_num))).add
      ((hcos2_c3.of_le (by norm_num)).mul ((htw_c3.sub ha_c3').of_le (by norm_num)))
  let LHS_dens : OrbitPlane → ℝ := fun p =>
    Real.sin p.2 *
      (Λ * Real.exp (2 * a p) - 1 + conformalDot μ tw tw p +
        (1 / 4) * (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 +
          (Real.sin p.2 * jy₀ p) ^ 2))
  let RHS_dens : OrbitPlane → ℝ := fun p => Real.sin p.2 * (a p - tw p)
  have hdot_tw_cont : ContinuousOn (conformalDot μ tw tw) D := by
    unfold conformalDot
    have hx := (contDiffOn_dxConformal (k := 2) hO' htw_c3).continuousOn.mono hSub'
    have hy := (contDiffOn_dyConformal (k := 2) hO' htw_c3).continuousOn.mono hSub'
    exact (continuousOn_const.mul (hx.mul hx)).add (hy.mul hy)
  have hLHS_cont : ContinuousOn LHS_dens D := by
    have hs1 : ContinuousOn (fun p : OrbitPlane => Real.sin p.1) D :=
      (Real.continuous_sin.comp continuous_fst).continuousOn
    have hs2 : ContinuousOn (fun p : OrbitPlane => Real.sin p.2) D :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have hexp_a := Real.continuous_exp.comp_continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : OrbitPlane => (2 : ℝ)) D).mul
        (ha_c3'.continuousOn.mono hSub'))
    have hjx_c := hjx_c1.continuousOn.mono hSub
    have hjy_c := hjy_c1.continuousOn.mono hSub
    refine hs2.mul ((((continuousOn_const.mul hexp_a).sub continuousOn_const).add hdot_tw_cont).add ?_)
    exact continuousOn_const.mul
      ((continuousOn_const.mul (((hs1.mul hs2).mul hjx_c).pow 2)).add ((hs2.mul hjy_c).pow 2))
  have hRHS_cont : ContinuousOn RHS_dens D :=
    ((Real.continuous_sin.comp continuous_snd : Continuous (fun p : OrbitPlane => Real.sin p.2)).continuousOn).mul
      ((ha_c3'.continuousOn.mono hSub').sub (htw_c3.continuousOn.mono hSub'))
  have hdiv_cont : ContinuousOn (fun p => -(dxConformal G0 p + dyConformal G1 p)) D :=
    (((contDiffOn_dxConformal (k := 0) hO' hG0_c1).continuousOn.mono hSub').add
      ((contDiffOn_dyConformal (k := 0) hO' hG1_c1).continuousOn.mono hSub')).neg
  -- Pointwise divergence identity on `D_oo`:
  have hdiv_ioo : ∀ p ∈ D_oo,
      -(dxConformal G0 p + dyConformal G1 p) = LHS_dens p - RHS_dens p := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ' : p ∈ Ω' := hSub' hpD
    have hpΩ : p ∈ Ω := hpΩ'.1
    have hsin2_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
    have hUp : 0 < U p := by
      rw [hU_fac p hpΩ]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (hu₀_pos p hpD)
    have hVp : 0 < V p := by
      rw [hV_fac p hpΩ]; exact mul_pos hsin2_pos (hv₀_pos p hpD)
    -- Relate `Δ_μ V / V` to `Δ_μ tw` on `D_oo`:
    have hV_dx_nh : dxConformal V =ᶠ[𝓝 p] fun q => Real.sin q.2 * (v₀ q * dxConformal tw q) := by
      filter_upwards [hO'.mem_nhds hpΩ'] with q hq
      have hev : V =ᶠ[𝓝 q] fun r => Real.sin r.2 * v₀ r :=
        Filter.eventually_of_mem (hO.mem_nhds hq.1) hV_fac
      have hs_d := (hsin2_c3.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide)
      have hv_d := (hv₀_c3'.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide)
      have htw_dx : dxConformal tw q = dxConformal v₀ q / v₀ q :=
        dir_log_ac (directions 0) hv_d hq.2.ne'
      change directional (directions 0) V q = Real.sin q.2 * (v₀ q * dxConformal tw q)
      rw [directional_congr (directions 0) hev, directional_mul_real (directions 0) hs_d hv_d]
      change dxConformal (fun r : OrbitPlane => Real.sin r.2) q * v₀ q +
        Real.sin q.2 * dxConformal v₀ q = _
      rw [dir_sin_snd_dx, htw_dx]
      have hvne := hq.2.ne'
      field_simp [hvne]; ring
    have hV_dy_nh : dyConformal V =ᶠ[𝓝 p]
        fun q => Real.cos q.2 * v₀ q + Real.sin q.2 * (v₀ q * dyConformal tw q) := by
      filter_upwards [hO'.mem_nhds hpΩ'] with q hq
      have hev : V =ᶠ[𝓝 q] fun r => Real.sin r.2 * v₀ r :=
        Filter.eventually_of_mem (hO.mem_nhds hq.1) hV_fac
      have hs_d := (hsin2_c3.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide)
      have hv_d := (hv₀_c3'.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide)
      have htw_dy : dyConformal tw q = dyConformal v₀ q / v₀ q :=
        dir_log_ac (directions 1) hv_d hq.2.ne'
      change directional (directions 1) V q =
        Real.cos q.2 * v₀ q + Real.sin q.2 * (v₀ q * dyConformal tw q)
      rw [directional_congr (directions 1) hev, directional_mul_real (directions 1) hs_d hv_d]
      change dyConformal (fun r : OrbitPlane => Real.sin r.2) q * v₀ q +
        Real.sin q.2 * dyConformal v₀ q = _
      rw [dir_sin_snd_dy, htw_dy]
      have hvne := hq.2.ne'
      field_simp [hvne]
    have hs_d := (hsin2_c3.contDiffAt (hO'.mem_nhds hpΩ')).differentiableAt (by decide)
    have hc_d := (hcos2_c3.contDiffAt (hO'.mem_nhds hpΩ')).differentiableAt (by decide)
    have hv_d := (hv₀_c3'.contDiffAt (hO'.mem_nhds hpΩ')).differentiableAt (by decide)
    have htw2 : ContDiffAt ℝ 2 tw p := (htw_c3.contDiffAt (hO'.mem_nhds hpΩ')).of_le (by norm_num)
    have ha2 : ContDiffAt ℝ 2 a p := (ha_c3'.contDiffAt (hO'.mem_nhds hpΩ')).of_le (by norm_num)
    have htk2 : ContDiffAt ℝ 2 tk p := (htk_c3.contDiffAt (hO'.mem_nhds hpΩ')).of_le (by norm_num)
    have htw_dx_d : DifferentiableAt ℝ (dxConformal tw) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) htw2).differentiableAt (by decide)
    have htw_dy_d : DifferentiableAt ℝ (dyConformal tw) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) htw2).differentiableAt (by decide)
    have ha_dx_d : DifferentiableAt ℝ (dxConformal a) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) ha2).differentiableAt (by decide)
    have ha_dy_d : DifferentiableAt ℝ (dyConformal a) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) ha2).differentiableAt (by decide)
    have htk_dx_d : DifferentiableAt ℝ (dxConformal tk) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) htk2).differentiableAt (by decide)
    have htk_dy_d : DifferentiableAt ℝ (dyConformal tk) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) htk2).differentiableAt (by decide)
    have htw_d := htw2.differentiableAt (by decide)
    have ha_d := ha2.differentiableAt (by decide)
    have htw_dx_p : dxConformal v₀ p = v₀ p * dxConformal tw p := by
      have h := dir_log_ac (directions 0) hv_d hpΩ'.2.ne'
      change dxConformal tw p = dxConformal v₀ p / v₀ p at h
      exact (div_eq_iff hpΩ'.2.ne').mp h.symm |>.trans (mul_comm (dxConformal tw p) (v₀ p))
    have htw_dy_p : dyConformal v₀ p = v₀ p * dyConformal tw p := by
      have h := dir_log_ac (directions 1) hv_d hpΩ'.2.ne'
      change dyConformal tw p = dyConformal v₀ p / v₀ p at h
      exact (div_eq_iff hpΩ'.2.ne').mp h.symm |>.trans (mul_comm (dyConformal tw p) (v₀ p))
    have hV_dxx : dxConformal (dxConformal V) p =
        Real.sin p.2 * v₀ p * ((dxConformal tw p) ^ 2 + dxConformal (dxConformal tw) p) := by
      change directional (directions 0) (dxConformal V) p = _
      rw [directional_congr (directions 0) hV_dx_nh,
          directional_mul_real (directions 0) hs_d (hv_d.fun_mul htw_dx_d),
          directional_mul_real (directions 0) hv_d htw_dx_d]
      change dxConformal (fun r : OrbitPlane => Real.sin r.2) p * _ +
        Real.sin p.2 * (dxConformal v₀ p * dxConformal tw p + v₀ p * dxConformal (dxConformal tw) p) = _
      rw [dir_sin_snd_dx, htw_dx_p]; ring
    have hV_dyy : dyConformal (dyConformal V) p =
        -Real.sin p.2 * v₀ p + 2 * Real.cos p.2 * v₀ p * dyConformal tw p +
          Real.sin p.2 * v₀ p * ((dyConformal tw p) ^ 2 + dyConformal (dyConformal tw) p) := by
      change directional (directions 1) (dyConformal V) p = _
      rw [directional_congr (directions 1) hV_dy_nh,
          directional_add_real (directions 1) (hc_d.fun_mul hv_d)
            (hs_d.fun_mul (hv_d.fun_mul htw_dy_d)),
          directional_mul_real (directions 1) hc_d hv_d,
          directional_mul_real (directions 1) hs_d (hv_d.fun_mul htw_dy_d),
          directional_mul_real (directions 1) hv_d htw_dy_d]
      change (dyConformal (fun r : OrbitPlane => Real.cos r.2) p * v₀ p +
          Real.cos p.2 * dyConformal v₀ p) +
        (dyConformal (fun r : OrbitPlane => Real.sin r.2) p * (v₀ p * dyConformal tw p) +
          Real.sin p.2 * (dyConformal v₀ p * dyConformal tw p + v₀ p * dyConformal (dyConformal tw) p)) = _
      rw [dir_cos_snd_dy, dir_sin_snd_dy, htw_dy_p]; ring
    -- Combine `eq_V / V + eq_A = 0` to evaluate `Δ_μ tk`:
    have hLap_tk :
        Real.sin p.2 * conformalLaplacian μ tk p =
          Real.sin p.2 * (1 - Λ * Real.exp (2 * a p) - conformalDot μ tw tw p -
            conformalDot μ Y Y p / (4 * (V p) ^ 4)) -
          2 * Real.cos p.2 * dyConformal tw p := by
      have hv := heqV p hp
      have ha_eq := heqA p hp
      have htk_lap : conformalLaplacian μ tk p =
          conformalLaplacian μ tw p + conformalLaplacian μ a p := by
        unfold conformalLaplacian
        have hdx_add : dxConformal tk =ᶠ[𝓝 p] fun q => dxConformal tw q + dxConformal a q := by
          filter_upwards [hO'.mem_nhds hpΩ'] with q hq
          exact directional_add_real (directions 0)
            ((htw_c3.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide))
            ((ha_c3'.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide))
        have hdy_add : dyConformal tk =ᶠ[𝓝 p] fun q => dyConformal tw q + dyConformal a q := by
          filter_upwards [hO'.mem_nhds hpΩ'] with q hq
          exact directional_add_real (directions 1)
            ((htw_c3.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide))
            ((ha_c3'.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by decide))
        have hdxx : dxConformal (dxConformal tk) p =
            dxConformal (dxConformal tw) p + dxConformal (dxConformal a) p := by
          change directional (directions 0) (dxConformal tk) p = _
          rw [directional_congr (directions 0) hdx_add,
              directional_add_real (directions 0) htw_dx_d ha_dx_d]
          rfl
        have hdyy : dyConformal (dyConformal tk) p =
            dyConformal (dyConformal tw) p + dyConformal (dyConformal a) p := by
          change directional (directions 1) (dyConformal tk) p = _
          rw [directional_congr (directions 1) hdy_add,
              directional_add_real (directions 1) htw_dy_d ha_dy_d]
          rfl
        rw [hdxx, hdyy]; ring
      rw [htk_lap]
      have hV_eq_p : V p = Real.sin p.2 * v₀ p := hV_fac p hpΩ
      have hLapV_exp : conformalLaplacian μ V p =
          V p * (conformalLaplacian μ tw p + conformalDot μ tw tw p - 1) +
            2 * Real.cos p.2 * v₀ p * dyConformal tw p := by
        unfold conformalLaplacian conformalDot
        rw [hV_dxx, hV_dyy, hV_eq_p]; ring
      have hv_div : conformalLaplacian μ V p / V p + conformalLaplacian μ a p =
          -(conformalDot μ Y Y p / (4 * (V p) ^ 4)) - Λ * Real.exp (2 * a p) := by
        have hUne := hUp.ne'
        have hVne := hVp.ne'
        have hsum : conformalEqV μ Λ U V a Y p / V p + conformalEqA μ U V a Y p = 0 := by
          rw [hv, ha_eq]; simp
        unfold conformalEqV conformalEqA at hsum
        have halg :
            (conformalLaplacian μ V p + conformalDot μ U V p / U p +
                conformalDot μ Y Y p / (2 * (V p) ^ 3) + Λ * Real.exp (2 * a p) * V p) / V p +
              (conformalLaplacian μ a p - conformalDot μ U V p / (U p * V p) -
                conformalDot μ Y Y p / (4 * (V p) ^ 4)) =
            conformalLaplacian μ V p / V p + conformalLaplacian μ a p +
              conformalDot μ Y Y p / (4 * (V p) ^ 4) + Λ * Real.exp (2 * a p) := by
          field_simp [hUne, hVne]; ring
        linarith
      have hsin_mul : Real.sin p.2 * (conformalLaplacian μ V p / V p + conformalLaplacian μ a p) =
          Real.sin p.2 * (conformalLaplacian μ tw p + conformalDot μ tw tw p - 1 +
            conformalLaplacian μ a p) + 2 * Real.cos p.2 * dyConformal tw p := by
        rw [hLapV_exp]
        have hVne := hVp.ne'
        have hv0ne := hpΩ'.2.ne'
        have hsne := hsin2_pos.ne'
        rw [hV_eq_p] at hVne ⊢
        field_simp [hVne, hv0ne, hsne]; ring
      rw [hv_div] at hsin_mul
      nlinarith [hsin_mul]
    -- Differentiate `G0` and `G1`:
    have hG0_dx : dxConformal G0 p = μ⁻¹ ^ 2 * (Real.sin p.2 * dxConformal (dxConformal tk) p) := by
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _) (hs_d.fun_mul htk_dx_d),
          directional_const, directional_mul_real (directions 0) hs_d htk_dx_d]
      change 0 * _ + μ⁻¹ ^ 2 * (dxConformal (fun r : OrbitPlane => Real.sin r.2) p * dxConformal tk p +
        Real.sin p.2 * dxConformal (dxConformal tk) p) = _
      rw [dir_sin_snd_dx]; ring
    have hG1_dy : dyConformal G1 p =
        Real.cos p.2 * dyConformal tk p + Real.sin p.2 * dyConformal (dyConformal tk) p -
          Real.sin p.2 * (tw p - a p) + Real.cos p.2 * (dyConformal tw p - dyConformal a p) := by
      change directional (directions 1) _ p = _
      rw [directional_add_real (directions 1) (hs_d.fun_mul htk_dy_d)
            (hc_d.fun_mul (htw_d.fun_sub ha_d)),
          directional_mul_real (directions 1) hs_d htk_dy_d,
          directional_mul_real (directions 1) hc_d (htw_d.fun_sub ha_d),
          directional_sub_real (directions 1) htw_d ha_d]
      change (dyConformal (fun r : OrbitPlane => Real.sin r.2) p * dyConformal tk p +
          Real.sin p.2 * dyConformal (dyConformal tk) p) +
        (dyConformal (fun r : OrbitPlane => Real.cos r.2) p * (tw p - a p) +
          Real.cos p.2 * (dyConformal tw p - dyConformal a p)) = _
      rw [dir_sin_snd_dy, dir_cos_snd_dy]; ring
    have htk_dy_p : dyConformal tk p = dyConformal tw p + dyConformal a p :=
      directional_add_real (directions 1) htw_d ha_d
    have hj_id : conformalDot μ Y Y p / (4 * (V p) ^ 4) =
        (1 / 4) * (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 +
          (Real.sin p.2 * jy₀ p) ^ 2) := by
      have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
        (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp) |>.trans (mul_comm _ _)
      have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
        (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp) |>.trans (mul_comm _ _)
      unfold conformalDot
      rw [hxY, hyY]
      have hVne := hVp.ne'
      field_simp [hVne]
    rw [hG0_dx, hG1_dy, htk_dy_p]
    have hcomb :
        -(μ⁻¹ ^ 2 * (Real.sin p.2 * dxConformal (dxConformal tk) p) +
          (Real.cos p.2 * (dyConformal tw p + dyConformal a p) +
            Real.sin p.2 * dyConformal (dyConformal tk) p -
            Real.sin p.2 * (tw p - a p) + Real.cos p.2 * (dyConformal tw p - dyConformal a p))) =
        -(Real.sin p.2 * conformalLaplacian μ tk p + 2 * Real.cos p.2 * dyConformal tw p) +
          Real.sin p.2 * (tw p - a p) := by
      unfold conformalLaplacian; ring
    rw [hcomb, hLap_tk, hj_id]
    dsimp only [LHS_dens, RHS_dens]; ring
  have hdiv_D : ∀ p ∈ D, -(dxConformal G0 p + dyConformal G1 p) = LHS_dens p - RHS_dens p :=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos hdiv_cont
      (hLHS_cont.sub hRHS_cont) hdiv_ioo
  -- Boundary flux of `(G0, G1)` vanishes on ALL FOUR edges of `D = [0, π]²` by `2π`-axis regularity:
  have hG0_bnd : ∀ y ∈ Icc (0 : ℝ) Real.pi, G0 (Real.pi, y) - G0 (0, y) = 0 := by
    intro y hy
    have h0Ω' : ((0, y) : OrbitPlane) ∈ Ω' := hSub' ⟨⟨le_refl 0, hpi_le⟩, hy⟩
    have hπΩ' : ((Real.pi, y) : OrbitPlane) ∈ Ω' := hSub' ⟨⟨hpi_le, le_refl _⟩, hy⟩
    have hdx0 : dxConformal tk (0, y) = 0 := by
      change directional (directions 0) (fun q => tw q + a q) (0, y) = 0
      rw [directional_add_real (directions 0)
            ((htw_c3.contDiffAt (hO'.mem_nhds h0Ω')).differentiableAt (by decide))
            ((ha_c3'.contDiffAt (hO'.mem_nhds h0Ω')).differentiableAt (by decide)),
          dir_log_ac (directions 0)
            ((hv₀_c3'.contDiffAt (hO'.mem_nhds h0Ω')).differentiableAt (by decide)) h0Ω'.2.ne']
      change dxConformal v₀ (0, y) / v₀ (0, y) + dxConformal a (0, y) = 0
      rw [(hv₀_nx y hy).1, (ha_nx y hy).1]; simp
    have hdxπ : dxConformal tk (Real.pi, y) = 0 := by
      change directional (directions 0) (fun q => tw q + a q) (Real.pi, y) = 0
      rw [directional_add_real (directions 0)
            ((htw_c3.contDiffAt (hO'.mem_nhds hπΩ')).differentiableAt (by decide))
            ((ha_c3'.contDiffAt (hO'.mem_nhds hπΩ')).differentiableAt (by decide)),
          dir_log_ac (directions 0)
            ((hv₀_c3'.contDiffAt (hO'.mem_nhds hπΩ')).differentiableAt (by decide)) hπΩ'.2.ne']
      change dxConformal v₀ (Real.pi, y) / v₀ (Real.pi, y) + dxConformal a (Real.pi, y) = 0
      rw [(hv₀_nx y hy).2, (ha_nx y hy).2]; simp
    dsimp only [G0]; rw [hdx0, hdxπ]; ring
  have hG1_bnd : ∀ x ∈ Icc (0 : ℝ) Real.pi, G1 (x, Real.pi) - G1 (x, 0) = 0 := by
    intro x hx
    dsimp only [G1, tw]
    rw [(hAxis2pi x hx).1, (hAxis2pi x hx).2, Real.log_exp, Real.log_exp]
    simp [Real.sin_zero, Real.sin_pi]
  have hi_G0 : IntegrableOn (dxConformal G0) D volume :=
    ((contDiffOn_dxConformal (k := 0) hO' hG0_c1).continuousOn.mono hSub').integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_G1 : IntegrableOn (dyConformal G1) D volume :=
    ((contDiffOn_dyConformal (k := 0) hO' hG1_c1).continuousOn.mono hSub').integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_LHS : IntegrableOn LHS_dens D volume :=
    hLHS_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_RHS : IntegrableOn RHS_dens D volume :=
    hRHS_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hint_zero : (∫ p in D, -(dxConformal G0 p + dyConformal G1 p)) = 0 := by
    rw [integral_neg, integral_add hi_G0 hi_G1,
        rect_integral_dxConformal_eq_boundary hpi_le hpi_le hO' hSub' hG0_c1,
        rect_integral_dyConformal_eq_boundary hpi_le hpi_le hO' hSub' hG1_c1]
    have hIx : (∫ y in (0 : ℝ)..Real.pi, (G0 (Real.pi, y) - G0 (0, y))) = 0 := by
      have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi, G0 (Real.pi, y) - G0 (0, y) = (0 : ℝ) := by
        intro y hy; rw [uIcc_of_le hpi_le] at hy; exact hG0_bnd y hy
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hIy : (∫ x in (0 : ℝ)..Real.pi, (G1 (x, Real.pi) - G1 (x, 0))) = 0 := by
      have hc : ∀ x ∈ uIcc (0 : ℝ) Real.pi, G1 (x, Real.pi) - G1 (x, 0) = (0 : ℝ) := by
        intro x hx; rw [uIcc_of_le hpi_le] at hx; exact hG1_bnd x hx
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    linarith
  have heq_D : (∫ p in D, LHS_dens p) = ∫ p in D, RHS_dens p := by
    rw [setIntegral_congr_fun (orbitRect_measurableSet 0 Real.pi 0 Real.pi) hdiv_D,
        integral_sub hi_LHS hi_RHS] at hint_zero
    linarith
  -- Identify `tw` with `ln(V / sin y)` and `LHS_dens` on `D_oo`:
  have htw_eq_ioo : ∀ p ∈ D_oo,
      Real.log (V p / Real.sin p.2) = tw p ∧
      conformalDot μ (fun q => Real.log (V q / Real.sin q.2))
                     (fun q => Real.log (V q / Real.sin q.2)) p = conformalDot μ tw tw p := by
    intro p hp
    have hnh_oo : D_oo ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp
    have hev_tw : (fun q : OrbitPlane => Real.log (V q / Real.sin q.2)) =ᶠ[𝓝 p] tw := by
      filter_upwards [hnh_oo] with q hq
      have hqD : q ∈ D := ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
      have hsne : Real.sin q.2 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2).ne'
      rw [hV_fac q (hSub hqD), mul_div_cancel_left₀ _ hsne]
    refine ⟨hev_tw.self_of_nhds, ?_⟩
    unfold conformalDot dxConformal dyConformal
    rw [directional_congr (directions 0) hev_tw, directional_congr (directions 1) hev_tw]
  have hLHS_ioo :
      (∫ p in D, LHS_dens p) =
        ∫ p in D_oo,
          Real.sin p.2 *
            (Λ * Real.exp (2 * a p) - 1 +
              conformalDot μ (fun q => Real.log (V q / Real.sin q.2))
                             (fun q => Real.log (V q / Real.sin q.2)) p +
              conformalDot μ Y Y p / (4 * (V p) ^ 4)) := by
    rw [← setIntegral_Ioo_prod_eq_orbitRect]
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hVp : 0 < V p := by
      rw [hV_fac p (hSub hpD)]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp) |>.trans (mul_comm _ _)
    have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp) |>.trans (mul_comm _ _)
    rw [(htw_eq_ioo p hp).2]
    dsimp only [LHS_dens]
    unfold conformalDot
    rw [hxY, hyY]
    have hVne := hVp.ne'
    field_simp [hVne]
  have hRHS_ioo :
      (∫ p in D, RHS_dens p) =
        ∫ p in D_oo, Real.sin p.2 * (a p - Real.log (V p / Real.sin p.2)) := by
    rw [← setIntegral_Ioo_prod_eq_orbitRect]
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
    dsimp only [RHS_dens]
    rw [(htw_eq_ioo p hp).1]
  have hmain_id :
      (∫ p in D_oo,
        Real.sin p.2 *
          (Λ * Real.exp (2 * a p) - 1 +
            conformalDot μ (fun q => Real.log (V q / Real.sin q.2))
                           (fun q => Real.log (V q / Real.sin q.2)) p +
            conformalDot μ Y Y p / (4 * (V p) ^ 4))) =
      ∫ p in D_oo, Real.sin p.2 * (a p - Real.log (V p / Real.sin p.2)) := by
    rw [← hLHS_ioo, ← hRHS_ioo, heq_D]
  refine ⟨hmain_id, ?_⟩
  rw [← hRHS_ioo, ← heq_D]
  -- Lower bound `LHS_dens p ≥ -sin p.2`, whose integral over `[0, π]²` is `-2 π`:
  let msin : OrbitPlane → ℝ := fun p => -Real.sin p.2
  have hmsin_cont : ContinuousOn msin D :=
    ((Real.continuous_sin.comp continuous_snd : Continuous (fun p : OrbitPlane => Real.sin p.2)).continuousOn).neg
  have hi_msin : IntegrableOn msin D volume :=
    hmsin_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hmono : (∫ p in D, msin p) ≤ ∫ p in D, LHS_dens p := by
    refine setIntegral_mono_on hi_msin hi_LHS (orbitRect_measurableSet 0 Real.pi 0 Real.pi)
      fun p hp => ?_
    dsimp only [msin, LHS_dens]
    have hs_nn : 0 ≤ Real.sin p.2 := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
    have hdot_nn : 0 ≤ conformalDot μ tw tw p := by
      unfold conformalDot
      exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hj_nn : 0 ≤ (1 / 4) * (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 +
        (Real.sin p.2 * jy₀ p) ^ 2) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    have hexp_nn : 0 ≤ Λ * Real.exp (2 * a p) := mul_nonneg hΛ.le (Real.exp_pos _).le
    nlinarith
  have hmsin_int : (∫ p in D, msin p) = -2 * Real.pi := by
    dsimp only [D, orbitRect] at hi_msin ⊢
    rw [Measure.volume_eq_prod ℝ ℝ] at hi_msin ⊢
    rw [setIntegral_prod msin hi_msin, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hpi_le]
    have hinner : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
        (∫ y in Icc (0 : ℝ) Real.pi, msin (x, y)) = (-2 : ℝ) := by
      intro x _hx
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
      dsimp only [msin]
      rw [intervalIntegral.integral_neg, integral_sin, Real.cos_zero, Real.cos_pi]
      ring
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-! ### 4. Theorem 24(4) & Theorem 25(2) — Ultracold Spin Ceiling, Cold-Throat Area Excess & `ℍ²` Convexity -/

/-- **Theorem 24(4) & Theorem 25(2) — Universal Ultracold Spin Ceiling
`Λ |J|(u) ≤ (1 / 4) √(2 √3 - 3)` and Strict Cold-Throat Area Excess `8 π |J|(u) < A_throat(u)`**:
Across the closed-form 1D `X`-invariant neck family (`u ∈ [0, 1]`):
1. `0 < ultracoldNeckParam ∧ ultracoldNeckParam < 1 ∧ 0 < ultracoldMaxSpin`;
2. For all `u ∈ [0, 1]`, `0 ≤ neckDimensionlessSpin u ≤ ultracoldMaxSpin`, with equality
   `neckDimensionlessSpin u = ultracoldMaxSpin ↔ u = ultracoldNeckParam` (`2 √3 - 3`);
3. For all `u ∈ [0, 1)`, `2 * neckDimensionlessSpin u < neckDimensionlessArea u`
   (`8 π |J|(u) < A_throat(u)`). -/
public theorem neck_ultracold_spin_ceiling_and_throat_area_excess :
    (0 < ultracoldNeckParam ∧ ultracoldNeckParam < 1 ∧ 0 < ultracoldMaxSpin) ∧
    (∀ u ∈ Icc (0 : ℝ) 1,
      0 ≤ neckDimensionlessSpin u ∧
      neckDimensionlessSpin u ≤ ultracoldMaxSpin ∧
      (neckDimensionlessSpin u = ultracoldMaxSpin ↔ u = ultracoldNeckParam)) ∧
    (∀ u ∈ Ico (0 : ℝ) 1, 2 * neckDimensionlessSpin u < neckDimensionlessArea u) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (3 : ℝ) / 2 < Real.sqrt 3 := by
    have h1 : ((3 : ℝ) / 2) ^ 2 < 3 := by norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hrt3_lt : Real.sqrt 3 < 2 := by
    have h1 : (3 : ℝ) < 2 ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hu0_pos : 0 < 2 * Real.sqrt 3 - 3 := by linarith
  have hu0_lt : 2 * Real.sqrt 3 - 3 < 1 := by linarith
  have hJmax_pos : 0 < ultracoldMaxSpin := by
    unfold ultracoldMaxSpin
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hu0_pos)
  refine ⟨⟨hu0_pos, hu0_lt, hJmax_pos⟩, ?_, ?_⟩
  · intro u hu
    have hu_nn : 0 ≤ u := hu.1
    have hu_le : u ≤ 1 := hu.2
    have h3u_pos : 0 < 3 - u := by linarith
    have hJ_nn : 0 ≤ neckDimensionlessSpin u := by
      unfold neckDimensionlessSpin
      have h1u : 0 ≤ 1 - u := by linarith
      positivity
    have hJmax_sq : ultracoldMaxSpin ^ 2 = (2 * Real.sqrt 3 - 3) / 16 := by
      unfold ultracoldMaxSpin
      rw [mul_pow, Real.sq_sqrt hu0_pos.le]
      ring
    have hJu_sq : (neckDimensionlessSpin u) ^ 2 = 9 * u * (1 - u) ^ 2 / (3 - u) ^ 4 := by
      unfold neckDimensionlessSpin
      have h3u2_ne : (3 - u) ^ 2 ≠ 0 := pow_ne_zero 2 h3u_pos.ne'
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hu_nn]
      field_simp [h3u2_ne]; ring
    -- Exact SOS polynomial factorization:
    -- `16 (3 - u)^4 (J_max^2 - J(u)^2) = (u - (2√3 - 3))^2 * ((2√3 - 3) u^2 + (66 + 48√3)(1 - u) + (15 + 6√3))`
    let Q2 : ℝ := (2 * Real.sqrt 3 - 3) * u ^ 2 +
      (66 + 48 * Real.sqrt 3) * (1 - u) + (15 + 6 * Real.sqrt 3)
    have hQ2_pos : 0 < Q2 := by
      dsimp only [Q2]
      have h1u : 0 ≤ 1 - u := by linarith
      have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith [sq_nonneg u]
    have hpoly_id :
        16 * (3 - u) ^ 4 * (ultracoldMaxSpin ^ 2 - (neckDimensionlessSpin u) ^ 2) =
          (u - ultracoldNeckParam) ^ 2 * Q2 := by
      rw [hJmax_sq, hJu_sq]
      unfold ultracoldNeckParam
      dsimp only [Q2]
      have h3u4_ne : (3 - u) ^ 4 ≠ 0 := pow_ne_zero 4 h3u_pos.ne'
      field_simp [h3u4_ne]
      -- Reduce powers of `Real.sqrt 3` via `hsq3`:
      linear_combination (8 * u ^ 3 - 156 * u ^ 2 - 96 * u + 324 +
        (-8 * u ^ 2 + 192 * u - 216) * Real.sqrt 3) * hsq3
    have hdiff_sq_nn : 0 ≤ ultracoldMaxSpin ^ 2 - (neckDimensionlessSpin u) ^ 2 := by
      have hprod_nn : 0 ≤ (u - ultracoldNeckParam) ^ 2 * Q2 :=
        mul_nonneg (sq_nonneg _) hQ2_pos.le
      have h16_pos : 0 < 16 * (3 - u) ^ 4 := by positivity
      nlinarith [hpoly_id]
    have hJ_le : neckDimensionlessSpin u ≤ ultracoldMaxSpin := by
      by_contra hgt
      push Not at hgt
      nlinarith [hgt, hJmax_pos, hdiff_sq_nn]
    refine ⟨hJ_nn, hJ_le, ?_⟩
    constructor
    · intro heq
      have hzero : (u - ultracoldNeckParam) ^ 2 * Q2 = 0 := by
        rw [← hpoly_id, heq, sub_self, mul_zero]
      rcases mul_eq_zero.mp hzero with hsq0 | hQ0
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · linarith [hQ2_pos]
    · intro hu_eq
      have hsq_eq : ultracoldMaxSpin ^ 2 - (neckDimensionlessSpin u) ^ 2 = 0 := by
        have h16_ne : (16 * (3 - u) ^ 4 : ℝ) ≠ 0 := by positivity
        have h0 : 16 * (3 - u) ^ 4 * (ultracoldMaxSpin ^ 2 - (neckDimensionlessSpin u) ^ 2) = 0 := by
          rw [hpoly_id, hu_eq, sub_self, zero_pow (by norm_num), zero_mul]
        exact (mul_eq_zero.mp h0).resolve_left h16_ne
      nlinarith [hJ_nn, hJmax_pos, hsq_eq]
  · intro u hu
    have hu_nn : 0 ≤ u := hu.1
    have hu_lt : u < 1 := hu.2
    have h3u_pos : 0 < 3 - u := by linarith
    have h1u_pos : 0 < 1 - u := by linarith
    have h9u_pos : 0 < 9 - u := by linarith
    have hA_pos : 0 < neckDimensionlessArea u := by
      unfold neckDimensionlessArea; positivity
    have hJ_nn : 0 ≤ 2 * neckDimensionlessSpin u := by
      unfold neckDimensionlessSpin; positivity
    have hsq_diff :
        (neckDimensionlessArea u) ^ 2 - (2 * neckDimensionlessSpin u) ^ 2 =
          9 * (1 - u) ^ 3 * (9 - u) / (3 - u) ^ 4 := by
      unfold neckDimensionlessArea neckDimensionlessSpin
      have h3u_ne : (3 - u) ≠ 0 := h3u_pos.ne'
      have h3u2_ne : (3 - u) ^ 2 ≠ 0 := pow_ne_zero 2 h3u_ne
      rw [mul_div_assoc', div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu_nn]
      field_simp [h3u_ne, h3u2_ne]; ring
    have hdiff_pos : 0 < (neckDimensionlessArea u) ^ 2 - (2 * neckDimensionlessSpin u) ^ 2 := by
      rw [hsq_diff]; positivity
    nlinarith [hA_pos, hJ_nn, hdiff_pos]

/-- **Intrinsic `ℍ²`-Geodesic Convexity Throat Comparison (`Thm 24` Pointwise Defect Positivity)**:
1. Along any `C¹` curve `u : ℝ → ℝ` on `[0, 1]` whose derivative satisfies the `ℍ²`-geodesic
   concavity equation `HasDerivAt (deriv u) (-e^{-2 u(t)} (Y'(t))²) t` on `(0, 1)`,
   `u 1 - u 0 ≤ deriv u 0` (`ξ^u ≥ δu`);
2. For every `δa : ℝ`, `0 ≤ e^{2 δa} - 1 - 2 δa`, with equality `↔ δa = 0`. -/
public theorem hyperbolic_throat_geodesic_convexity_and_exp_defect :
    (∀ (u dY : ℝ → ℝ),
      ContinuousOn u (Icc 0 1) →
      ContinuousOn (deriv u) (Icc 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (deriv u t) t) →
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (deriv u) (-Real.exp (-(2 * u t)) * (dY t) ^ 2) t) →
      u 1 - u 0 ≤ deriv u 0) ∧
    (∀ δa : ℝ, 0 ≤ Real.exp (2 * δa) - 1 - 2 * δa ∧
      (Real.exp (2 * δa) - 1 - 2 * δa = 0 ↔ δa = 0)) := by
  constructor
  · intro u dY hu_cont hdu_cont hu_deriv hdu_deriv
    rcases exists_hasDerivAt_eq_slope u (deriv u) (by norm_num : (0 : ℝ) < 1) hu_cont hu_deriv with
      ⟨c, hc, hslope⟩
    rw [sub_zero, div_one] at hslope
    -- `deriv u` is antitone on `[0, c]` because its derivative is `≤ 0` on `(0, 1)`:
    have hanti : AntitoneOn (deriv u) (Icc 0 c) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 c) (hdu_cont.mono ?_) ?_ ?_
      · exact Icc_subset_Icc_right hc.2.le
      · rw [interior_Icc]
        intro t ht
        exact (hdu_deriv t ⟨ht.1, lt_trans ht.2 hc.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hdu_deriv t ⟨ht.1, lt_trans ht.2 hc.2⟩).deriv]
        have hnn : 0 ≤ Real.exp (-(2 * u t)) * (dY t) ^ 2 := by positivity
        linarith
    have hle : deriv u c ≤ deriv u 0 := hanti ⟨le_refl 0, hc.1.le⟩ ⟨hc.1.le, le_refl c⟩ hc.1.le
    linarith [hslope, hle]
  · intro δa
    have hexp_ge : 2 * δa + 1 ≤ Real.exp (2 * δa) := Real.add_one_le_exp (2 * δa)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro hzero
      by_contra hne
      have h2ne : 2 * δa ≠ 0 := mul_ne_zero two_ne_zero hne
      have hlt := Real.add_one_lt_exp h2ne
      linarith
    · intro h0
      rw [h0]; simp

/-! ### 5. Theorem 29 — Doubly Extremal Soliton Core Elimination (`4 Re 𝒬` Slice Law & Strip Flux) -/

/-- **Theorem 29(a) — Universal Throat Virasoro Slice Decomposition (`4 Re 𝒬`, Zero `c₁` Restriction)**:
Relative to any `x`-independent throat profile `(a₀, u₀, Y₀, S₀)` (`k₀ = a₀ + u₀ / 2`,
`dxConformal a₀ = dxConformal u₀ = dxConformal Y₀ = dxConformal S₀ = 0`, `S₀ = e^{k₀}` up to scale so
`∂_y S₀ = S₀ ∂_y k₀` and `∂_y² S₀ = S₀ (∂_y² k₀ + (∂_y k₀)²)`, solving the 1D throat Routhian
`-∂_y² k₀ = Λ e^{2 a₀} + (1 / 4)((∂_y u₀)² + e^{-2 u₀} (∂_y Y₀)²)`), factoring `ρ = S₀ q` and
`δk = k - k₀` on any solution of `routhianELk μ Λ ρ k u = 0` and `routhianConstraintC μ Λ k u Y = 0`
cancels both `2 Λ ρ (e^{2k - u} - e^{2 a₀})` and `(1 / 2) ρ (|∂_y Ψ|² - |∂_y Ψ₀|²)` identically:
`4 (routhianQuadraticDiffQ μ ρ k u Y p).re =
  2 ρ μ⁻² ∂_x²(δk) - 2 μ⁻² (∂_x ρ) ∂_x(δk) + ρ μ⁻² ((∂_x u)² + e^{-2u} (∂_x Y)²) -
  2 ∂_y(S₀ ∂_y q - ρ ∂_y(δk))`. -/
public theorem universal_throat_virasoro_slice_decomposition
    {μ Λ : ℝ} {S : Set OrbitPlane} (hO : IsOpen S)
    {q k u Y S₀ k₀ : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ S)
    (hq2 : ContDiffOn ℝ 2 q S) (hk2 : ContDiffOn ℝ 2 k S)
    (hS₀2 : ContDiffOn ℝ 2 S₀ S) (hk₀2 : ContDiffOn ℝ 2 k₀ S)
    (hk₀_x : ∀ r ∈ S, dxConformal k₀ r = 0)
    (hS₀_y : ∀ r ∈ S, dyConformal S₀ r = S₀ r * dyConformal k₀ r)
    (hELk : routhianELk μ Λ (fun r => S₀ r * q r) k u p = 0)
    (hC : routhianConstraintC μ Λ k u Y p = 0) :
    let ρ : OrbitPlane → ℝ := fun r => S₀ r * q r
    let dk : OrbitPlane → ℝ := fun r => k r - k₀ r
    4 * (routhianQuadraticDiffQ μ ρ k u Y p).re =
      2 * ρ p * μ⁻¹ ^ 2 * dxConformal (dxConformal dk) p -
        2 * μ⁻¹ ^ 2 * dxConformal ρ p * dxConformal dk p +
        ρ p * μ⁻¹ ^ 2 * ((dxConformal u p) ^ 2 + Real.exp (-(2 * u p)) * (dxConformal Y p) ^ 2) -
        2 * dyConformal (fun r => S₀ r * dyConformal q r - ρ r * dyConformal dk r) p := by
  intro ρ dk
  have hnh : S ∈ 𝓝 p := hO.mem_nhds hp
  have hρ2 : ContDiffOn ℝ 2 ρ S := hS₀2.mul hq2
  have hdk2 : ContDiffOn ℝ 2 dk S := hk2.sub hk₀2
  -- Expand `4 * (routhianQuadraticDiffQ μ ρ k u Y p).re` in real partial derivatives:
  have hdz_ρ_re : (fun r => (dzConformal μ (fun s => (ρ s : ℂ)) r).re) =
      fun r => (1 / 2) * (μ⁻¹ * dxConformal ρ r) := by
    funext r; rw [dzConformal_ofReal]
    simp [← Complex.ofReal_inv, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
  have hdz_ρ_im : (fun r => (dzConformal μ (fun s => (ρ s : ℂ)) r).im) =
      fun r => -(1 / 2) * dyConformal ρ r := by
    funext r; rw [dzConformal_ofReal]
    simp [← Complex.ofReal_inv, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  have hρ_dx_d : DifferentiableAt ℝ (dxConformal ρ) p :=
    ((contDiffOn_dxConformal (k := 1) hO hρ2).contDiffAt hnh).differentiableAt (by decide)
  have hρ_dy_d : DifferentiableAt ℝ (dyConformal ρ) p :=
    ((contDiffOn_dyConformal (k := 1) hO hρ2).contDiffAt hnh).differentiableAt (by decide)
  have h4ReQ :
      4 * (routhianQuadraticDiffQ μ ρ k u Y p).re =
        (μ⁻¹ ^ 2 * dxConformal (dxConformal ρ) p - dyConformal (dyConformal ρ) p) -
          2 * (μ⁻¹ ^ 2 * dxConformal ρ p * dxConformal k p - dyConformal ρ p * dyConformal k p) +
          (1 / 2) * ρ p *
            ((μ⁻¹ ^ 2 * (dxConformal u p) ^ 2 - (dyConformal u p) ^ 2) +
              Real.exp (-(2 * u p)) * (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 - (dyConformal Y p) ^ 2)) := by
    unfold routhianQuadraticDiffQ
    have hdz2_re :
        (dzConformal μ (dzConformal μ (fun s => (ρ s : ℂ))) p).re =
          (1 / 4) * (μ⁻¹ ^ 2 * dxConformal (dxConformal ρ) p - dyConformal (dyConformal ρ) p) := by
      rw [dzConformal_re, hdz_ρ_re, hdz_ρ_im]
      have hx : dxConformal (fun r => (1 / 2) * (μ⁻¹ * dxConformal ρ r)) p =
          (1 / 2) * μ⁻¹ * dxConformal (dxConformal ρ) p := by
        change directional (directions 0) _ p = _
        rw [directional_mul_real (directions 0) (differentiableAt_const _)
              ((differentiableAt_const _).fun_mul hρ_dx_d),
            directional_const,
            directional_mul_real (directions 0) (differentiableAt_const _) hρ_dx_d,
            directional_const]
        unfold dxConformal; ring
      have hy : dyConformal (fun r => -(1 / 2) * dyConformal ρ r) p =
          -(1 / 2) * dyConformal (dyConformal ρ) p := by
        change directional (directions 1) _ p = _
        rw [directional_mul_real (directions 1) (differentiableAt_const _) hρ_dy_d,
            directional_const]
        unfold dyConformal; ring
      rw [hx, hy]; ring
    rw [Complex.add_re, Complex.sub_re, hdz2_re,
        dzConformal_ofReal μ ρ p, dzConformal_ofReal μ k p,
        dzConformal_ofReal μ u p, dzConformal_ofReal μ Y p]
    simp only [sq, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.re_ofNat, Complex.im_ofNat,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  -- Evaluate derivatives of `ρ = S₀ q` and `dk = k - k₀`:
  have hS₀_d := (hS₀2.contDiffAt hnh).differentiableAt (by decide)
  have hq_d := (hq2.contDiffAt hnh).differentiableAt (by decide)
  have hk_d := (hk2.contDiffAt hnh).differentiableAt (by decide)
  have hk₀_d := (hk₀2.contDiffAt hnh).differentiableAt (by decide)
  have hq_dy_d := ((contDiffOn_dyConformal (k := 1) hO hq2).contDiffAt hnh).differentiableAt (by decide)
  have hk₀_dy_d := ((contDiffOn_dyConformal (k := 1) hO hk₀2).contDiffAt hnh).differentiableAt (by decide)
  have hdk_dy_d := ((contDiffOn_dyConformal (k := 1) hO hdk2).contDiffAt hnh).differentiableAt (by decide)
  have hρ_d := (hρ2.contDiffAt hnh).differentiableAt (by decide)
  have hdk_dx_nh : dxConformal dk =ᶠ[𝓝 p] dxConformal k := by
    filter_upwards [hnh] with r hr
    dsimp only [dk]
    change directional (directions 0) _ r = _
    rw [directional_sub_real (directions 0)
          ((hk2.contDiffAt (hO.mem_nhds hr)).differentiableAt (by decide))
          ((hk₀2.contDiffAt (hO.mem_nhds hr)).differentiableAt (by decide))]
    change dxConformal k r - dxConformal k₀ r = dxConformal k r
    rw [hk₀_x r hr, sub_zero]
  have hdk_dx_p : dxConformal dk p = dxConformal k p := hdk_dx_nh.self_of_nhds
  have hdk_dxx_p : dxConformal (dxConformal dk) p = dxConformal (dxConformal k) p :=
    directional_congr (directions 0) hdk_dx_nh
  have hdk_dy_nh : dyConformal dk =ᶠ[𝓝 p] fun r => dyConformal k r - dyConformal k₀ r := by
    filter_upwards [hnh] with r hr
    exact directional_sub_real (directions 1)
      ((hk2.contDiffAt (hO.mem_nhds hr)).differentiableAt (by decide))
      ((hk₀2.contDiffAt (hO.mem_nhds hr)).differentiableAt (by decide))
  have hdk_dy_p : dyConformal dk p = dyConformal k p - dyConformal k₀ p := hdk_dy_nh.self_of_nhds
  have hdk_dyy_p : dyConformal (dyConformal dk) p =
      dyConformal (dyConformal k) p - dyConformal (dyConformal k₀) p := by
    change directional (directions 1) (dyConformal dk) p = _
    rw [directional_congr (directions 1) hdk_dy_nh,
        directional_sub_real (directions 1)
          (((contDiffOn_dyConformal (k := 1) hO hk2).contDiffAt hnh).differentiableAt (by decide))
          hk₀_dy_d]
    rfl
  have hρ_dy_nh : dyConformal ρ =ᶠ[𝓝 p] fun r => S₀ r * (dyConformal k₀ r * q r + dyConformal q r) := by
    filter_upwards [hnh] with r hr
    dsimp only [ρ]
    change directional (directions 1) _ r = _
    rw [directional_mul_real (directions 1)
          ((hS₀2.contDiffAt (hO.mem_nhds hr)).differentiableAt (by decide))
          ((hq2.contDiffAt (hO.mem_nhds hr)).differentiableAt (by decide))]
    change dyConformal S₀ r * q r + S₀ r * dyConformal q r = _
    rw [hS₀_y r hr]; ring
  have hρ_dy_p : dyConformal ρ p = S₀ p * (dyConformal k₀ p * q p + dyConformal q p) :=
    hρ_dy_nh.self_of_nhds
  have hρ_dyy_p : dyConformal (dyConformal ρ) p =
      S₀ p * ((dyConformal (dyConformal k₀) p + (dyConformal k₀ p) ^ 2) * q p +
        2 * dyConformal k₀ p * dyConformal q p + dyConformal (dyConformal q) p) := by
    change directional (directions 1) (dyConformal ρ) p = _
    rw [directional_congr (directions 1) hρ_dy_nh,
        directional_mul_real (directions 1) hS₀_d ((hk₀_dy_d.fun_mul hq_d).fun_add hq_dy_d),
        directional_add_real (directions 1) (hk₀_dy_d.fun_mul hq_d) hq_dy_d,
        directional_mul_real (directions 1) hk₀_dy_d hq_d]
    change dyConformal S₀ p * _ + S₀ p * _ = _
    rw [hS₀_y p hp]; unfold dyConformal; ring
  have hflux_dy :
      dyConformal (fun r => S₀ r * dyConformal q r - ρ r * dyConformal dk r) p =
        S₀ p * (dyConformal k₀ p * dyConformal q p + dyConformal (dyConformal q) p) -
          (dyConformal ρ p * dyConformal dk p + ρ p * dyConformal (dyConformal dk) p) := by
    change directional (directions 1) _ p = _
    rw [directional_sub_real (directions 1) (hS₀_d.fun_mul hq_dy_d) (hρ_d.fun_mul hdk_dy_d),
        directional_mul_real (directions 1) hS₀_d hq_dy_d,
        directional_mul_real (directions 1) hρ_d hdk_dy_d]
    change (dyConformal S₀ p * dyConformal q p + S₀ p * dyConformal (dyConformal q) p) -
      (dyConformal ρ p * dyConformal dk p + ρ p * dyConformal (dyConformal dk) p) = _
    rw [hS₀_y p hp]; ring
  -- Substitute `routhianELk = 0` and `routhianConstraintC = 0`:
  unfold routhianELk conformalLaplacian at hELk
  unfold routhianConstraintC conformalLaplacian conformalDot at hC
  have hELk_eq : μ⁻¹ ^ 2 * dxConformal (dxConformal ρ) p =
      -dyConformal (dyConformal ρ) p - 2 * Λ * ρ p * Real.exp (2 * k p - u p) := by
    linarith
  have hC_eq : dyConformal (dyConformal k) p =
      -μ⁻¹ ^ 2 * dxConformal (dxConformal k) p - Λ * Real.exp (2 * k p - u p) -
        (1 / 4) * (μ⁻¹ ^ 2 * (dxConformal u p) ^ 2 + (dyConformal u p) ^ 2 +
          Real.exp (-(2 * u p)) * (μ⁻¹ ^ 2 * (dxConformal Y p) ^ 2 + (dyConformal Y p) ^ 2)) := by
    linarith
  rw [h4ReQ, hELk_eq, hflux_dy, hdk_dx_p, hdk_dxx_p, hdk_dy_p, hdk_dyy_p, hρ_dy_p, hρ_dyy_p,
      hC_eq]
  dsimp only [ρ]
  ring

/-- **Theorem 29(b) — Doubly Extremal Soliton Core Routhian Geodesic Flux Elimination on `ℝ × [a₂, b₂]`**:
On the infinite strip `ℝ × [a₂, b₂]` (`a₂ < b₂`), if `(U₁, V₁, a₁f, Y₁)` solves
`(conformalEqV, conformalEqU, conformalEqY) = 0` on `ℝ × (a₂, b₂)` with `U₁ V₁ > 0` and
nonnegative Routhian geodesic slope `routhianFirstVarResidual ≥ 0` on `ℝ × (a₂, b₂)`,
vanishing polar-axis normal flux `J_{1,y}(x, a₂) = J_{1,y}(x, b₂) = 0` for all `x ∈ ℝ`,
and vanishing asymptotic end flux `lim_{R → +∞} ∫_{a₂}^{b₂} μ⁻² (J_{1,x}(R, y) - J_{1,x}(-R, y)) dy = 0`,
then `routhianFirstVarResidual ≡ 0` across all of `ℝ × (a₂, b₂)`. -/
public theorem doubly_extremal_soliton_strip_flux_vanishing
    {μ Λ a₂ b₂ : ℝ} (ha₂ : a₂ < b₂)
    {Ωstrip : Set OrbitPlane} (hO : IsOpen Ωstrip)
    (hSubStrip : (univ : Set ℝ) ×ˢ Icc a₂ b₂ ⊆ Ωstrip)
    {U₁ V₁ a₁f Y₁ dk du₀ dY₀ : OrbitPlane → ℝ}
    (hJ0_c1 : ContDiffOn ℝ 1
      (fun p => μ⁻¹ ^ 2 * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 p) Ωstrip)
    (hJ1_c1 : ContDiffOn ℝ 1
      (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1) Ωstrip)
    (hU₁ : ContDiffOn ℝ 2 U₁ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂))
    (hV₁ : ContDiffOn ℝ 2 V₁ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂))
    (hY₁ : ContDiffOn ℝ 2 Y₁ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂))
    (hdk : ContDiffOn ℝ 2 dk ((univ : Set ℝ) ×ˢ Ioo a₂ b₂))
    (hdu₀ : ContDiffOn ℝ 1 du₀ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂))
    (hdY₀ : ContDiffOn ℝ 1 dY₀ ((univ : Set ℝ) ×ˢ Ioo a₂ b₂))
    (hUV_pos : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, 0 < U₁ p ∧ 0 < V₁ p)
    (heqV : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, conformalEqV μ Λ U₁ V₁ a₁f Y₁ p = 0)
    (heqU : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, conformalEqU μ Λ U₁ V₁ a₁f Y₁ p = 0)
    (heqY : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂, conformalEqY μ U₁ V₁ Y₁ p = 0)
    (hC1_nn : ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂,
      0 ≤ routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p)
    (hAxisFlux : ∀ x : ℝ,
      routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 (x, a₂) = 0 ∧
      routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 (x, b₂) = 0)
    (hEndFlux : Tendsto
      (fun R : ℝ => ∫ y in a₂..b₂,
        (μ⁻¹ ^ 2 * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 (R, y) -
          μ⁻¹ ^ 2 * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 (-R, y)))
      atTop (𝓝 0)) :
    ∀ p ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂,
      routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ p = 0 := by
  let J0 : OrbitPlane → ℝ := fun q => μ⁻¹ ^ 2 * routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 0 q
  let J1 : OrbitPlane → ℝ := fun q => routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀ 1 q
  let DivJ : OrbitPlane → ℝ := fun q => dxConformal J0 q + dyConformal J1 q
  have hO_int : IsOpen ((univ : Set ℝ) ×ˢ Ioo a₂ b₂) := isOpen_univ.prod isOpen_Ioo
  have hDiv_eq_ioo : ∀ q ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂,
      DivJ q = (U₁ q * V₁ q) * routhianFirstVarResidual μ Λ V₁ a₁f Y₁ dk du₀ dY₀ q := by
    intro q hq
    have hnh := hO_int.mem_nhds hq
    have hpt := routhian_variation_weightedDivergence_eq μ Λ
      (a₁f := a₁f)
      (hU₁.contDiffAt hnh) (hV₁.contDiffAt hnh) (hY₁.contDiffAt hnh) (hdk.contDiffAt hnh)
      ((hdu₀.contDiffAt hnh).differentiableAt (by decide))
      ((hdY₀.contDiffAt hnh).differentiableAt (by decide))
      (hUV_pos q hq).1.ne' (hUV_pos q hq).2.ne'
    rw [heqV q hq, heqU q hq, heqY q hq] at hpt
    have hdiv_rw : weightedDivergence directions (conformalWeights μ)
        (routhianVariationFlux U₁ V₁ Y₁ dk du₀ dY₀) q = DivJ q := by
      unfold weightedDivergence DivJ dxConformal dyConformal J0 J1 conformalWeights
      rw [Fin.sum_univ_two]
      simp [one_mul]
    linarith
  have hDiv_cont_Ω : ContinuousOn DivJ Ωstrip :=
    (contDiffOn_dxConformal (k := 0) hO hJ0_c1).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hJ1_c1).continuousOn
  -- On every finite rectangle `[-R, R] × [a₂, b₂]` (`R > 0`), `DivJ ≥ 0` and its integral equals the end flux:
  have hrect_int : ∀ R : ℝ, 0 < R →
      (∀ q ∈ orbitRect (-R) R a₂ b₂, 0 ≤ DivJ q) ∧
      (∫ q in orbitRect (-R) R a₂ b₂, DivJ q) =
        ∫ y in a₂..b₂, (J0 (R, y) - J0 (-R, y)) := by
    intro R hR
    have hR_lt : -R < R := by linarith
    have hSubR : orbitRect (-R) R a₂ b₂ ⊆ Ωstrip :=
      fun q hq => hSubStrip ⟨mem_univ q.1, hq.2⟩
    have hDiv_cont_R : ContinuousOn DivJ (orbitRect (-R) R a₂ b₂) := hDiv_cont_Ω.mono hSubR
    have hDiv_nn_R : ∀ q ∈ orbitRect (-R) R a₂ b₂, 0 ≤ DivJ q := by
      refine continuousOn_orbitRect_nonneg_of_Ioo_nonneg hR_lt ha₂ hDiv_cont_R fun q hq => ?_
      have hq_in : q ∈ (univ : Set ℝ) ×ˢ Ioo a₂ b₂ := ⟨mem_univ q.1, hq.2⟩
      rw [hDiv_eq_ioo q hq_in]
      exact mul_nonneg
        (mul_pos (hUV_pos q hq_in).1 (hUV_pos q hq_in).2).le
        (hC1_nn q hq_in)
    have hi0 : IntegrableOn (dxConformal J0) (orbitRect (-R) R a₂ b₂) volume :=
      ((contDiffOn_dxConformal (k := 0) hO hJ0_c1).continuousOn.mono hSubR).integrableOn_compact
        (orbitRect_isCompact (-R) R a₂ b₂)
    have hi1 : IntegrableOn (dyConformal J1) (orbitRect (-R) R a₂ b₂) volume :=
      ((contDiffOn_dyConformal (k := 0) hO hJ1_c1).continuousOn.mono hSubR).integrableOn_compact
        (orbitRect_isCompact (-R) R a₂ b₂)
    have hint : (∫ q in orbitRect (-R) R a₂ b₂, DivJ q) =
        ∫ y in a₂..b₂, (J0 (R, y) - J0 (-R, y)) := by
      dsimp only [DivJ]
      rw [integral_add hi0 hi1,
          rect_integral_dxConformal_eq_boundary hR_lt.le ha₂.le hO hSubR hJ0_c1,
          rect_integral_dyConformal_eq_boundary hR_lt.le ha₂.le hO hSubR hJ1_c1]
      have hIy : (∫ x in (-R)..R, (J1 (x, b₂) - J1 (x, a₂))) = 0 := by
        have hc : ∀ x ∈ uIcc (-R) R, J1 (x, b₂) - J1 (x, a₂) = 0 := by
          intro x _hx; dsimp only [J1]; rw [(hAxisFlux x).1, (hAxisFlux x).2, sub_self]
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
      linarith
    exact ⟨hDiv_nn_R, hint⟩
  -- For any fixed `R₀ > 0` and all `R ≥ R₀`, `∫_{[-R₀, R₀] × [a₂, b₂]} DivJ ≤ ∫_{[-R, R] × [a₂, b₂]} DivJ → 0`:
  intro p hp
  let R₀ : ℝ := |p.1| + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hp_in_R₀ : p ∈ orbitRect (-R₀) R₀ a₂ b₂ := by
    refine ⟨⟨?_, ?_⟩, Ioo_subset_Icc_self hp.2⟩
    · linarith [neg_abs_le p.1]
    · linarith [le_abs_self p.1]
  have hI_R₀_nn : 0 ≤ ∫ q in orbitRect (-R₀) R₀ a₂ b₂, DivJ q :=
    setIntegral_nonneg (orbitRect_measurableSet (-R₀) R₀ a₂ b₂) (hrect_int R₀ hR₀_pos).1
  have hI_R₀_le : ∀ᶠ R : ℝ in atTop,
      (∫ q in orbitRect (-R₀) R₀ a₂ b₂, DivJ q) ≤
        ∫ y in a₂..b₂, (J0 (R, y) - J0 (-R, y)) := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
    rw [← (hrect_int R hR_pos).2]
    have hSub_RR : orbitRect (-R₀) R₀ a₂ b₂ ⊆ orbitRect (-R) R a₂ b₂ := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
    have hSubΩ_R : orbitRect (-R) R a₂ b₂ ⊆ Ωstrip :=
      fun q hq => hSubStrip ⟨mem_univ q.1, hq.2⟩
    have hi_R : IntegrableOn DivJ (orbitRect (-R) R a₂ b₂) volume :=
      (hDiv_cont_Ω.mono hSubΩ_R).integrableOn_compact (orbitRect_isCompact (-R) R a₂ b₂)
    exact setIntegral_mono_set hi_R
      ((ae_restrict_iff' (orbitRect_measurableSet (-R) R a₂ b₂)).mpr
        (Filter.Eventually.of_forall (hrect_int R hR_pos).1))
      hSub_RR.eventuallyLE
  have hI_R₀_le_zero : (∫ q in orbitRect (-R₀) R₀ a₂ b₂, DivJ q) ≤ 0 :=
    ge_of_tendsto hEndFlux hI_R₀_le
  have hI_R₀_zero : (∫ q in orbitRect (-R₀) R₀ a₂ b₂, DivJ q) = 0 :=
    le_antisymm hI_R₀_le_zero hI_R₀_nn
  have hSubΩ_R₀ : orbitRect (-R₀) R₀ a₂ b₂ ⊆ Ωstrip :=
    fun q hq => hSubStrip ⟨mem_univ q.1, hq.2⟩
  have hDiv_p_zero := nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
    (by linarith : -R₀ < R₀) ha₂ (hDiv_cont_Ω.mono hSubΩ_R₀)
    (hrect_int R₀ hR₀_pos).1 hI_R₀_zero p hp_in_R₀
  rw [hDiv_eq_ioo p hp] at hDiv_p_zero
  have hUV_ne : U₁ p * V₁ p ≠ 0 := (mul_pos (hUV_pos p hp).1 (hUV_pos p hp).2).ne'
  exact (mul_eq_zero.mp hDiv_p_zero).resolve_left hUV_ne

/-! ### 6. Theorem 21 Step 1(2) — Self-Contained Linearized Type-D Antisymmetric Harmonic Decoupling -/

private theorem dir_comm2_ac {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (u v : OrbitPlane) :
    directional u (directional v f) p = directional v (directional u f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [hd u v, hd v u, hsym.eq u v]

/-- Subharmonic maximum principle (`0 ≤ Δ_μ f` on `(a₁, b₁) × (a₂, b₂)`, `f ∈ C⁰([a₁, b₁] × [a₂, b₂])`,
`f|_{∂D} ≤ 0 ⟹ f ≤ 0` on `[a₁, b₁] × [a₂, b₂]`) via the strict subharmonic barrier
`f_ε(x, y) = f(x, y) + ε (y - a₂)(y - b₂)`. -/
public theorem rect_subharmonic_le_zero
    {μ a₁ b₁ a₂ b₂ : ℝ} (_h₁ : a₁ < b₁) (_h₂ : a₂ < b₂)
    {f : OrbitPlane → ℝ}
    (hfC : ContinuousOn f (orbitRect a₁ b₁ a₂ b₂))
    (hf2 : ContDiffOn ℝ 2 f (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hfDir : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → f p ≤ 0)
    (hfSub : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ conformalLaplacian μ f p) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, f p ≤ 0 := by
  let D := orbitRect a₁ b₁ a₂ b₂
  let D_oo := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO_oo : IsOpen D_oo := isOpen_Ioo.prod isOpen_Ioo
  have hComp : IsCompact D := orbitRect_isCompact a₁ b₁ a₂ b₂
  intro p₀ hp₀
  by_contra hpos₀
  push Not at hpos₀
  let ε : ℝ := f p₀ / (2 * ((b₂ - a₂) ^ 2 + 1))
  have hden_pos : 0 < 2 * ((b₂ - a₂) ^ 2 + 1) := by positivity
  have hε_pos : 0 < ε := div_pos hpos₀ hden_pos
  let b : OrbitPlane → ℝ := fun q => (q.2 - a₂) * (q.2 - b₂)
  let fε : OrbitPlane → ℝ := fun q => f q + ε * b q
  have hb_c2 : ContDiff ℝ 2 b :=
    (contDiff_snd.sub contDiff_const).mul (contDiff_snd.sub contDiff_const)
  have hfεC : ContinuousOn fε D :=
    hfC.add (continuousOn_const.mul hb_c2.continuous.continuousOn)
  have hne : D.Nonempty := ⟨p₀, hp₀⟩
  rcases hComp.exists_isMaxOn hne hfεC with ⟨pₘ, hpₘD, hpₘMax⟩
  have hbp₀_ge : -((b₂ - a₂) ^ 2) ≤ b p₀ := by
    dsimp only [b]
    have hy1 := hp₀.2.1
    have hy2 := hp₀.2.2
    nlinarith
  have hfε_p₀_pos : 0 < fε p₀ := by
    dsimp only [fε, ε]
    have h1 : f p₀ / (2 * ((b₂ - a₂) ^ 2 + 1)) * (2 * ((b₂ - a₂) ^ 2 + 1)) = f p₀ :=
      div_mul_cancel₀ _ hden_pos.ne'
    nlinarith [hbp₀_ge, hε_pos, h1]
  have hfε_max_pos : 0 < fε pₘ := lt_of_lt_of_le hfε_p₀_pos (hpₘMax hp₀)
  have hpₘ_not_bnd : ¬(pₘ.1 = a₁ ∨ pₘ.1 = b₁ ∨ pₘ.2 = a₂ ∨ pₘ.2 = b₂) := by
    intro hbnd
    have hf0 := hfDir pₘ hpₘD hbnd
    have hb_np : b pₘ ≤ 0 := by
      dsimp only [b]
      nlinarith [hpₘD.2.1, hpₘD.2.2]
    have hfε_np : fε pₘ ≤ 0 := by
      dsimp only [fε]; nlinarith [hf0, hε_pos, hb_np]
    linarith
  push Not at hpₘ_not_bnd
  rcases hpₘ_not_bnd with ⟨hxa, hxb, hya, hyb⟩
  have hpₘ_oo : pₘ ∈ D_oo :=
    ⟨⟨lt_of_le_of_ne hpₘD.1.1 (Ne.symm hxa), lt_of_le_of_ne hpₘD.1.2 hxb⟩,
     ⟨lt_of_le_of_ne hpₘD.2.1 (Ne.symm hya), lt_of_le_of_ne hpₘD.2.2 hyb⟩⟩
  have hfε2 : ContDiffOn ℝ 2 fε D_oo :=
    hf2.add (contDiffOn_const.mul hb_c2.contDiffOn)
  -- Second derivative test at the interior maximum `pₘ`:
  have hfεc2 : ContDiffAt ℝ 2 fε pₘ := hfε2.contDiffAt (hO_oo.mem_nhds hpₘ_oo)
  let gx : ℝ → ℝ := fun t => fε (t, pₘ.2)
  let gy : ℝ → ℝ := fun t => fε (pₘ.1, t)
  have hgx_c2 : ContDiffAt ℝ 2 gx pₘ.1 :=
    hfεc2.comp pₘ.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hgy_c2 : ContDiffAt ℝ 2 gy pₘ.2 :=
    hfεc2.comp pₘ.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  have hx_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
    hpₘ_oo.1.1 hpₘ_oo.1.2 hgx_c2 (fun t ht => hpₘMax (a := (t, pₘ.2)) ⟨ht, hpₘD.2⟩)
  have hy_test := deriv_zero_and_second_deriv_nonpos_of_interior_max
    hpₘ_oo.2.1 hpₘ_oo.2.2 hgy_c2 (fun t ht => hpₘMax (a := (pₘ.1, t)) ⟨hpₘD.1, ht⟩)
  have hgx_d1_ev : deriv gx =ᶠ[𝓝 pₘ.1] fun t => dxConformal fε (t, pₘ.2) := by
    have hopen_x : IsOpen {t : ℝ | (t, pₘ.2) ∈ D_oo} :=
      hO_oo.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen_x.mem_nhds hpₘ_oo] with t htU
    exact (hasDerivAt_slice_first
      ((hfε2.contDiffAt (hO_oo.mem_nhds htU)).differentiableAt (by decide))).deriv
  have hgy_d1_ev : deriv gy =ᶠ[𝓝 pₘ.2] fun t => dyConformal fε (pₘ.1, t) := by
    have hopen_y : IsOpen {t : ℝ | (pₘ.1, t) ∈ D_oo} :=
      hO_oo.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen_y.mem_nhds hpₘ_oo] with t htU
    exact (hasDerivAt_slice_second
      ((hfε2.contDiffAt (hO_oo.mem_nhds htU)).differentiableAt (by decide))).deriv
  have hdxx_le : dxConformal (dxConformal fε) pₘ ≤ 0 := by
    have hd2 := hgx_d1_ev.deriv_eq
    have hdx_diff : DifferentiableAt ℝ (dxConformal fε) (pₘ.1, pₘ.2) := by
      rw [Prod.mk.eta]
      exact ((contDiffOn_dxConformal (k := 1) hO_oo hfε2).contDiffAt
        (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
    have hsl := (hasDerivAt_slice_first hdx_diff).deriv
    rw [Prod.mk.eta] at hsl
    linarith [hx_test.2]
  have hdyy_le : dyConformal (dyConformal fε) pₘ ≤ 0 := by
    have hd2 := hgy_d1_ev.deriv_eq
    have hdy_diff : DifferentiableAt ℝ (dyConformal fε) (pₘ.1, pₘ.2) := by
      rw [Prod.mk.eta]
      exact ((contDiffOn_dyConformal (k := 1) hO_oo hfε2).contDiffAt
        (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
    have hsl := (hasDerivAt_slice_second hdy_diff).deriv
    rw [Prod.mk.eta] at hsl
    linarith [hy_test.2]
  have hLap_le : conformalLaplacian μ fε pₘ ≤ 0 := by
    unfold conformalLaplacian
    have h1 : μ⁻¹ ^ 2 * dxConformal (dxConformal fε) pₘ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdxx_le
    linarith
  have hb_dx_all : dxConformal b = fun _ => 0 := by
    funext q
    have hd1 : DifferentiableAt ℝ (fun r : OrbitPlane => r.2 - a₂) q :=
      (differentiable_snd.sub (differentiable_const a₂)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun r : OrbitPlane => r.2 - b₂) q :=
      (differentiable_snd.sub (differentiable_const b₂)).differentiableAt
    have hy_dx : ∀ c : ℝ, dxConformal (fun r : OrbitPlane => r.2 - c) q = 0 := by
      intro c
      have h : HasFDerivAt (fun r : OrbitPlane => r.2 - c) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const c
      unfold dxConformal directional; rw [h.fderiv]; simp [directions, radial]
    change directional (directions 0) _ q = _
    rw [directional_mul_real (directions 0) hd1 hd2]
    change dxConformal (fun r : OrbitPlane => r.2 - a₂) q * _ +
      _ * dxConformal (fun r : OrbitPlane => r.2 - b₂) q = _
    rw [hy_dx a₂, hy_dx b₂]; ring
  have hb_dy_all : dyConformal b = fun q => 2 * q.2 - a₂ - b₂ := by
    funext q
    have hd1 : DifferentiableAt ℝ (fun r : OrbitPlane => r.2 - a₂) q :=
      (differentiable_snd.sub (differentiable_const a₂)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun r : OrbitPlane => r.2 - b₂) q :=
      (differentiable_snd.sub (differentiable_const b₂)).differentiableAt
    have hy_dy : ∀ c : ℝ, dyConformal (fun r : OrbitPlane => r.2 - c) q = 1 := by
      intro c
      have h : HasFDerivAt (fun r : OrbitPlane => r.2 - c) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const c
      unfold dyConformal directional; rw [h.fderiv]; simp [directions, polar]
    change directional (directions 1) _ q = _
    rw [directional_mul_real (directions 1) hd1 hd2]
    change dyConformal (fun r : OrbitPlane => r.2 - a₂) q * _ +
      _ * dyConformal (fun r : OrbitPlane => r.2 - b₂) q = _
    rw [hy_dy a₂, hy_dy b₂]; ring
  have hLap_b : conformalLaplacian μ b pₘ = 2 := by
    unfold conformalLaplacian
    rw [hb_dx_all, hb_dy_all]
    have hx0 : dxConformal (fun _ : OrbitPlane => (0 : ℝ)) pₘ = 0 := by
      unfold dxConformal; simp [directional_const]
    have hy2 : dyConformal (fun q : OrbitPlane => 2 * q.2 - a₂ - b₂) pₘ = 2 := by
      have h1 : HasFDerivAt (fun q : OrbitPlane => 2 * q.2 - a₂ - b₂)
          ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) pₘ := by
        have hs := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := pₘ)).const_mul (2 : ℝ)
        have hs2 := (hs.sub_const a₂).sub_const b₂
        simpa using hs2
      unfold dyConformal directional; rw [h1.fderiv]; simp [directions, polar]
    rw [hx0, hy2]; ring
  have hfε_dx_nh : dxConformal fε =ᶠ[𝓝 pₘ] fun q => dxConformal f q + ε * dxConformal b q := by
    filter_upwards [hO_oo.mem_nhds hpₘ_oo] with q hq
    have hfd := ((hf2.contDiffAt (hO_oo.mem_nhds hq)).differentiableAt (by decide))
    have hbd := (hb_c2.contDiffAt (x := q)).differentiableAt (by decide)
    change directional (directions 0) _ q = _
    rw [directional_add_real (directions 0) hfd ((differentiableAt_const ε).fun_mul hbd),
        directional_mul_real (directions 0) (differentiableAt_const ε) hbd, directional_const]
    unfold dxConformal; ring
  have hfε_dy_nh : dyConformal fε =ᶠ[𝓝 pₘ] fun q => dyConformal f q + ε * dyConformal b q := by
    filter_upwards [hO_oo.mem_nhds hpₘ_oo] with q hq
    have hfd := ((hf2.contDiffAt (hO_oo.mem_nhds hq)).differentiableAt (by decide))
    have hbd := (hb_c2.contDiffAt (x := q)).differentiableAt (by decide)
    change directional (directions 1) _ q = _
    rw [directional_add_real (directions 1) hfd ((differentiableAt_const ε).fun_mul hbd),
        directional_mul_real (directions 1) (differentiableAt_const ε) hbd, directional_const]
    unfold dyConformal; ring
  have hLap_fε : conformalLaplacian μ fε pₘ = conformalLaplacian μ f pₘ + ε * conformalLaplacian μ b pₘ := by
    have hfc2 := hf2.contDiffAt (hO_oo.mem_nhds hpₘ_oo)
    have hbc2 := hb_c2.contDiffAt (x := pₘ)
    have hf_dx_d : DifferentiableAt ℝ (dxConformal f) pₘ :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hfc2).differentiableAt (by decide)
    have hf_dy_d : DifferentiableAt ℝ (dyConformal f) pₘ :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hfc2).differentiableAt (by decide)
    have hb_dx_d : DifferentiableAt ℝ (dxConformal b) pₘ :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hbc2).differentiableAt (by decide)
    have hb_dy_d : DifferentiableAt ℝ (dyConformal b) pₘ :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hbc2).differentiableAt (by decide)
    unfold conformalLaplacian
    have hdxx : dxConformal (dxConformal fε) pₘ =
        dxConformal (dxConformal f) pₘ + ε * dxConformal (dxConformal b) pₘ := by
      change directional (directions 0) (dxConformal fε) pₘ = _
      rw [directional_congr (directions 0) hfε_dx_nh,
          directional_add_real (directions 0) hf_dx_d ((differentiableAt_const ε).fun_mul hb_dx_d),
          directional_mul_real (directions 0) (differentiableAt_const ε) hb_dx_d,
          directional_const]
      unfold dxConformal; ring
    have hdyy : dyConformal (dyConformal fε) pₘ =
        dyConformal (dyConformal f) pₘ + ε * dyConformal (dyConformal b) pₘ := by
      change directional (directions 1) (dyConformal fε) pₘ = _
      rw [directional_congr (directions 1) hfε_dy_nh,
          directional_add_real (directions 1) hf_dy_d ((differentiableAt_const ε).fun_mul hb_dy_d),
          directional_mul_real (directions 1) (differentiableAt_const ε) hb_dy_d,
          directional_const]
      unfold dyConformal; ring
    rw [hdxx, hdyy]; ring
  have hsub_pm := hfSub pₘ hpₘ_oo
  rw [hLap_fε, hLap_b] at hLap_le
  linarith

/-- Real Dirichlet harmonic uniqueness (`Δ_μ g = 0` on `(a₁, b₁) × (a₂, b₂)`, `g ∈ C⁰([a₁, b₁] × [a₂, b₂])`,
`g|_{∂D} = 0 ⟹ g ≡ 0`) via `rect_subharmonic_le_zero`. -/
public theorem rect_dirichlet_harmonic_eq_zero
    {μ a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {g : OrbitPlane → ℝ}
    (hCont : ContinuousOn g (orbitRect a₁ b₁ a₂ b₂))
    (hg2 : ContDiffOn ℝ 2 g (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hDir : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → g p = 0)
    (hHarm : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalLaplacian μ g p = 0) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, g p = 0 := by
  have hle := rect_subharmonic_le_zero h₁ h₂ hCont hg2
    (fun p hp hb => (hDir p hp hb).le) (fun p hp => (hHarm p hp).ge)
  have hneg_lap : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      0 ≤ conformalLaplacian μ (fun q => -g q) p := by
    intro p hp
    have hlap : conformalLaplacian μ (fun q => -g q) p = -conformalLaplacian μ g p := by
      unfold conformalLaplacian dxConformal dyConformal
      have hdn (v : OrbitPlane) (h : OrbitPlane → ℝ) :
          directional v (fun q => -h q) = fun q => -directional v h q := by
        funext q; exact dir_neg_ac v h q
      rw [hdn, hdn, hdn, hdn]; ring
    rw [hlap, hHarm p hp, neg_zero]
  have hge := rect_subharmonic_le_zero (f := fun q => -g q) h₁ h₂ hCont.neg hg2.neg
    (fun p hp hb => by simp [hDir p hp hb]) hneg_lap
  intro p hp
  have hge_p : -g p ≤ 0 := hge p hp
  linarith [hle p hp, hge_p]

/-- **Theorem 21 Step 1(2) — Self-Contained Linearized Type-D Antisymmetric Mode Harmonic Decoupling**:
Around any Type-D background satisfying `(B3)` `∂_μ A = C A + (3 / 2) e^{2a} E`, any smooth
antisymmetric perturbation mode (`δM_+ = E f`, `δM_- = -E f`, `δT₁ = ∂̄_μ f + A f`,
`δT₂ = -∂_μ f - C f`) solving linearized `(L3)` `∂_μ δT₁ = (3 / 2) e^{2a} δM_+ - A δT₂`
cancels `(C A + (3 / 2) e^{2a} E) f` identically, satisfying `4 ∂_μ ∂̄_μ f = 0`
(`Δ_μ(Re f) = 0 ∧ Δ_μ(Im f) = 0`); under Dirichlet boundary condition `f|_{∂D} = 0`,
`f ≡ 0` across `[a₁, b₁] × [a₂, b₂]` and `δM_+ = δM_- = δT₁ = δT₂ ≡ 0` across `(a₁, b₁) × (a₂, b₂)`. -/
public theorem linearized_typeD_antisymmetric_mode_harmonic_and_vanishing
    {μ a₁ b₁ a₂ b₂ : ℝ} (_hμ : μ ≠ 0) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {a : OrbitPlane → ℝ} {E A C f dT₁ dT₂ dMp dMm : OrbitPlane → ℂ}
    (hfCont : ContinuousOn f (orbitRect a₁ b₁ a₂ b₂))
    (hf2_re : ContDiffOn ℝ 2 (fun q => (f q).re) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hf2_im : ContDiffOn ℝ 2 (fun q => (f q).im) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hA1 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      DifferentiableAt ℝ (fun q => (A q).re) p ∧ DifferentiableAt ℝ (fun q => (A q).im) p)
    (hB3 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ A p = C p * A p + (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * E p)
    (hdMp : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dMp p = E p * f p)
    (hdMm : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dMm p = -E p * f p)
    (hdT₁ : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dT₁ p = dbarConformal μ f p + A p * f p)
    (hdT₂ : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, dT₂ p = -dzConformal μ f p - C p * f p)
    (hL3 : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dzConformal μ dT₁ p = (3 / 2 : ℂ) * (Real.exp (2 * a p) : ℂ) * dMp p - A p * dT₂ p)
    (hDir : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → f p = 0) :
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      4 * dzConformal μ (dbarConformal μ f) p = 0 ∧
      conformalLaplacian μ (fun q => (f q).re) p = 0 ∧
      conformalLaplacian μ (fun q => (f q).im) p = 0) ∧
    (∀ p ∈ orbitRect a₁ b₁ a₂ b₂, f p = 0) ∧
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      dMp p = 0 ∧ dMm p = 0 ∧ dT₁ p = 0 ∧ dT₂ p = 0) := by
  let D := orbitRect a₁ b₁ a₂ b₂
  let D_oo := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO_oo : IsOpen D_oo := isOpen_Ioo.prod isOpen_Ioo
  have hharm_ioo : ∀ p ∈ D_oo,
      4 * dzConformal μ (dbarConformal μ f) p = 0 ∧
      conformalLaplacian μ (fun q => (f q).re) p = 0 ∧
      conformalLaplacian μ (fun q => (f q).im) p = 0 := by
    intro p hp
    have hnh : D_oo ∈ 𝓝 p := hO_oo.mem_nhds hp
    have hf_re2 : ContDiffAt ℝ 2 (fun q => (f q).re) p := hf2_re.contDiffAt hnh
    have hf_im2 : ContDiffAt ℝ 2 (fun q => (f q).im) p := hf2_im.contDiffAt hnh
    have hfd : ComplexDiffAt f p :=
      ⟨hf_re2.differentiableAt (by decide), hf_im2.differentiableAt (by decide)⟩
    have hdbar_diff : ComplexDiffAt (dbarConformal μ f) p := by
      have hrx := (dir_contDiffAt_ac (k := 1) (directions 0) hf_re2).differentiableAt (by decide)
      have hry := (dir_contDiffAt_ac (k := 1) (directions 1) hf_re2).differentiableAt (by decide)
      have hix := (dir_contDiffAt_ac (k := 1) (directions 0) hf_im2).differentiableAt (by decide)
      have hiy := (dir_contDiffAt_ac (k := 1) (directions 1) hf_im2).differentiableAt (by decide)
      have hre_eq : (fun q => (dbarConformal μ f q).re) =
          fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).re) q -
            dyConformal (fun r => (f r).im) q) := by
        funext q; exact dbarConformal_re μ f q
      have him_eq : (fun q => (dbarConformal μ f q).im) =
          fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).im) q +
            dyConformal (fun r => (f r).re) q) := by
        funext q; exact dbarConformal_im μ f q
      refine ⟨?_, ?_⟩
      · rw [hre_eq]
        exact (differentiableAt_const _).fun_mul (((differentiableAt_const _).fun_mul hrx).fun_sub hiy)
      · rw [him_eq]
        exact (differentiableAt_const _).fun_mul (((differentiableAt_const _).fun_mul hix).fun_add hry)
    have hdT₁_nh : dT₁ =ᶠ[𝓝 p] fun q => dbarConformal μ f q + A q * f q :=
      Filter.eventually_of_mem hnh hdT₁
    have hdz_dT₁ : dzConformal μ dT₁ p =
        dzConformal μ (dbarConformal μ f) p + dzConformal μ A p * f p + A p * dzConformal μ f p := by
      have hcongr : dzConformal μ dT₁ p = dzConformal μ (fun q => dbarConformal μ f q + A q * f q) p := by
        have hre : (fun q => (dT₁ q).re) =ᶠ[𝓝 p] fun q => (dbarConformal μ f q + A q * f q).re :=
          hdT₁_nh.fun_comp Complex.re
        have him : (fun q => (dT₁ q).im) =ᶠ[𝓝 p] fun q => (dbarConformal μ f q + A q * f q).im :=
          hdT₁_nh.fun_comp Complex.im
        unfold dzConformal dxConformal dyConformal
        rw [directional_congr (directions 0) hre, directional_congr (directions 0) him,
            directional_congr (directions 1) hre, directional_congr (directions 1) him]
      have hA1p : ComplexDiffAt A p := hA1 p hp
      rw [hcongr, dzConformal_add μ hdbar_diff (hA1p.mul hfd),
          dzConformal_mul μ hA1p hfd]
      ring
    have hl3 := hL3 p hp
    rw [hdz_dT₁, hB3 p hp, hdMp p hp, hdT₂ p hp] at hl3
    have hdzdbar_zero : dzConformal μ (dbarConformal μ f) p = 0 := by
      linear_combination hl3
    have h4zero : 4 * dzConformal μ (dbarConformal μ f) p = 0 := by
      rw [hdzdbar_zero, mul_zero]
    have hrx : DifferentiableAt ℝ (dxConformal (fun r => (f r).re)) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hf_re2).differentiableAt (by decide)
    have hry : DifferentiableAt ℝ (dyConformal (fun r => (f r).re)) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hf_re2).differentiableAt (by decide)
    have hix : DifferentiableAt ℝ (dxConformal (fun r => (f r).im)) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hf_im2).differentiableAt (by decide)
    have hiy : DifferentiableAt ℝ (dyConformal (fun r => (f r).im)) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hf_im2).differentiableAt (by decide)
    have hdbar_re_fn : (fun q => (dbarConformal μ f q).re) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).re) q -
          dyConformal (fun r => (f r).im) q) := by
      funext q; exact dbarConformal_re μ f q
    have hdbar_im_fn : (fun q => (dbarConformal μ f q).im) =
        fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).im) q +
          dyConformal (fun r => (f r).re) q) := by
      funext q; exact dbarConformal_im μ f q
    have hre_lap : 4 * (dzConformal μ (dbarConformal μ f) p).re =
        conformalLaplacian μ (fun q => (f q).re) p := by
      rw [dzConformal_re, hdbar_re_fn, hdbar_im_fn]
      have hx : dxConformal (fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).re) q -
            dyConformal (fun r => (f r).im) q)) p =
          (1 / 2) * (μ⁻¹ * dxConformal (dxConformal (fun r => (f r).re)) p -
            dxConformal (dyConformal (fun r => (f r).im)) p) := by
        change directional (directions 0) _ p = _
        rw [directional_mul_real (directions 0) (differentiableAt_const _)
              (((differentiableAt_const _).fun_mul hrx).fun_sub hiy),
            directional_const,
            directional_sub_real (directions 0) ((differentiableAt_const _).fun_mul hrx) hiy,
            directional_mul_real (directions 0) (differentiableAt_const _) hrx,
            directional_const]
        unfold dxConformal; ring
      have hy : dyConformal (fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).im) q +
            dyConformal (fun r => (f r).re) q)) p =
          (1 / 2) * (μ⁻¹ * dyConformal (dxConformal (fun r => (f r).im)) p +
            dyConformal (dyConformal (fun r => (f r).re)) p) := by
        change directional (directions 1) _ p = _
        rw [directional_mul_real (directions 1) (differentiableAt_const _)
              (((differentiableAt_const _).fun_mul hix).fun_add hry),
            directional_const,
            directional_add_real (directions 1) ((differentiableAt_const _).fun_mul hix) hry,
            directional_mul_real (directions 1) (differentiableAt_const _) hix,
            directional_const]
        unfold dyConformal; ring
      have hcomm : dxConformal (dyConformal (fun r => (f r).im)) p =
          dyConformal (dxConformal (fun r => (f r).im)) p :=
        dir_comm2_ac hf_im2 (directions 0) (directions 1)
      rw [hx, hy, hcomm]
      unfold conformalLaplacian; ring
    have him_lap : 4 * (dzConformal μ (dbarConformal μ f) p).im =
        conformalLaplacian μ (fun q => (f q).im) p := by
      rw [dzConformal_im, hdbar_re_fn, hdbar_im_fn]
      have hx : dxConformal (fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).im) q +
            dyConformal (fun r => (f r).re) q)) p =
          (1 / 2) * (μ⁻¹ * dxConformal (dxConformal (fun r => (f r).im)) p +
            dxConformal (dyConformal (fun r => (f r).re)) p) := by
        change directional (directions 0) _ p = _
        rw [directional_mul_real (directions 0) (differentiableAt_const _)
              (((differentiableAt_const _).fun_mul hix).fun_add hry),
            directional_const,
            directional_add_real (directions 0) ((differentiableAt_const _).fun_mul hix) hry,
            directional_mul_real (directions 0) (differentiableAt_const _) hix,
            directional_const]
        unfold dxConformal; ring
      have hy : dyConformal (fun q => (1 / 2) * (μ⁻¹ * dxConformal (fun r => (f r).re) q -
            dyConformal (fun r => (f r).im) q)) p =
          (1 / 2) * (μ⁻¹ * dyConformal (dxConformal (fun r => (f r).re)) p -
            dyConformal (dyConformal (fun r => (f r).im)) p) := by
        change directional (directions 1) _ p = _
        rw [directional_mul_real (directions 1) (differentiableAt_const _)
              (((differentiableAt_const _).fun_mul hrx).fun_sub hiy),
            directional_const,
            directional_sub_real (directions 1) ((differentiableAt_const _).fun_mul hrx) hiy,
            directional_mul_real (directions 1) (differentiableAt_const _) hrx,
            directional_const]
        unfold dyConformal; ring
      have hcomm : dxConformal (dyConformal (fun r => (f r).re)) p =
          dyConformal (dxConformal (fun r => (f r).re)) p :=
        dir_comm2_ac hf_re2 (directions 0) (directions 1)
      rw [hx, hy, hcomm]
      unfold conformalLaplacian; ring
    have hre0 : conformalLaplacian μ (fun q => (f q).re) p = 0 := by
      rw [← hre_lap, hdzdbar_zero]; simp
    have him0 : conformalLaplacian μ (fun q => (f q).im) p = 0 := by
      rw [← him_lap, hdzdbar_zero]; simp
    exact ⟨h4zero, hre0, him0⟩
  have hf_re_zero : ∀ p ∈ D, (f p).re = 0 :=
    rect_dirichlet_harmonic_eq_zero (μ := μ) h₁ h₂
      (Complex.continuous_re.comp_continuousOn hfCont) hf2_re
      (fun p hp hb => by rw [hDir p hp hb]; rfl)
      (fun p hp => (hharm_ioo p hp).2.1)
  have hf_im_zero : ∀ p ∈ D, (f p).im = 0 :=
    rect_dirichlet_harmonic_eq_zero (μ := μ) h₁ h₂
      (Complex.continuous_im.comp_continuousOn hfCont) hf2_im
      (fun p hp hb => by rw [hDir p hp hb]; rfl)
      (fun p hp => (hharm_ioo p hp).2.2)
  have hf_zero : ∀ p ∈ D, f p = 0 := fun p hp =>
    Complex.ext (hf_re_zero p hp) (hf_im_zero p hp)
  refine ⟨hharm_ioo, hf_zero, ?_⟩
  intro p hp
  have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hev0 : f =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (hO_oo.mem_nhds hp) fun q hq =>
      hf_zero q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  have hdz_f0 : dzConformal μ f p = 0 := by
    have hre : (fun q => (f q).re) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := hev0.fun_comp Complex.re
    have him : (fun q => (f q).im) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := hev0.fun_comp Complex.im
    unfold dzConformal dxConformal dyConformal
    rw [directional_congr (directions 0) hre, directional_congr (directions 0) him,
        directional_congr (directions 1) hre, directional_congr (directions 1) him]
    simp [directional_const]
  have hdbar_f0 : dbarConformal μ f p = 0 := by
    have hre : (fun q => (f q).re) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := hev0.fun_comp Complex.re
    have him : (fun q => (f q).im) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := hev0.fun_comp Complex.im
    unfold dbarConformal dxConformal dyConformal
    rw [directional_congr (directions 0) hre, directional_congr (directions 0) him,
        directional_congr (directions 1) hre, directional_congr (directions 1) him]
    simp [directional_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdMp p hp, hf_zero p hpD, mul_zero]
  · rw [hdMm p hp, hf_zero p hpD, mul_zero]
  · rw [hdT₁ p hp, hdbar_f0, hf_zero p hpD, mul_zero, add_zero]
  · rw [hdT₂ p hp, hdz_f0, hf_zero p hpD, mul_zero, neg_zero, sub_zero]

/-! ### 7. Theorems 34–36 — Neck Supersolution Sum Laws, Cosmological Smarr & Capacitary Lapse Laws, Half-Strip Harmonic-Measure Ratio, and `(12, 5, 4, 1)` Four-Current Box & Boundary-Collar Coercivity -/

/-- **Theorem 34 — Double-Root Neck Linearized Eigenvalue Trichotomy, Half-Period Translation Sum Law,
and Short-Modulus Neumann Horizon Sum Law**:
1. For `u_p ∈ [0, 1)` (`u_p = a² / r_0²`), the Boyer–Lindquist double-root neck linearized Routhian
   eigenvalue coefficient `(u_p² + 6 u_p - 3) / (u_p + 3)` is strictly negative on the rotating
   Kerr–Nariai branch `0 ≤ u_p < 2 √3 - 3 = ultracoldNeckParam`, zero at `u_p = ultracoldNeckParam`,
   and strictly positive on the cold extremal `AdS₂` throat branch `ultracoldNeckParam < u_p < 1`.
2. *(Half-period translation sum law)*: For any `w₀ > 0`, `X₀ ∈ ℝ`, and `C²` slice function `f` on
   `[X₀, X₀ + π / w₀]`,
   `w₀ (f(X₀) + f(X₀ + π / w₀)) = ∫_{X₀}^{X₀ + π / w₀} (f''(X) + w₀² f(X)) sin(w₀(X - X₀)) dX`,
   forcing `f(X₀) + f(X₀ + π / w₀) ≤ 0` whenever `-f'' - w₀² f ≥ 0` on `[X₀, X₀ + π / w₀]`.
3. *(Short-modulus Neumann horizon sum law)*: For `0 < w₀`, `0 < ℓ`, `w₀ ℓ < π`, and any `C²` slice
   function `f` on `[0, ℓ]` with Neumann boundary values `f'(0) = f'(ℓ) = 0`,
   `w₀ sin(w₀ ℓ / 2) (f(0) + f(ℓ)) = ∫_0^ℓ (f''(X) + w₀² f(X)) cos(w₀(X - ℓ / 2)) dX`,
   forcing `f(0) + f(ℓ) ≤ 0` whenever `-f'' - w₀² f ≥ 0` on `[0, ℓ]`. -/
public theorem neck_supersolution_half_period_and_short_modulus_bounds :
    (∀ u_p ∈ Ico (0 : ℝ) 1,
      ((u_p ^ 2 + 6 * u_p - 3) / (u_p + 3) < 0 ↔ u_p < ultracoldNeckParam) ∧
      ((u_p ^ 2 + 6 * u_p - 3) / (u_p + 3) = 0 ↔ u_p = ultracoldNeckParam) ∧
      (0 < (u_p ^ 2 + 6 * u_p - 3) / (u_p + 3) ↔ ultracoldNeckParam < u_p)) ∧
    (∀ (w₀ X₀ : ℝ) (f f' f'' : ℝ → ℝ),
      0 < w₀ →
      ContinuousOn f (Icc X₀ (X₀ + Real.pi / w₀)) →
      ContinuousOn f' (Icc X₀ (X₀ + Real.pi / w₀)) →
      ContinuousOn f'' (Icc X₀ (X₀ + Real.pi / w₀)) →
      (∀ X ∈ Ioo X₀ (X₀ + Real.pi / w₀), HasDerivAt f (f' X) X ∧ HasDerivAt f' (f'' X) X) →
      (w₀ * (f X₀ + f (X₀ + Real.pi / w₀)) =
        ∫ X in X₀..(X₀ + Real.pi / w₀), (f'' X + w₀ ^ 2 * f X) * Real.sin (w₀ * (X - X₀))) ∧
      ((∀ X ∈ Icc X₀ (X₀ + Real.pi / w₀), f'' X + w₀ ^ 2 * f X ≤ 0) →
        f X₀ + f (X₀ + Real.pi / w₀) ≤ 0)) ∧
    (∀ (w₀ ℓ : ℝ) (f f' f'' : ℝ → ℝ),
      0 < w₀ → 0 < ℓ → w₀ * ℓ < Real.pi →
      ContinuousOn f (Icc 0 ℓ) →
      ContinuousOn f' (Icc 0 ℓ) →
      ContinuousOn f'' (Icc 0 ℓ) →
      (∀ X ∈ Ioo 0 ℓ, HasDerivAt f (f' X) X ∧ HasDerivAt f' (f'' X) X) →
      f' 0 = 0 → f' ℓ = 0 →
      (w₀ * Real.sin (w₀ * ℓ / 2) * (f 0 + f ℓ) =
        ∫ X in (0 : ℝ)..ℓ, (f'' X + w₀ ^ 2 * f X) * Real.cos (w₀ * (X - ℓ / 2))) ∧
      ((∀ X ∈ Icc 0 ℓ, f'' X + w₀ ^ 2 * f X ≤ 0) → f 0 + f ℓ ≤ 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u_p hu
    have hden : 0 < u_p + 3 := by linarith [hu.1]
    have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hfac : u_p ^ 2 + 6 * u_p - 3 =
        (u_p - ultracoldNeckParam) * (u_p + 3 + 2 * Real.sqrt 3) := by
      unfold ultracoldNeckParam
      nlinarith [hs3]
    have hpos2 : 0 < u_p + 3 + 2 * Real.sqrt 3 := by linarith [hu.1, hs3_pos]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_lt_iff₀ hden, zero_mul, hfac]
      constructor
      · intro hlt
        by_contra hge
        have : 0 ≤ (u_p - ultracoldNeckParam) * (u_p + 3 + 2 * Real.sqrt 3) :=
          mul_nonneg (by linarith) hpos2.le
        linarith
      · intro hlt
        exact mul_neg_of_neg_of_pos (by linarith) hpos2
    · rw [div_eq_zero_iff, hfac, mul_eq_zero]
      constructor
      · rintro ((h1 | h2) | h3) <;> linarith
      · intro heq; left; left; linarith
    · rw [lt_div_iff₀ hden, zero_mul, hfac]
      constructor
      · intro hgt
        by_contra hle
        have : (u_p - ultracoldNeckParam) * (u_p + 3 + 2 * Real.sqrt 3) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos2.le
        linarith
      · intro hgt
        exact mul_pos (by linarith) hpos2
  · intro w₀ X₀ f f' f'' hw₀ hfC hf'C hf''C hD
    let L := X₀ + Real.pi / w₀
    have hX₀L : X₀ ≤ L := by dsimp [L]; linarith [div_pos Real.pi_pos hw₀]
    let W : ℝ → ℝ := fun X =>
      f' X * Real.sin (w₀ * (X - X₀)) - w₀ * f X * Real.cos (w₀ * (X - X₀))
    let W' : ℝ → ℝ := fun X => (f'' X + w₀ ^ 2 * f X) * Real.sin (w₀ * (X - X₀))
    have hφ_c : Continuous (fun X : ℝ => w₀ * (X - X₀)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have hWC : ContinuousOn W (Icc X₀ L) :=
      (hf'C.mul (Real.continuous_sin.comp hφ_c).continuousOn).sub
        ((continuousOn_const.mul hfC).mul (Real.continuous_cos.comp hφ_c).continuousOn)
    have hW'C : ContinuousOn W' (Icc X₀ L) :=
      (hf''C.add (continuousOn_const.mul hfC)).mul (Real.continuous_sin.comp hφ_c).continuousOn
    have hWD : ∀ X ∈ Ioo X₀ L, HasDerivAt W (W' X) X := by
      intro X hX
      rcases hD X hX with ⟨hd1, hd2⟩
      have hφ : HasDerivAt (fun t : ℝ => w₀ * (t - X₀)) w₀ X := by
        simpa using ((hasDerivAt_id X).sub_const X₀).const_mul w₀
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (w₀ * (t - X₀)))
          (Real.cos (w₀ * (X - X₀)) * w₀) X := (Real.hasDerivAt_sin _).comp X hφ
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (w₀ * (t - X₀)))
          (-Real.sin (w₀ * (X - X₀)) * w₀) X := (Real.hasDerivAt_cos _).comp X hφ
      have h1 := hd2.mul hsin
      have h2 := (hd1.const_mul w₀).mul hcos
      convert h1.sub h2 using 1
      dsimp only [W']
      ring
    have hInt : IntervalIntegrable W' volume X₀ L :=
      hW'C.intervalIntegrable_of_Icc hX₀L
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX₀L hWC hWD hInt
    have hWL : W L - W X₀ = w₀ * (f X₀ + f L) := by
      dsimp only [W, L]
      have h1 : w₀ * (X₀ + Real.pi / w₀ - X₀) = Real.pi := by
        have : X₀ + Real.pi / w₀ - X₀ = Real.pi / w₀ := by ring
        rw [this, mul_div_cancel₀ _ hw₀.ne']
      have h0 : w₀ * (X₀ - X₀) = 0 := by ring
      rw [h1, h0, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
      ring
    have heq_int : w₀ * (f X₀ + f L) = ∫ X in X₀..L, W' X := by linarith [hFTC, hWL]
    refine ⟨heq_int, fun hSup => ?_⟩
    have hle0 : (∫ X in X₀..L, W' X) ≤ ∫ _X in X₀..L, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on hX₀L hInt intervalIntegrable_const fun X hX => ?_
      have hangle0 : 0 ≤ w₀ * (X - X₀) := mul_nonneg hw₀.le (by linarith [hX.1])
      have hangle1 : w₀ * (X - X₀) ≤ Real.pi := by
        have hsub : X - X₀ ≤ Real.pi / w₀ := by dsimp [L] at hX; linarith [hX.2]
        calc w₀ * (X - X₀) ≤ w₀ * (Real.pi / w₀) := mul_le_mul_of_nonneg_left hsub hw₀.le
          _ = Real.pi := mul_div_cancel₀ _ hw₀.ne'
      have hsin_nn : 0 ≤ Real.sin (w₀ * (X - X₀)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hangle0 hangle1
      exact mul_nonpos_of_nonpos_of_nonneg (hSup X hX) hsin_nn
    rw [intervalIntegral.integral_zero] at hle0
    have hprod_le : w₀ * (f X₀ + f L) ≤ 0 := by linarith [heq_int, hle0]
    nlinarith [hw₀, hprod_le]
  · intro w₀ ℓ f f' f'' hw₀ hℓ hw₀ℓ hfC hf'C hf''C hD hf'0 hf'ℓ
    let W₂ : ℝ → ℝ := fun X =>
      f' X * Real.cos (w₀ * (X - ℓ / 2)) + w₀ * f X * Real.sin (w₀ * (X - ℓ / 2))
    let W₂' : ℝ → ℝ := fun X => (f'' X + w₀ ^ 2 * f X) * Real.cos (w₀ * (X - ℓ / 2))
    have hφ_c : Continuous (fun X : ℝ => w₀ * (X - ℓ / 2)) :=
      continuous_const.mul (continuous_id.sub continuous_const)
    have hWC : ContinuousOn W₂ (Icc 0 ℓ) :=
      (hf'C.mul (Real.continuous_cos.comp hφ_c).continuousOn).add
        ((continuousOn_const.mul hfC).mul (Real.continuous_sin.comp hφ_c).continuousOn)
    have hW'C : ContinuousOn W₂' (Icc 0 ℓ) :=
      (hf''C.add (continuousOn_const.mul hfC)).mul (Real.continuous_cos.comp hφ_c).continuousOn
    have hWD : ∀ X ∈ Ioo 0 ℓ, HasDerivAt W₂ (W₂' X) X := by
      intro X hX
      rcases hD X hX with ⟨hd1, hd2⟩
      have hφ : HasDerivAt (fun t : ℝ => w₀ * (t - ℓ / 2)) w₀ X := by
        simpa using ((hasDerivAt_id X).sub_const (ℓ / 2)).const_mul w₀
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (w₀ * (t - ℓ / 2)))
          (Real.cos (w₀ * (X - ℓ / 2)) * w₀) X := (Real.hasDerivAt_sin _).comp X hφ
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (w₀ * (t - ℓ / 2)))
          (-Real.sin (w₀ * (X - ℓ / 2)) * w₀) X := (Real.hasDerivAt_cos _).comp X hφ
      have h1 := hd2.mul hcos
      have h2 := (hd1.const_mul w₀).mul hsin
      convert h1.add h2 using 1
      dsimp only [W₂']
      ring
    have hInt : IntervalIntegrable W₂' volume 0 ℓ :=
      hW'C.intervalIntegrable_of_Icc hℓ.le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le hWC hWD hInt
    have hWL : W₂ ℓ - W₂ 0 = w₀ * Real.sin (w₀ * ℓ / 2) * (f 0 + f ℓ) := by
      dsimp only [W₂]
      rw [hf'0, hf'ℓ]
      have h1 : w₀ * (ℓ - ℓ / 2) = w₀ * ℓ / 2 := by ring
      have h0 : w₀ * (0 - ℓ / 2) = -(w₀ * ℓ / 2) := by ring
      rw [h1, h0, Real.sin_neg]
      ring
    have heq_int : w₀ * Real.sin (w₀ * ℓ / 2) * (f 0 + f ℓ) = ∫ X in (0 : ℝ)..ℓ, W₂' X := by
      linarith [hFTC, hWL]
    refine ⟨heq_int, fun hSup => ?_⟩
    have hle0 : (∫ X in (0 : ℝ)..ℓ, W₂' X) ≤ ∫ _X in (0 : ℝ)..ℓ, (0 : ℝ) := by
      refine intervalIntegral.integral_mono_on hℓ.le hInt intervalIntegrable_const fun X hX => ?_
      have hcos_nn : 0 ≤ Real.cos (w₀ * (X - ℓ / 2)) := by
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · have hsub : -(ℓ / 2) ≤ X - ℓ / 2 := by linarith [hX.1]
          have hmul : w₀ * (-(ℓ / 2)) ≤ w₀ * (X - ℓ / 2) := mul_le_mul_of_nonneg_left hsub hw₀.le
          linarith
        · have hsub : X - ℓ / 2 ≤ ℓ / 2 := by linarith [hX.2]
          have hmul : w₀ * (X - ℓ / 2) ≤ w₀ * (ℓ / 2) := mul_le_mul_of_nonneg_left hsub hw₀.le
          linarith
      exact mul_nonpos_of_nonpos_of_nonneg (hSup X hX) hcos_nn
    rw [intervalIntegral.integral_zero] at hle0
    have hsin_pos : 0 < Real.sin (w₀ * ℓ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hcoef_pos : 0 < w₀ * Real.sin (w₀ * ℓ / 2) := mul_pos hw₀ hsin_pos
    have hprod_le : w₀ * Real.sin (w₀ * ℓ / 2) * (f 0 + f ℓ) ≤ 0 := by linarith [heq_int, hle0]
    exact nonpos_of_mul_nonpos_right hprod_le hcoef_pos

/-- **Theorem 35(1) — Exact All-Spin Cosmological Smarr Mass–Axis–Volume Laws on
`SmoothTwoHorizonConformalEinstein`**:
For every `SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam`, define the conformal-normalized
black hole Komar mass flux `m_b = μ⁻² ∫_0^π V(0, y) ∂_x U(0, y) dy`, cosmological Komar mass flux
`m_c = μ⁻² ∫_0^π V(π, y) (-∂_x U(π, y)) dy`, and `U`-weighted polar-axis proper length integral
`L_axis = ∫_0^π (U(x, 0) e^{a(x, 0)} + U(x, π) e^{a(x, π)}) dx`. Then:
1. `0 < m_b`, `0 < m_c`, and `0 < L_axis`;
2. `m_b + m_c + L_axis = ∫_{(0,π)²} 2 Λ e^{2a} U V` (exact rotation-error-free mass–axis–volume law);
3. `m_b + m_c + ∫_{(0,π)²} U |∇_μ Y|² / (2 V³) = ∫_{(0,π)²} Λ e^{2a} U V`;
4. `L_axis - (m_b + m_c) = ∫_{(0,π)²} U |∇_μ Y|² / V³ ≥ 0` (the `U`-weighted proper length of the
   two polar axes dominates the total Komar horizon mass with exact deficit equal to the
   frame-dragging energy). -/
public theorem smoothTwoHorizon_cosmological_smarr_and_axis_length_laws
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    let mb := μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)
    let mc := μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y))
    let Laxis := ∫ x in (0 : ℝ)..Real.pi,
      (U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi)))
    (0 < mb ∧ 0 < mc ∧ 0 < Laxis) ∧
    (mb + mc + Laxis =
      ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, 2 * Λ * Real.exp (2 * a p) * (U p * V p)) ∧
    (mb + mc +
        (∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi,
          U p * conformalDot μ Y Y p / (2 * (V p) ^ 3)) =
      ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, Λ * Real.exp (2 * a p) * (U p * V p)) ∧
    (Laxis - (mb + mc) =
      ∫ p in Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, U p * conformalDot μ Y Y p / (V p) ^ 3) ∧
    (mb + mc ≤ Laxis) := by
  rcases hS with ⟨hμ, _hΛ, Ω, u₀, v₀, _lam₀, jx₀, jy₀, hO, hSub,
    hu₀_c3, hv₀_c3, ha_c3, _hlam₀_c3, hjx_c1, hjy_c1, _hY_c3,
    hu₀_pos, hv₀_pos, hU_fac, hV_fac, _hlam_fac, hjx_fac, hjy_fac,
    _ha_nx, _ha_ny, _hv₀_nx, _hu₀_ny,
    heqV, heqU, _heqY, _heqA, _hvirS, _hvirI, _hCoul, hAxis2pi⟩
  let D := orbitRect 0 Real.pi 0 Real.pi
  let D_oo := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hsin1_c3 : ContDiffOn ℝ 3 (fun q : OrbitPlane => Real.sin q.1) Ω :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hsin2_c3 : ContDiffOn ℝ 3 (fun q : OrbitPlane => Real.sin q.2) Ω :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  have hU_c3 : ContDiffOn ℝ 3 U Ω :=
    (hsin1_c3.mul hu₀_c3).congr fun q hq => hU_fac q hq
  have hV_c3 : ContDiffOn ℝ 3 V Ω :=
    (hsin2_c3.mul hv₀_c3).congr fun q hq => hV_fac q hq
  have hρ_c3 : ContDiffOn ℝ 3 (fun q => U q * V q) Ω := hU_c3.mul hV_c3
  have hU_dx_eq : ∀ q ∈ Ω,
      dxConformal U q = Real.cos q.1 * u₀ q + Real.sin q.1 * dxConformal u₀ q := by
    intro q hq
    have hev : U =ᶠ[𝓝 q] fun r => Real.sin r.1 * u₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hq) hU_fac
    have hs_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.1) q :=
      (hsin1_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hu_d : DifferentiableAt ℝ u₀ q :=
      (hu₀_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    change directional (directions 0) U q = _
    rw [directional_congr (directions 0) hev, directional_mul_real (directions 0) hs_d hu_d]
    change dxConformal (fun r : OrbitPlane => Real.sin r.1) q * u₀ q +
      Real.sin q.1 * dxConformal u₀ q = _
    rw [dir_sin_fst_dx]
  have hV_dy_eq : ∀ q ∈ Ω,
      dyConformal V q = Real.cos q.2 * v₀ q + Real.sin q.2 * dyConformal v₀ q := by
    intro q hq
    have hev : V =ᶠ[𝓝 q] fun r => Real.sin r.2 * v₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hq) hV_fac
    have hs_d : DifferentiableAt ℝ (fun r : OrbitPlane => Real.sin r.2) q :=
      (hsin2_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hv_d : DifferentiableAt ℝ v₀ q :=
      (hv₀_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    change directional (directions 1) V q = _
    rw [directional_congr (directions 1) hev, directional_mul_real (directions 1) hs_d hv_d]
    change dyConformal (fun r : OrbitPlane => Real.sin r.2) q * v₀ q +
      Real.sin q.2 * dyConformal v₀ q = _
    rw [dir_sin_snd_dy]
  -- Positivity of `mb`, `mc`, `Laxis`:
  have hμ2_pos : 0 < μ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hμ)
  have hU_dx_cont : ContinuousOn (dxConformal U) Ω :=
    (contDiffOn_dxConformal (k := 2) hO hU_c3).continuousOn
  have hV_cont : ContinuousOn V Ω := hV_c3.continuousOn
  have hU_cont : ContinuousOn U Ω := hU_c3.continuousOn
  have ha_cont : ContinuousOn a Ω := ha_c3.continuousOn
  have hhalf_mem : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmb_pos : 0 < μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y) := by
    refine mul_pos hμ2_pos (intervalIntegral.integral_pos Real.pi_pos ?_ ?_ ⟨Real.pi / 2, hhalf_mem, ?_⟩)
    · exact ((hV_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩)).mul
        (hU_dx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩)))
    · intro y hy
      have hyI : y ∈ Icc (0 : ℝ) Real.pi := ⟨hy.1.le, hy.2⟩
      have h0Ω : ((0, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨le_refl 0, hpi_le⟩, hyI⟩
      rw [hV_fac (0, y) h0Ω, hU_dx_eq (0, y) h0Ω]
      simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
      exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hyI.1 hyI.2)
        (hv₀_pos (0, y) ⟨⟨le_refl 0, hpi_le⟩, hyI⟩).le)
        (hu₀_pos (0, y) ⟨⟨le_refl 0, hpi_le⟩, hyI⟩).le
    · have h0Ω : ((0, Real.pi / 2) : OrbitPlane) ∈ Ω := hSub ⟨⟨le_refl 0, hpi_le⟩, hhalf_mem⟩
      rw [hV_fac (0, Real.pi / 2) h0Ω, hU_dx_eq (0, Real.pi / 2) h0Ω]
      simp only [Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
      exact mul_pos (hv₀_pos (0, Real.pi / 2) ⟨⟨le_refl 0, hpi_le⟩, hhalf_mem⟩)
        (hu₀_pos (0, Real.pi / 2) ⟨⟨le_refl 0, hpi_le⟩, hhalf_mem⟩)
  have hmc_pos : 0 < μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi,
      V (Real.pi, y) * (-dxConformal U (Real.pi, y)) := by
    refine mul_pos hμ2_pos (intervalIntegral.integral_pos Real.pi_pos ?_ ?_ ⟨Real.pi / 2, hhalf_mem, ?_⟩)
    · exact ((hV_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩)).mul
        (hU_dx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩)).neg)
    · intro y hy
      have hyI : y ∈ Icc (0 : ℝ) Real.pi := ⟨hy.1.le, hy.2⟩
      have hπΩ : ((Real.pi, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨hpi_le, le_refl _⟩, hyI⟩
      rw [hV_fac (Real.pi, y) hπΩ, hU_dx_eq (Real.pi, y) hπΩ]
      simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, add_zero, neg_neg]
      exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hyI.1 hyI.2)
        (hv₀_pos (Real.pi, y) ⟨⟨hpi_le, le_refl _⟩, hyI⟩).le)
        (hu₀_pos (Real.pi, y) ⟨⟨hpi_le, le_refl _⟩, hyI⟩).le
    · have hπΩ : ((Real.pi, Real.pi / 2) : OrbitPlane) ∈ Ω :=
        hSub ⟨⟨hpi_le, le_refl _⟩, hhalf_mem⟩
      rw [hV_fac (Real.pi, Real.pi / 2) hπΩ, hU_dx_eq (Real.pi, Real.pi / 2) hπΩ]
      simp only [Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, one_mul, neg_one_mul,
        zero_mul, add_zero, neg_neg]
      exact mul_pos (hv₀_pos (Real.pi, Real.pi / 2) ⟨⟨hpi_le, le_refl _⟩, hhalf_mem⟩)
        (hu₀_pos (Real.pi, Real.pi / 2) ⟨⟨hpi_le, le_refl _⟩, hhalf_mem⟩)
  have hLaxis_pos : 0 < ∫ x in (0 : ℝ)..Real.pi,
      (U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi))) := by
    refine intervalIntegral.integral_pos Real.pi_pos ?_ ?_ ⟨Real.pi / 2, hhalf_mem, ?_⟩
    · have hc0 := (hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => hSub ⟨hx, ⟨le_refl 0, hpi_le⟩⟩)).mul
        (Real.continuous_exp.comp_continuousOn
          (ha_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx => hSub ⟨hx, ⟨le_refl 0, hpi_le⟩⟩)))
      have hcπ := (hU_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => hSub ⟨hx, ⟨hpi_le, le_refl _⟩⟩)).mul
        (Real.continuous_exp.comp_continuousOn
          (ha_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun x hx => hSub ⟨hx, ⟨hpi_le, le_refl _⟩⟩)))
      exact hc0.add hcπ
    · intro x hx
      have hxI : x ∈ Icc (0 : ℝ) Real.pi := ⟨hx.1.le, hx.2⟩
      have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω := hSub ⟨hxI, ⟨le_refl 0, hpi_le⟩⟩
      have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω := hSub ⟨hxI, ⟨hpi_le, le_refl _⟩⟩
      rw [hU_fac (x, 0) h0Ω, hU_fac (x, Real.pi) hπΩ]
      have hsx := Real.sin_nonneg_of_nonneg_of_le_pi hxI.1 hxI.2
      exact add_nonneg
        (mul_nonneg (mul_nonneg hsx (hu₀_pos (x, 0) ⟨hxI, ⟨le_refl 0, hpi_le⟩⟩).le) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg hsx (hu₀_pos (x, Real.pi) ⟨hxI, ⟨hpi_le, le_refl _⟩⟩).le) (Real.exp_pos _).le)
    · have h0Ω : ((Real.pi / 2, 0) : OrbitPlane) ∈ Ω := hSub ⟨hhalf_mem, ⟨le_refl 0, hpi_le⟩⟩
      have hπΩ : ((Real.pi / 2, Real.pi) : OrbitPlane) ∈ Ω := hSub ⟨hhalf_mem, ⟨hpi_le, le_refl _⟩⟩
      rw [hU_fac (Real.pi / 2, 0) h0Ω, hU_fac (Real.pi / 2, Real.pi) hπΩ]
      simp only [Real.sin_pi_div_two, one_mul]
      exact add_pos
        (mul_pos (hu₀_pos (Real.pi / 2, 0) ⟨hhalf_mem, ⟨le_refl 0, hpi_le⟩⟩) (Real.exp_pos _))
        (mul_pos (hu₀_pos (Real.pi / 2, Real.pi) ⟨hhalf_mem, ⟨hpi_le, le_refl _⟩⟩) (Real.exp_pos _))
  -- Identity 1: `-conformalLaplacian μ (U * V) = 2 Λ e^{2a} U V` integrated over `D`:
  let Rx : OrbitPlane → ℝ := fun q => μ⁻¹ ^ 2 * dxConformal (fun r => U r * V r) q
  let Ry : OrbitPlane → ℝ := fun q => dyConformal (fun r => U r * V r) q
  let S_vol : OrbitPlane → ℝ := fun q => Λ * Real.exp (2 * a q) * (U q * V q)
  have hRx_c1 : ContDiffOn ℝ 1 Rx Ω :=
    contDiffOn_const.mul ((contDiffOn_dxConformal (k := 2) hO hρ_c3).of_le (by norm_num))
  have hRy_c1 : ContDiffOn ℝ 1 Ry Ω :=
    (contDiffOn_dyConformal (k := 2) hO hρ_c3).of_le (by norm_num)
  have hS_vol_cont : ContinuousOn S_vol D :=
    ((continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (ha_cont.mono hSub)))).mul
      ((hU_cont.mono hSub).mul (hV_cont.mono hSub)))
  have hdiv_R_cont : ContinuousOn (fun q => dxConformal Rx q + dyConformal Ry q) D :=
    ((contDiffOn_dxConformal (k := 0) hO hRx_c1).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hRy_c1).continuousOn).mono hSub
  have hdiv_R_ioo : ∀ p ∈ D_oo, dxConformal Rx p + dyConformal Ry p = -(2 * S_vol p) := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hUp : 0 < U p := by
      rw [hU_fac p hpΩ]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (hu₀_pos p hpD)
    have hVp : 0 < V p := by
      rw [hV_fac p hpΩ]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hU2 : ContDiffAt ℝ 2 U p := (hU_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num)
    have hV2 : ContDiffAt ℝ 2 V p := (hV_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num)
    have hae := conformal_areaEigen_of_eqV_eqU μ Λ (a := a) (Y := Y) hU2 hV2 hUp.ne' hVp.ne'
    have hRx_dx : dxConformal Rx p = μ⁻¹ ^ 2 * dxConformal (dxConformal (fun r => U r * V r)) p := by
      have hd : DifferentiableAt ℝ (dxConformal (fun r => U r * V r)) p :=
        ((contDiffOn_dxConformal (k := 2) hO hρ_c3).contDiffAt
          (hO.mem_nhds hpΩ)).differentiableAt (by decide)
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hd, directional_const]
      unfold dxConformal; ring
    rw [hRx_dx]
    dsimp only [Ry, S_vol]
    have hlap : μ⁻¹ ^ 2 * dxConformal (dxConformal (fun r => U r * V r)) p +
        dyConformal (dyConformal (fun r => U r * V r)) p =
        conformalLaplacian μ (fun r => U r * V r) p := rfl
    rw [hlap]
    rw [heqV p hp, heqU p hp, mul_zero, mul_zero, add_zero] at hae
    have hmul2 : 2 * Λ * Real.exp (2 * a p) * (U p * V p) =
        2 * (Λ * Real.exp (2 * a p) * (U p * V p)) := by ring
    linarith
  have hdiv_R_D : ∀ p ∈ D, dxConformal Rx p + dyConformal Ry p = -(2 * S_vol p) :=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos hdiv_R_cont
      (continuousOn_const.mul hS_vol_cont).neg hdiv_R_ioo
  have hρ_dx_eq : ∀ q ∈ Ω,
      dxConformal (fun r => U r * V r) q = dxConformal U q * V q + U q * dxConformal V q := by
    intro q hq
    have hUd := (hU_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hVd := (hV_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    exact directional_mul_real (directions 0) hUd hVd
  have hρ_dy_eq : ∀ q ∈ Ω,
      dyConformal (fun r => U r * V r) q = dyConformal U q * V q + U q * dyConformal V q := by
    intro q hq
    have hUd := (hU_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    have hVd := (hV_c3.contDiffAt (hO.mem_nhds hq)).differentiableAt (by decide)
    exact directional_mul_real (directions 1) hUd hVd
  have hRx_bnd : ∀ y ∈ Icc (0 : ℝ) Real.pi,
      Rx (Real.pi, y) - Rx (0, y) =
        -(μ⁻¹ ^ 2 * (V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
          μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y))) := by
    intro y hy
    have h0Ω : ((0, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩
    have hπΩ : ((Real.pi, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩
    dsimp only [Rx]
    rw [hρ_dx_eq (Real.pi, y) hπΩ, hρ_dx_eq (0, y) h0Ω,
        hU_fac (Real.pi, y) hπΩ, hU_fac (0, y) h0Ω]
    simp only [Real.sin_pi, Real.sin_zero, zero_mul, add_zero]
    ring
  have hRy_bnd : ∀ x ∈ Icc (0 : ℝ) Real.pi,
      Ry (x, Real.pi) - Ry (x, 0) =
        -(U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi))) := by
    intro x hx
    have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨le_refl 0, hpi_le⟩⟩
    have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨hpi_le, le_refl _⟩⟩
    dsimp only [Ry]
    rw [hρ_dy_eq (x, Real.pi) hπΩ, hρ_dy_eq (x, 0) h0Ω,
        hV_fac (x, Real.pi) hπΩ, hV_fac (x, 0) h0Ω,
        hV_dy_eq (x, Real.pi) hπΩ, hV_dy_eq (x, 0) h0Ω]
    simp only [Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero,
      zero_mul, add_zero, one_mul, neg_one_mul]
    rw [(hAxis2pi x hx).1, (hAxis2pi x hx).2]
    ring
  have hi_Rx : IntegrableOn (dxConformal Rx) D volume :=
    ((contDiffOn_dxConformal (k := 0) hO hRx_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_Ry : IntegrableOn (dyConformal Ry) D volume :=
    ((contDiffOn_dyConformal (k := 0) hO hRy_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_vol : IntegrableOn S_vol D volume :=
    hS_vol_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hint_R_lhs :
      (∫ p in D, (dxConformal Rx p + dyConformal Ry p)) =
        -((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) +
          (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
          (∫ x in (0 : ℝ)..Real.pi,
            (U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi))))) := by
    rw [integral_add hi_Rx hi_Ry,
        rect_integral_dxConformal_eq_boundary hpi_le hpi_le hO hSub hRx_c1,
        rect_integral_dyConformal_eq_boundary hpi_le hpi_le hO hSub hRy_c1]
    have hIx : (∫ y in (0 : ℝ)..Real.pi, (Rx (Real.pi, y) - Rx (0, y))) =
        -((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
          (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y))) := by
      have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi,
          Rx (Real.pi, y) - Rx (0, y) =
            -(μ⁻¹ ^ 2 * (V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
              μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y))) := by
        intro y hy; rw [uIcc_of_le hpi_le] at hy; exact hRx_bnd y hy
      have hi1 : IntervalIntegrable
          (fun y => μ⁻¹ ^ 2 * (V (Real.pi, y) * (-dxConformal U (Real.pi, y)))) volume 0 Real.pi :=
        (continuousOn_const.mul
          ((hV_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩)).mul
          (hU_dx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩)).neg)).intervalIntegrable_of_Icc hpi_le
      have hi2 : IntervalIntegrable
          (fun y => μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y))) volume 0 Real.pi :=
        (continuousOn_const.mul
          ((hV_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩)).mul
          (hU_dx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩)))).intervalIntegrable_of_Icc hpi_le
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hIy : (∫ x in (0 : ℝ)..Real.pi, (Ry (x, Real.pi) - Ry (x, 0))) =
        -(∫ x in (0 : ℝ)..Real.pi,
            (U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi)))) := by
      have hc : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
          Ry (x, Real.pi) - Ry (x, 0) =
            -(U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi))) := by
        intro x hx; rw [uIcc_of_le hpi_le] at hx; exact hRy_bnd x hx
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg]
    linarith
  have hint_R_rhs :
      (∫ p in D, (dxConformal Rx p + dyConformal Ry p)) =
        -(∫ p in D_oo, 2 * Λ * Real.exp (2 * a p) * (U p * V p)) := by
    rw [setIntegral_congr_fun (orbitRect_measurableSet 0 Real.pi 0 Real.pi) hdiv_R_D,
        integral_neg, ← setIntegral_Ioo_prod_eq_orbitRect]
    congr 1
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p _ => ?_
    dsimp only [S_vol]; ring
  have hId1 :
      (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) +
        (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
        (∫ x in (0 : ℝ)..Real.pi,
          (U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi)))) =
      ∫ p in D_oo, 2 * Λ * Real.exp (2 * a p) * (U p * V p) := by
    linarith
  -- Identity 2: `-conformalDiv μ V U = Λ e^{2a} U V - U |∇_μ Y|² / (2 V³)` integrated over `D`:
  let Hx : OrbitPlane → ℝ := fun q => μ⁻¹ ^ 2 * (V q * dxConformal U q)
  let Hy : OrbitPlane → ℝ := fun q => V q * dyConformal U q
  let S_spin : OrbitPlane → ℝ := fun q =>
    (1 / 2) * U q * V q *
      (μ⁻¹ ^ 2 * (Real.sin q.1 * Real.sin q.2 * jx₀ q) ^ 2 + (Real.sin q.2 * jy₀ q) ^ 2)
  have hHx_c1 : ContDiffOn ℝ 1 Hx Ω :=
    contDiffOn_const.mul ((hV_c3.of_le (by norm_num)).mul
      ((contDiffOn_dxConformal (k := 2) hO hU_c3).of_le (by norm_num)))
  have hHy_c1 : ContDiffOn ℝ 1 Hy Ω :=
    (hV_c3.of_le (by norm_num)).mul
      ((contDiffOn_dyConformal (k := 2) hO hU_c3).of_le (by norm_num))
  have hS_spin_cont : ContinuousOn S_spin D := by
    have hs1 : ContinuousOn (fun q : OrbitPlane => Real.sin q.1) D :=
      (Real.continuous_sin.comp continuous_fst).continuousOn
    have hs2 : ContinuousOn (fun q : OrbitPlane => Real.sin q.2) D :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    exact (((continuousOn_const.mul (hU_cont.mono hSub)).mul (hV_cont.mono hSub)).mul
      ((continuousOn_const.mul (((hs1.mul hs2).mul (hjx_c1.continuousOn.mono hSub)).pow 2)).add
        ((hs2.mul (hjy_c1.continuousOn.mono hSub)).pow 2)))
  have hdiv_H_cont : ContinuousOn (fun q => dxConformal Hx q + dyConformal Hy q) D :=
    ((contDiffOn_dxConformal (k := 0) hO hHx_c1).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hHy_c1).continuousOn).mono hSub
  have hdiv_V_U_id : ∀ p ∈ D_oo,
      conformalDiv μ V U p =
        V p * conformalEqU μ Λ U V a Y p - S_vol p + S_spin p := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hVp : 0 < V p := by
      rw [hV_fac p hpΩ]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hVd : DifferentiableAt ℝ V p :=
      (hV_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hU2 : ContDiffAt ℝ 2 U p :=
      (hU_c3.contDiffAt (hO.mem_nhds hpΩ)).of_le (by norm_num)
    have hUx_d : DifferentiableAt ℝ (dxConformal U) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hU2).differentiableAt (by decide)
    have hUy_d : DifferentiableAt ℝ (dyConformal U) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hU2).differentiableAt (by decide)
    have hdiv_exp : conformalDiv μ V U p =
        V p * conformalLaplacian μ U p + conformalDot μ U V p := by
      unfold conformalDiv conformalLaplacian conformalDot
      have hx : dxConformal (fun q => V q * dxConformal U q) p =
          dxConformal V p * dxConformal U p + V p * dxConformal (dxConformal U) p :=
        directional_mul_real (directions 0) hVd hUx_d
      have hy : dyConformal (fun q => V q * dyConformal U q) p =
          dyConformal V p * dyConformal U p + V p * dyConformal (dyConformal U) p :=
        directional_mul_real (directions 1) hVd hUy_d
      rw [hx, hy]; ring
    have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp) |>.trans (mul_comm _ _)
    have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp) |>.trans (mul_comm _ _)
    have hj_id : U p * conformalDot μ Y Y p / (2 * (V p) ^ 3) = S_spin p := by
      dsimp only [S_spin]
      unfold conformalDot
      rw [hxY, hyY]
      have hVne := hVp.ne'
      field_simp [hVne]
    rw [hdiv_exp, ← hj_id]
    unfold conformalEqU
    dsimp only [S_vol]
    have hVne := hVp.ne'
    field_simp [hVne]; ring
  have hdiv_H_ioo : ∀ p ∈ D_oo,
      dxConformal Hx p + dyConformal Hy p = -(S_vol p - S_spin p) := by
    intro p hp
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpΩ : p ∈ Ω := hSub hpD
    have hHx_dx : dxConformal Hx p = μ⁻¹ ^ 2 * dxConformal (fun q => V q * dxConformal U q) p := by
      have hd : DifferentiableAt ℝ (fun q => V q * dxConformal U q) p :=
        ((hV_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)).fun_mul
          (((contDiffOn_dxConformal (k := 2) hO hU_c3).contDiffAt
            (hO.mem_nhds hpΩ)).differentiableAt (by decide))
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _) hd, directional_const]
      unfold dxConformal; ring
    rw [hHx_dx]
    have hcdiv : μ⁻¹ ^ 2 * dxConformal (fun q => V q * dxConformal U q) p + dyConformal Hy p =
        conformalDiv μ V U p := rfl
    rw [hcdiv, hdiv_V_U_id p hp, heqU p hp, mul_zero]
    ring
  have hdiv_H_D : ∀ p ∈ D, dxConformal Hx p + dyConformal Hy p = -(S_vol p - S_spin p) :=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos hdiv_H_cont
      (hS_vol_cont.sub hS_spin_cont).neg hdiv_H_ioo
  have hHx_bnd : ∀ y ∈ Icc (0 : ℝ) Real.pi,
      Hx (Real.pi, y) - Hx (0, y) =
        -(μ⁻¹ ^ 2 * (V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
          μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y))) := by
    intro _ _; dsimp only [Hx]; ring
  have hHy_bnd : ∀ x ∈ Icc (0 : ℝ) Real.pi, Hy (x, Real.pi) - Hy (x, 0) = 0 := by
    intro x hx
    have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨le_refl 0, hpi_le⟩⟩
    have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω := hSub ⟨hx, ⟨hpi_le, le_refl _⟩⟩
    dsimp only [Hy]
    rw [hV_fac (x, Real.pi) hπΩ, hV_fac (x, 0) h0Ω]
    simp
  have hi_Hx : IntegrableOn (dxConformal Hx) D volume :=
    ((contDiffOn_dxConformal (k := 0) hO hHx_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_Hy : IntegrableOn (dyConformal Hy) D volume :=
    ((contDiffOn_dyConformal (k := 0) hO hHy_c1).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hi_spin : IntegrableOn S_spin D volume :=
    hS_spin_cont.integrableOn_compact (orbitRect_isCompact 0 Real.pi 0 Real.pi)
  have hint_H_lhs :
      (∫ p in D, (dxConformal Hx p + dyConformal Hy p)) =
        -((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) +
          (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y)))) := by
    rw [integral_add hi_Hx hi_Hy,
        rect_integral_dxConformal_eq_boundary hpi_le hpi_le hO hSub hHx_c1,
        rect_integral_dyConformal_eq_boundary hpi_le hpi_le hO hSub hHy_c1]
    have hIx : (∫ y in (0 : ℝ)..Real.pi, (Hx (Real.pi, y) - Hx (0, y))) =
        -((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
          (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y))) := by
      have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi,
          Hx (Real.pi, y) - Hx (0, y) =
            -(μ⁻¹ ^ 2 * (V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
              μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y))) := by
        intro y hy; rw [uIcc_of_le hpi_le] at hy; exact hHx_bnd y hy
      have hi1 : IntervalIntegrable
          (fun y => μ⁻¹ ^ 2 * (V (Real.pi, y) * (-dxConformal U (Real.pi, y)))) volume 0 Real.pi :=
        (continuousOn_const.mul
          ((hV_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩)).mul
          (hU_dx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨hpi_le, le_refl _⟩, hy⟩)).neg)).intervalIntegrable_of_Icc hpi_le
      have hi2 : IntervalIntegrable
          (fun y => μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y))) volume 0 Real.pi :=
        (continuousOn_const.mul
          ((hV_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩)).mul
          (hU_dx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun y hy => hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩)))).intervalIntegrable_of_Icc hpi_le
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
          intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hIy : (∫ x in (0 : ℝ)..Real.pi, (Hy (x, Real.pi) - Hy (x, 0))) = 0 := by
      have hc : ∀ x ∈ uIcc (0 : ℝ) Real.pi, Hy (x, Real.pi) - Hy (x, 0) = 0 := by
        intro x hx; rw [uIcc_of_le hpi_le] at hx; exact hHy_bnd x hx
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    linarith
  have hint_H_rhs :
      (∫ p in D, (dxConformal Hx p + dyConformal Hy p)) =
        -((∫ p in D, S_vol p) - (∫ p in D, S_spin p)) := by
    rw [setIntegral_congr_fun (orbitRect_measurableSet 0 Real.pi 0 Real.pi) hdiv_H_D,
        integral_neg, integral_sub hi_vol hi_spin]
  have hspin_ioo :
      (∫ p in D, S_spin p) =
        ∫ p in D_oo, U p * conformalDot μ Y Y p / (2 * (V p) ^ 3) := by
    rw [← setIntegral_Ioo_prod_eq_orbitRect]
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hVp : 0 < V p := by
      rw [hV_fac p (hSub hpD)]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp) |>.trans (mul_comm _ _)
    have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp) |>.trans (mul_comm _ _)
    dsimp only [S_spin]
    unfold conformalDot
    rw [hxY, hyY]
    have hVne := hVp.ne'
    field_simp [hVne]
  have hspin2_ioo :
      2 * (∫ p in D, S_spin p) =
        ∫ p in D_oo, U p * conformalDot μ Y Y p / (V p) ^ 3 := by
    rw [← integral_const_mul, ← setIntegral_Ioo_prod_eq_orbitRect]
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
    have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hVp : 0 < V p := by
      rw [hV_fac p (hSub hpD)]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p hpD)
    have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp) |>.trans (mul_comm _ _)
    have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp) |>.trans (mul_comm _ _)
    dsimp only [S_spin]
    unfold conformalDot
    rw [hxY, hyY]
    have hVne := hVp.ne'
    field_simp [hVne]
  have hvol_ioo :
      (∫ p in D, S_vol p) = ∫ p in D_oo, Λ * Real.exp (2 * a p) * (U p * V p) := by
    rw [← setIntegral_Ioo_prod_eq_orbitRect]
  have hvol2_ioo :
      2 * (∫ p in D, S_vol p) = ∫ p in D_oo, 2 * Λ * Real.exp (2 * a p) * (U p * V p) := by
    rw [← integral_const_mul, ← setIntegral_Ioo_prod_eq_orbitRect]
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p _ => ?_
    dsimp only [S_vol]; ring
  have hId2 :
      (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) +
        (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y))) +
        (∫ p in D_oo, U p * conformalDot μ Y Y p / (2 * (V p) ^ 3)) =
      ∫ p in D_oo, Λ * Real.exp (2 * a p) * (U p * V p) := by
    rw [← hspin_ioo, ← hvol_ioo]
    linarith [hint_H_lhs, hint_H_rhs]
  have hId3 :
      (∫ x in (0 : ℝ)..Real.pi,
          (U (x, 0) * Real.exp (a (x, 0)) + U (x, Real.pi) * Real.exp (a (x, Real.pi)))) -
        ((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) +
          (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (Real.pi, y) * (-dxConformal U (Real.pi, y)))) =
      ∫ p in D_oo, U p * conformalDot μ Y Y p / (V p) ^ 3 := by
    rw [← hspin2_ioo]
    linarith [hId1, hvol2_ioo, hint_H_lhs, hint_H_rhs]
  have hspin_nn : 0 ≤ ∫ p in D, S_spin p := by
    refine setIntegral_nonneg (orbitRect_measurableSet 0 Real.pi 0 Real.pi) fun p hp => ?_
    dsimp only [S_spin]
    have hUp_nn : 0 ≤ U p := by
      rw [hU_fac p (hSub hp)]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2) (hu₀_pos p hp).le
    have hVp_nn : 0 ≤ V p := by
      rw [hV_fac p (hSub hp)]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2) (hv₀_pos p hp).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hUp_nn) hVp_nn)
      (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  refine ⟨⟨hmb_pos, hmc_pos, hLaxis_pos⟩, hId1, hId2, hId3, ?_⟩
  linarith [hId3, hspin2_ioo, hspin_nn]

/-- **Theorem 35(2) — `a`-Canceling 3D Spatial Lapse Green Capacitary Collar Identity and
Dirichlet 1D Cutoff Flux Bound**:
On any collar `[0, xs] × [0, π]` (`0 < xs ≤ π`) of a `SmoothTwoHorizonConformalEinstein`
exterior and any `C²` test potential `η` on a neighborhood of `[0, xs] × [0, π]` with
`η(0, y) = 1` and `η(xs, y) = 0`:
1. *(Exact `a`-independent Green capacitary identity)*:
   `μ⁻² ∫_0^π V(0, y) ∂_x U(0, y) dy =
     ∫_{(0, xs)×(0, π)} η (Λ e^{2a} U V - U |∇_μ Y|² / (2 V³)) +
     ∫_{(0, xs)×(0, π)} U div_μ(V ∇η) +
     μ⁻² ∫_0^π U(xs, y) V(xs, y) (-∂_x η(xs, y)) dy`;
2. *(`V`-harmonic capacitary collar bound & Dirichlet 1D cutoff comparison)*:
   When `0 ≤ η ≤ 1` on `[0, xs] × [0, π]`, `div_μ(V ∇η) = 0` on `(0, xs) × (0, π)`,
   `U(xs, y) ≤ Umax` on `[0, π]`, and `χ ∈ C¹(ℝ)` satisfies `χ(0) = 1` and `χ(xs) = 0`,
   the capacitary flux `μ⁻² ∫_0^π V(xs, y) (-∂_x η(xs, y)) dy` equals the Dirichlet energy
   `∫_{(0, xs)×(0, π)} V |∇_μ η|²`, is bounded above by the 1D cutoff energy
   `μ⁻² ∫_0^{xs} (χ'(x))² (∫_0^π V(x, y) dy) dx`, and yields the `a`-free collar flux bound
   `μ⁻² ∫_0^π V(0, y) ∂_x U(0, y) dy ≤
     ∫_{(0, xs)×(0, π)} Λ e^{2a} U V +
     Umax · (μ⁻² ∫_0^{xs} (χ'(x))² (∫_0^π V(x, y) dy) dx)`. -/
public theorem spatial_lapse_capacitary_flux_and_resistance_bound
    {μ Λ xs : ℝ} {U V a Y lam η : OrbitPlane → ℝ} {Ωη : Set OrbitPlane}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam)
    (hx_pos : 0 < xs) (hx_le : xs ≤ Real.pi)
    (hOη : IsOpen Ωη) (hSubη : orbitRect 0 xs 0 Real.pi ⊆ Ωη)
    (hη_c2 : ContDiffOn ℝ 2 η Ωη)
    (hη_bnd : ∀ y ∈ Icc (0 : ℝ) Real.pi, η (0, y) = 1 ∧ η (xs, y) = 0) :
    ((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) =
      (∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi,
        η p * (Λ * Real.exp (2 * a p) * (U p * V p) -
          U p * conformalDot μ Y Y p / (2 * (V p) ^ 3))) +
      (∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, U p * conformalDiv μ V η p) +
      (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi,
        U (xs, y) * V (xs, y) * (-dxConformal η (xs, y)))) ∧
    (∀ (Umax : ℝ) (χ : ℝ → ℝ),
      (∀ p ∈ orbitRect 0 xs 0 Real.pi, 0 ≤ η p ∧ η p ≤ 1) →
      (∀ p ∈ Ioo 0 xs ×ˢ Ioo 0 Real.pi, conformalDiv μ V η p = 0) →
      (∀ y ∈ Icc (0 : ℝ) Real.pi, U (xs, y) ≤ Umax) →
      ContDiff ℝ 1 χ → χ 0 = 1 → χ xs = 0 →
      (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (xs, y) * (-dxConformal η (xs, y)) =
        ∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, V p * conformalDot μ η η p) ∧
      ((∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, V p * conformalDot μ η η p) ≤
        μ⁻¹ ^ 2 * ∫ x in (0 : ℝ)..xs,
          (deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y))) ∧
      ((μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) ≤
        (∫ p in Ioo 0 xs ×ˢ Ioo 0 Real.pi, Λ * Real.exp (2 * a p) * (U p * V p)) +
          Umax * (μ⁻¹ ^ 2 * ∫ x in (0 : ℝ)..xs,
            (deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y))))) := by
  rcases hS with ⟨_hμ, hΛ, Ω, u₀, v₀, _lam₀, jx₀, jy₀, hO, hSub,
    hu₀_c3, hv₀_c3, ha_c3, _hlam₀_c3, hjx_c1, hjy_c1, _hY_c3,
    hu₀_pos, hv₀_pos, hU_fac, hV_fac, _hlam_fac, hjx_fac, hjy_fac,
    _ha_nx, _ha_ny, _hv₀_nx, _hu₀_ny,
    _heqV, heqU, _heqY, _heqA, _hvirS, _hvirI, _hCoul, _hAxis2pi⟩
  let D_s := orbitRect 0 xs 0 Real.pi
  let D_soo := Ioo (0 : ℝ) xs ×ˢ Ioo (0 : ℝ) Real.pi
  let Ω_s := Ω ∩ Ωη
  have hO_s : IsOpen Ω_s := hO.inter hOη
  have hD_s_sub_D : D_s ⊆ orbitRect 0 Real.pi 0 Real.pi :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hx_le⟩, hp.2⟩
  have hSub_s : D_s ⊆ Ω_s := fun p hp => ⟨hSub (hD_s_sub_D hp), hSubη hp⟩
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hU_c3 : ContDiffOn ℝ 3 U Ω_s :=
    (((Real.contDiff_sin.comp contDiff_fst).contDiffOn.mul hu₀_c3).congr
      fun q hq => hU_fac q hq).mono inter_subset_left
  have hV_c3 : ContDiffOn ℝ 3 V Ω_s :=
    (((Real.contDiff_sin.comp contDiff_snd).contDiffOn.mul hv₀_c3).congr
      fun q hq => hV_fac q hq).mono inter_subset_left
  have ha_c3_s : ContDiffOn ℝ 3 a Ω_s := ha_c3.mono inter_subset_left
  have hη_c2_s : ContDiffOn ℝ 2 η Ω_s := hη_c2.mono inter_subset_right
  -- Part 1: Green's second identity on `D_s` for `Fx, Fy`:
  let Fx : OrbitPlane → ℝ := fun q =>
    μ⁻¹ ^ 2 * (η q * V q * dxConformal U q - U q * V q * dxConformal η q)
  let Fy : OrbitPlane → ℝ := fun q =>
    η q * V q * dyConformal U q - U q * V q * dyConformal η q
  let S_rhs : OrbitPlane → ℝ := fun q =>
    η q * (Λ * Real.exp (2 * a q) * (U q * V q) -
      (1 / 2) * U q * V q *
        (μ⁻¹ ^ 2 * (Real.sin q.1 * Real.sin q.2 * jx₀ q) ^ 2 + (Real.sin q.2 * jy₀ q) ^ 2)) +
      U q * conformalDiv μ V η q
  have hFx_c1 : ContDiffOn ℝ 1 Fx Ω_s :=
    contDiffOn_const.mul
      ((((hη_c2_s.of_le (by norm_num)).mul (hV_c3.of_le (by norm_num))).mul
        ((contDiffOn_dxConformal (k := 2) hO_s hU_c3).of_le (by norm_num))).sub
      (((hU_c3.of_le (by norm_num)).mul (hV_c3.of_le (by norm_num))).mul
        (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s)))
  have hFy_c1 : ContDiffOn ℝ 1 Fy Ω_s :=
    ((((hη_c2_s.of_le (by norm_num)).mul (hV_c3.of_le (by norm_num))).mul
      ((contDiffOn_dyConformal (k := 2) hO_s hU_c3).of_le (by norm_num))).sub
    (((hU_c3.of_le (by norm_num)).mul (hV_c3.of_le (by norm_num))).mul
      (contDiffOn_dyConformal (k := 1) hO_s hη_c2_s)))
  have hdivVη_cont : ContinuousOn (conformalDiv μ V η) Ω_s := by
    unfold conformalDiv
    exact (continuousOn_const.mul
      (contDiffOn_dxConformal (k := 0) hO_s
        ((hV_c3.of_le (by norm_num)).mul (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s))).continuousOn).add
      (contDiffOn_dyConformal (k := 0) hO_s
        ((hV_c3.of_le (by norm_num)).mul (contDiffOn_dyConformal (k := 1) hO_s hη_c2_s))).continuousOn
  have hS_rhs_cont : ContinuousOn S_rhs D_s := by
    have hs1 : ContinuousOn (fun q : OrbitPlane => Real.sin q.1) D_s :=
      (Real.continuous_sin.comp continuous_fst).continuousOn
    have hs2 : ContinuousOn (fun q : OrbitPlane => Real.sin q.2) D_s :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have hSubO_Ds : D_s ⊆ Ω := fun q hq => hSub (hD_s_sub_D hq)
    have hUc := hU_c3.continuousOn.mono hSub_s
    have hVc := hV_c3.continuousOn.mono hSub_s
    have hac := ha_c3_s.continuousOn.mono hSub_s
    have hηc := hη_c2_s.continuousOn.mono hSub_s
    exact (hηc.mul
      (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hac))).mul
        (hUc.mul hVc)).sub
      (((continuousOn_const.mul hUc).mul hVc).mul
        ((continuousOn_const.mul (((hs1.mul hs2).mul (hjx_c1.continuousOn.mono hSubO_Ds)).pow 2)).add
          ((hs2.mul (hjy_c1.continuousOn.mono hSubO_Ds)).pow 2))))).add
      (hUc.mul (hdivVη_cont.mono hSub_s))
  have hdiv_F_cont : ContinuousOn (fun q => dxConformal Fx q + dyConformal Fy q) D_s :=
    ((contDiffOn_dxConformal (k := 0) hO_s hFx_c1).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO_s hFy_c1).continuousOn).mono hSub_s
  have hdiv_F_ioo : ∀ p ∈ D_soo, dxConformal Fx p + dyConformal Fy p = -S_rhs p := by
    intro p hp
    have hp_oo : p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi :=
      ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hx_le⟩, hp.2⟩
    have hpDs : p ∈ D_s := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hpOs : p ∈ Ω_s := hSub_s hpDs
    have hVp : 0 < V p := by
      rw [hV_fac p hpOs.1]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p (hD_s_sub_D hpDs))
    have hU2 : ContDiffAt ℝ 2 U p := (hU_c3.contDiffAt (hO_s.mem_nhds hpOs)).of_le (by norm_num)
    have hV2 : ContDiffAt ℝ 2 V p := (hV_c3.contDiffAt (hO_s.mem_nhds hpOs)).of_le (by norm_num)
    have hη2 : ContDiffAt ℝ 2 η p := hη_c2_s.contDiffAt (hO_s.mem_nhds hpOs)
    have hUd : DifferentiableAt ℝ U p := hU2.differentiableAt (by decide)
    have hVd : DifferentiableAt ℝ V p := hV2.differentiableAt (by decide)
    have hηd : DifferentiableAt ℝ η p := hη2.differentiableAt (by decide)
    have hUx_d : DifferentiableAt ℝ (dxConformal U) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hU2).differentiableAt (by decide)
    have hUy_d : DifferentiableAt ℝ (dyConformal U) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hU2).differentiableAt (by decide)
    have hηx_d : DifferentiableAt ℝ (dxConformal η) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hη2).differentiableAt (by decide)
    have hηy_d : DifferentiableAt ℝ (dyConformal η) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hη2).differentiableAt (by decide)
    have hFx_dx : dxConformal Fx p =
        μ⁻¹ ^ 2 * (η p * dxConformal (fun q => V q * dxConformal U q) p -
          U p * dxConformal (fun q => V q * dxConformal η q) p) := by
      have heq : Fx = fun q => μ⁻¹ ^ 2 *
          (η q * (V q * dxConformal U q) - U q * (V q * dxConformal η q)) := by
        funext q; dsimp only [Fx]; ring
      rw [heq]
      have hd1 : DifferentiableAt ℝ (fun q => V q * dxConformal U q) p := hVd.fun_mul hUx_d
      have hd2 : DifferentiableAt ℝ (fun q => V q * dxConformal η q) p := hVd.fun_mul hηx_d
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _)
            ((hηd.fun_mul hd1).fun_sub (hUd.fun_mul hd2)),
          directional_const,
          directional_sub_real (directions 0) (hηd.fun_mul hd1) (hUd.fun_mul hd2),
          directional_mul_real (directions 0) hηd hd1,
          directional_mul_real (directions 0) hUd hd2]
      unfold dxConformal; ring
    have hFy_dy : dyConformal Fy p =
        η p * dyConformal (fun q => V q * dyConformal U q) p -
          U p * dyConformal (fun q => V q * dyConformal η q) p := by
      have heq : Fy = fun q =>
          η q * (V q * dyConformal U q) - U q * (V q * dyConformal η q) := by
        funext q; dsimp only [Fy]; ring
      rw [heq]
      have hd1 : DifferentiableAt ℝ (fun q => V q * dyConformal U q) p := hVd.fun_mul hUy_d
      have hd2 : DifferentiableAt ℝ (fun q => V q * dyConformal η q) p := hVd.fun_mul hηy_d
      change directional (directions 1) _ p = _
      rw [directional_sub_real (directions 1) (hηd.fun_mul hd1) (hUd.fun_mul hd2),
          directional_mul_real (directions 1) hηd hd1,
          directional_mul_real (directions 1) hUd hd2]
      unfold dyConformal; ring
    have hGreen : dxConformal Fx p + dyConformal Fy p =
        η p * conformalDiv μ V U p - U p * conformalDiv μ V η p := by
      rw [hFx_dx, hFy_dy]; unfold conformalDiv; ring
    have hdiv_V_U : conformalDiv μ V U p =
        -(Λ * Real.exp (2 * a p) * (U p * V p) -
          (1 / 2) * U p * V p *
            (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 + (Real.sin p.2 * jy₀ p) ^ 2)) := by
      have hx : dxConformal (fun q => V q * dxConformal U q) p =
          dxConformal V p * dxConformal U p + V p * dxConformal (dxConformal U) p :=
        directional_mul_real (directions 0) hVd hUx_d
      have hy : dyConformal (fun q => V q * dyConformal U q) p =
          dyConformal V p * dyConformal U p + V p * dyConformal (dyConformal U) p :=
        directional_mul_real (directions 1) hVd hUy_d
      have hdiv_exp : conformalDiv μ V U p =
          V p * conformalLaplacian μ U p + conformalDot μ U V p := by
        unfold conformalDiv conformalLaplacian conformalDot; rw [hx, hy]; ring
      have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
        (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp_oo) |>.trans (mul_comm _ _)
      have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
        (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp_oo) |>.trans (mul_comm _ _)
      have hu0 := heqU p hp_oo
      unfold conformalEqU conformalDot at hu0
      rw [hxY, hyY] at hu0
      rw [hdiv_exp]
      have hVne := hVp.ne'
      have hmul : V p * (conformalLaplacian μ U p +
          (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / V p -
          U p * (μ⁻¹ ^ 2 * ((V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) *
            ((V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p))) +
            (V p) ^ 2 * (Real.sin p.2 * jy₀ p) * ((V p) ^ 2 * (Real.sin p.2 * jy₀ p))) /
            (2 * (V p) ^ 4) +
          Λ * Real.exp (2 * a p) * U p) = 0 := by rw [hu0, mul_zero]
      unfold conformalDot
      have hsimp : V p * (conformalLaplacian μ U p +
          (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p) / V p -
          U p * (μ⁻¹ ^ 2 * ((V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) *
            ((V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p))) +
            (V p) ^ 2 * (Real.sin p.2 * jy₀ p) * ((V p) ^ 2 * (Real.sin p.2 * jy₀ p))) /
            (2 * (V p) ^ 4) +
          Λ * Real.exp (2 * a p) * U p) =
          (V p * conformalLaplacian μ U p +
            (μ⁻¹ ^ 2 * (dxConformal U p * dxConformal V p) + dyConformal U p * dyConformal V p)) +
          Λ * Real.exp (2 * a p) * (U p * V p) -
          (1 / 2) * U p * V p *
            (μ⁻¹ ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) ^ 2 + (Real.sin p.2 * jy₀ p) ^ 2) := by
        field_simp [hVne]; ring
      linarith
    rw [hGreen, hdiv_V_U]
    dsimp only [S_rhs]; ring
  have hdiv_F_Ds : ∀ p ∈ D_s, dxConformal Fx p + dyConformal Fy p = -S_rhs p :=
    continuousOn_orbitRect_eq_of_Ioo_eq hx_pos Real.pi_pos hdiv_F_cont
      hS_rhs_cont.neg hdiv_F_ioo
  have hFx_bnd : ∀ y ∈ Icc (0 : ℝ) Real.pi,
      Fx (xs, y) - Fx (0, y) =
        μ⁻¹ ^ 2 * (U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) -
          μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y)) := by
    intro y hy
    have h0Ω : ((0, y) : OrbitPlane) ∈ Ω := hSub ⟨⟨le_refl 0, hpi_le⟩, hy⟩
    dsimp only [Fx]
    rw [(hη_bnd y hy).1, (hη_bnd y hy).2, hU_fac (0, y) h0Ω]
    simp only [Real.sin_zero, zero_mul, one_mul, sub_zero, zero_sub]
    ring
  have hFy_bnd : ∀ x ∈ Icc (0 : ℝ) xs, Fy (x, Real.pi) - Fy (x, 0) = 0 := by
    intro x hx
    have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω := hSub ⟨⟨hx.1, hx.2.trans hx_le⟩, ⟨le_refl 0, hpi_le⟩⟩
    have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω := hSub ⟨⟨hx.1, hx.2.trans hx_le⟩, ⟨hpi_le, le_refl _⟩⟩
    dsimp only [Fy]
    rw [hV_fac (x, Real.pi) hπΩ, hV_fac (x, 0) h0Ω]
    simp
  have hi_Fx : IntegrableOn (dxConformal Fx) D_s volume :=
    ((contDiffOn_dxConformal (k := 0) hO_s hFx_c1).continuousOn.mono hSub_s).integrableOn_compact
      (orbitRect_isCompact 0 xs 0 Real.pi)
  have hi_Fy : IntegrableOn (dyConformal Fy) D_s volume :=
    ((contDiffOn_dyConformal (k := 0) hO_s hFy_c1).continuousOn.mono hSub_s).integrableOn_compact
      (orbitRect_isCompact 0 xs 0 Real.pi)
  have hint_F_lhs :
      (∫ p in D_s, (dxConformal Fx p + dyConformal Fy p)) =
        (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi,
            U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) -
          (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) := by
    rw [integral_add hi_Fx hi_Fy,
        rect_integral_dxConformal_eq_boundary hx_pos.le hpi_le hO_s hSub_s hFx_c1,
        rect_integral_dyConformal_eq_boundary hx_pos.le hpi_le hO_s hSub_s hFy_c1]
    have hIx : (∫ y in (0 : ℝ)..Real.pi, (Fx (xs, y) - Fx (0, y))) =
        (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi,
            U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) -
          (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) := by
      have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi,
          Fx (xs, y) - Fx (0, y) =
            μ⁻¹ ^ 2 * (U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) -
              μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y)) := by
        intro y hy; rw [uIcc_of_le hpi_le] at hy; exact hFx_bnd y hy
      have hi1 : IntervalIntegrable
          (fun y => μ⁻¹ ^ 2 * (U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))))
          volume 0 Real.pi := by
        have hcU := hU_c3.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => hSub_s ⟨⟨hx_pos.le, le_refl _⟩, hy⟩)
        have hcV := hV_c3.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => hSub_s ⟨⟨hx_pos.le, le_refl _⟩, hy⟩)
        have hcηx := (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => hSub_s ⟨⟨hx_pos.le, le_refl _⟩, hy⟩)
        exact (continuousOn_const.mul ((hcU.mul hcV).mul hcηx.neg)).intervalIntegrable_of_Icc hpi_le
      have hi2 : IntervalIntegrable
          (fun y => μ⁻¹ ^ 2 * (V (0, y) * dxConformal U (0, y))) volume 0 Real.pi := by
        have hcV := hV_c3.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => hSub_s ⟨⟨le_refl 0, hx_pos.le⟩, hy⟩)
        have hcUx := (contDiffOn_dxConformal (k := 2) hO_s hU_c3).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => hSub_s ⟨⟨le_refl 0, hx_pos.le⟩, hy⟩)
        exact (continuousOn_const.mul (hcV.mul hcUx)).intervalIntegrable_of_Icc hpi_le
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_sub hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hIy : (∫ x in (0 : ℝ)..xs, (Fy (x, Real.pi) - Fy (x, 0))) = 0 := by
      have hc : ∀ x ∈ uIcc (0 : ℝ) xs, Fy (x, Real.pi) - Fy (x, 0) = 0 := by
        intro x hx; rw [uIcc_of_le hx_pos.le] at hx; exact hFy_bnd x hx
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    linarith
  let S_1 : OrbitPlane → ℝ := fun q =>
    η q * (Λ * Real.exp (2 * a q) * (U q * V q) -
      (1 / 2) * U q * V q *
        (μ⁻¹ ^ 2 * (Real.sin q.1 * Real.sin q.2 * jx₀ q) ^ 2 + (Real.sin q.2 * jy₀ q) ^ 2))
  let S_2 : OrbitPlane → ℝ := fun q => U q * conformalDiv μ V η q
  have hS_1_cont : ContinuousOn S_1 D_s := by
    have hs1 : ContinuousOn (fun q : OrbitPlane => Real.sin q.1) D_s :=
      (Real.continuous_sin.comp continuous_fst).continuousOn
    have hs2 : ContinuousOn (fun q : OrbitPlane => Real.sin q.2) D_s :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have hSubO_Ds : D_s ⊆ Ω := fun q hq => hSub (hD_s_sub_D hq)
    have hUc := hU_c3.continuousOn.mono hSub_s
    have hVc := hV_c3.continuousOn.mono hSub_s
    have hac := ha_c3_s.continuousOn.mono hSub_s
    have hηc := hη_c2_s.continuousOn.mono hSub_s
    exact hηc.mul
      (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hac))).mul
        (hUc.mul hVc)).sub
      (((continuousOn_const.mul hUc).mul hVc).mul
        ((continuousOn_const.mul (((hs1.mul hs2).mul (hjx_c1.continuousOn.mono hSubO_Ds)).pow 2)).add
          ((hs2.mul (hjy_c1.continuousOn.mono hSubO_Ds)).pow 2))))
  have hS_2_cont : ContinuousOn S_2 D_s :=
    (hU_c3.continuousOn.mono hSub_s).mul (hdivVη_cont.mono hSub_s)
  have hint_F_rhs :
      (∫ p in D_s, (dxConformal Fx p + dyConformal Fy p)) =
        -((∫ p in D_soo,
            η p * (Λ * Real.exp (2 * a p) * (U p * V p) -
              U p * conformalDot μ Y Y p / (2 * (V p) ^ 3))) +
          (∫ p in D_soo, U p * conformalDiv μ V η p)) := by
    rw [setIntegral_congr_fun (orbitRect_measurableSet 0 xs 0 Real.pi) hdiv_F_Ds,
        integral_neg]
    congr 1
    have hadd : S_rhs = fun q => S_1 q + S_2 q := rfl
    rw [hadd, integral_add (hS_1_cont.integrableOn_compact (orbitRect_isCompact 0 xs 0 Real.pi))
          (hS_2_cont.integrableOn_compact (orbitRect_isCompact 0 xs 0 Real.pi)),
        ← setIntegral_Ioo_prod_eq_orbitRect, ← setIntegral_Ioo_prod_eq_orbitRect]
    congr 1
    refine setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
    have hp_oo : p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi :=
      ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hx_le⟩, hp.2⟩
    have hpDs : p ∈ D_s := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hVp : 0 < V p := by
      rw [hV_fac p (hSub_s hpDs).1]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p (hD_s_sub_D hpDs))
    have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp_oo) |>.trans (mul_comm _ _)
    have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
      (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp_oo) |>.trans (mul_comm _ _)
    dsimp only [S_1]
    unfold conformalDot
    rw [hxY, hyY]
    have hVne := hVp.ne'
    field_simp [hVne]
  have hGreen_eq :
      (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (0, y) * dxConformal U (0, y)) =
        (∫ p in D_soo,
          η p * (Λ * Real.exp (2 * a p) * (U p * V p) -
            U p * conformalDot μ Y Y p / (2 * (V p) ^ 3))) +
        (∫ p in D_soo, U p * conformalDiv μ V η p) +
        (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi,
          U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) := by
    linarith [hint_F_lhs, hint_F_rhs]
  refine ⟨hGreen_eq, ?_⟩
  -- Part 2: `V`-harmonic capacitary energy & Dirichlet 1D cutoff comparison:
  intro Umax χ hη_range hη_harm hUmax hχ_c1 hχ0 hχx
  -- (2a) Integrate `div_μ((1 - η) V ∇η) = -V |∇_μ η|²`:
  let Ex : OrbitPlane → ℝ := fun q => μ⁻¹ ^ 2 * ((1 - η q) * V q * dxConformal η q)
  let Ey : OrbitPlane → ℝ := fun q => (1 - η q) * V q * dyConformal η q
  have hEx_c1 : ContDiffOn ℝ 1 Ex Ω_s :=
    contDiffOn_const.mul
      (((contDiffOn_const.sub (hη_c2_s.of_le (by norm_num))).mul (hV_c3.of_le (by norm_num))).mul
        (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s))
  have hEy_c1 : ContDiffOn ℝ 1 Ey Ω_s :=
    (((contDiffOn_const.sub (hη_c2_s.of_le (by norm_num))).mul (hV_c3.of_le (by norm_num))).mul
      (contDiffOn_dyConformal (k := 1) hO_s hη_c2_s))
  have hE_ene_cont : ContinuousOn (fun q => V q * conformalDot μ η η q) D_s := by
    unfold conformalDot
    have hVc := hV_c3.continuousOn.mono hSub_s
    have hηx := (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s).continuousOn.mono hSub_s
    have hηy := (contDiffOn_dyConformal (k := 1) hO_s hη_c2_s).continuousOn.mono hSub_s
    exact hVc.mul ((continuousOn_const.mul (hηx.mul hηx)).add (hηy.mul hηy))
  have hdiv_E_cont : ContinuousOn (fun q => dxConformal Ex q + dyConformal Ey q) D_s :=
    ((contDiffOn_dxConformal (k := 0) hO_s hEx_c1).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO_s hEy_c1).continuousOn).mono hSub_s
  have hdiv_E_ioo : ∀ p ∈ D_soo,
      dxConformal Ex p + dyConformal Ey p = -(V p * conformalDot μ η η p) := by
    intro p hp
    have hpOs : p ∈ Ω_s := hSub_s ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hVd : DifferentiableAt ℝ V p :=
      (hV_c3.contDiffAt (hO_s.mem_nhds hpOs)).differentiableAt (by decide)
    have hη2 : ContDiffAt ℝ 2 η p := hη_c2_s.contDiffAt (hO_s.mem_nhds hpOs)
    have hηd : DifferentiableAt ℝ η p := hη2.differentiableAt (by decide)
    have hηx_d : DifferentiableAt ℝ (dxConformal η) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hη2).differentiableAt (by decide)
    have hηy_d : DifferentiableAt ℝ (dyConformal η) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hη2).differentiableAt (by decide)
    have hEx_dx : dxConformal Ex p =
        μ⁻¹ ^ 2 * ((1 - η p) * dxConformal (fun q => V q * dxConformal η q) p -
          V p * (dxConformal η p * dxConformal η p)) := by
      have heq : Ex = fun q => μ⁻¹ ^ 2 * ((1 - η q) * (V q * dxConformal η q)) := by
        funext q; dsimp only [Ex]; ring
      rw [heq]
      have hd1 := (differentiableAt_const (1 : ℝ)).fun_sub hηd
      have hd2 := hVd.fun_mul hηx_d
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _) (hd1.fun_mul hd2),
          directional_const,
          directional_mul_real (directions 0) hd1 hd2,
          directional_sub_real (directions 0) (differentiableAt_const _) hηd,
          directional_const]
      unfold dxConformal; ring
    have hEy_dy : dyConformal Ey p =
        (1 - η p) * dyConformal (fun q => V q * dyConformal η q) p -
          V p * (dyConformal η p * dyConformal η p) := by
      have heq : Ey = fun q => (1 - η q) * (V q * dyConformal η q) := by
        funext q; dsimp only [Ey]; ring
      rw [heq]
      have hd1 := (differentiableAt_const (1 : ℝ)).fun_sub hηd
      have hd2 := hVd.fun_mul hηy_d
      change directional (directions 1) _ p = _
      rw [directional_mul_real (directions 1) hd1 hd2,
          directional_sub_real (directions 1) (differentiableAt_const _) hηd,
          directional_const]
      unfold dyConformal; ring
    have hcomb : dxConformal Ex p + dyConformal Ey p =
        (1 - η p) * conformalDiv μ V η p - V p * conformalDot μ η η p := by
      rw [hEx_dx, hEy_dy]; unfold conformalDiv conformalDot; ring
    rw [hcomb, hη_harm p hp, mul_zero, zero_sub]
  have hdiv_E_Ds : ∀ p ∈ D_s,
      dxConformal Ex p + dyConformal Ey p = -(V p * conformalDot μ η η p) :=
    continuousOn_orbitRect_eq_of_Ioo_eq hx_pos Real.pi_pos hdiv_E_cont
      hE_ene_cont.neg hdiv_E_ioo
  have hi_Ex : IntegrableOn (dxConformal Ex) D_s volume :=
    ((contDiffOn_dxConformal (k := 0) hO_s hEx_c1).continuousOn.mono hSub_s).integrableOn_compact
      (orbitRect_isCompact 0 xs 0 Real.pi)
  have hi_Ey : IntegrableOn (dyConformal Ey) D_s volume :=
    ((contDiffOn_dyConformal (k := 0) hO_s hEy_c1).continuousOn.mono hSub_s).integrableOn_compact
      (orbitRect_isCompact 0 xs 0 Real.pi)
  have hCap_eq :
      μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (xs, y) * (-dxConformal η (xs, y)) =
        ∫ p in D_soo, V p * conformalDot μ η η p := by
    have hlhs : (∫ p in D_s, (dxConformal Ex p + dyConformal Ey p)) =
        -(μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (xs, y) * (-dxConformal η (xs, y))) := by
      rw [integral_add hi_Ex hi_Ey,
          rect_integral_dxConformal_eq_boundary hx_pos.le hpi_le hO_s hSub_s hEx_c1,
          rect_integral_dyConformal_eq_boundary hx_pos.le hpi_le hO_s hSub_s hEy_c1]
      have hIx : (∫ y in (0 : ℝ)..Real.pi, (Ex (xs, y) - Ex (0, y))) =
          -(μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (xs, y) * (-dxConformal η (xs, y))) := by
        have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi,
            Ex (xs, y) - Ex (0, y) = -(μ⁻¹ ^ 2 * (V (xs, y) * (-dxConformal η (xs, y)))) := by
          intro y hy; rw [uIcc_of_le hpi_le] at hy
          dsimp only [Ex]; rw [(hη_bnd y hy).1, (hη_bnd y hy).2]; ring
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
            intervalIntegral.integral_const_mul]
      have hIy : (∫ x in (0 : ℝ)..xs, (Ey (x, Real.pi) - Ey (x, 0))) = 0 := by
        have hc : ∀ x ∈ uIcc (0 : ℝ) xs, Ey (x, Real.pi) - Ey (x, 0) = 0 := by
          intro x hx; rw [uIcc_of_le hx_pos.le] at hx
          have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω :=
            hSub ⟨⟨hx.1, hx.2.trans hx_le⟩, ⟨le_refl 0, hpi_le⟩⟩
          have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω :=
            hSub ⟨⟨hx.1, hx.2.trans hx_le⟩, ⟨hpi_le, le_refl _⟩⟩
          dsimp only [Ey]; rw [hV_fac (x, Real.pi) hπΩ, hV_fac (x, 0) h0Ω]; simp
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
      linarith
    have hrhs : (∫ p in D_s, (dxConformal Ex p + dyConformal Ey p)) =
        -(∫ p in D_soo, V p * conformalDot μ η η p) := by
      rw [setIntegral_congr_fun (orbitRect_measurableSet 0 xs 0 Real.pi) hdiv_E_Ds,
          integral_neg, ← setIntegral_Ioo_prod_eq_orbitRect]
    linarith
  -- (2b) Dirichlet comparison against `Φχ(q) = χ q.1`:
  let Φχ : OrbitPlane → ℝ := fun q => χ q.1
  have hΦχ_c1 : ContDiffOn ℝ 1 Φχ Ω_s := (hχ_c1.comp contDiff_fst).contDiffOn
  have hΦχ_dx : ∀ q : OrbitPlane, dxConformal Φχ q = deriv χ q.1 := by
    intro q
    have hd : HasFDerivAt Φχ (deriv χ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      ((hχ_c1.differentiable (by decide) q.1).hasDerivAt).comp_hasFDerivAt q
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    unfold dxConformal directional; rw [hd.fderiv]; simp [directions, radial]
  have hΦχ_dy : ∀ q : OrbitPlane, dyConformal Φχ q = 0 := by
    intro q
    have hd : HasFDerivAt Φχ (deriv χ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      ((hχ_c1.differentiable (by decide) q.1).hasDerivAt).comp_hasFDerivAt q
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    unfold dyConformal directional; rw [hd.fderiv]; simp [directions, polar]
  let Dx : OrbitPlane → ℝ := fun q => μ⁻¹ ^ 2 * ((η q - Φχ q) * V q * dxConformal η q)
  let Dy : OrbitPlane → ℝ := fun q => (η q - Φχ q) * V q * dyConformal η q
  have hDx_c1 : ContDiffOn ℝ 1 Dx Ω_s :=
    contDiffOn_const.mul
      ((((hη_c2_s.of_le (by norm_num)).sub hΦχ_c1).mul (hV_c3.of_le (by norm_num))).mul
        (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s))
  have hDy_c1 : ContDiffOn ℝ 1 Dy Ω_s :=
    ((((hη_c2_s.of_le (by norm_num)).sub hΦχ_c1).mul (hV_c3.of_le (by norm_num))).mul
      (contDiffOn_dyConformal (k := 1) hO_s hη_c2_s))
  let S_cross : OrbitPlane → ℝ := fun q =>
    V q * (conformalDot μ η η q - conformalDot μ Φχ η q)
  have hS_cross_cont : ContinuousOn S_cross D_s := by
    unfold S_cross conformalDot
    have hVc := hV_c3.continuousOn.mono hSub_s
    have hηx := (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s).continuousOn.mono hSub_s
    have hηy := (contDiffOn_dyConformal (k := 1) hO_s hη_c2_s).continuousOn.mono hSub_s
    have hΦx := (contDiffOn_dxConformal (k := 0) hO_s hΦχ_c1).continuousOn.mono hSub_s
    have hΦy := (contDiffOn_dyConformal (k := 0) hO_s hΦχ_c1).continuousOn.mono hSub_s
    exact hVc.mul (((continuousOn_const.mul (hηx.mul hηx)).add (hηy.mul hηy)).sub
      ((continuousOn_const.mul (hΦx.mul hηx)).add (hΦy.mul hηy)))
  have hdiv_D_cont : ContinuousOn (fun q => dxConformal Dx q + dyConformal Dy q) D_s :=
    ((contDiffOn_dxConformal (k := 0) hO_s hDx_c1).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO_s hDy_c1).continuousOn).mono hSub_s
  have hdiv_D_ioo : ∀ p ∈ D_soo, dxConformal Dx p + dyConformal Dy p = S_cross p := by
    intro p hp
    have hpOs : p ∈ Ω_s := hSub_s ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hVd : DifferentiableAt ℝ V p :=
      (hV_c3.contDiffAt (hO_s.mem_nhds hpOs)).differentiableAt (by decide)
    have hη2 : ContDiffAt ℝ 2 η p := hη_c2_s.contDiffAt (hO_s.mem_nhds hpOs)
    have hηd : DifferentiableAt ℝ η p := hη2.differentiableAt (by decide)
    have hΦd : DifferentiableAt ℝ Φχ p :=
      (hΦχ_c1.contDiffAt (hO_s.mem_nhds hpOs)).differentiableAt (by decide)
    have hηx_d : DifferentiableAt ℝ (dxConformal η) p :=
      (dir_contDiffAt_ac (k := 1) (directions 0) hη2).differentiableAt (by decide)
    have hηy_d : DifferentiableAt ℝ (dyConformal η) p :=
      (dir_contDiffAt_ac (k := 1) (directions 1) hη2).differentiableAt (by decide)
    have hDx_dx : dxConformal Dx p =
        μ⁻¹ ^ 2 * ((η p - Φχ p) * dxConformal (fun q => V q * dxConformal η q) p +
          V p * ((dxConformal η p - dxConformal Φχ p) * dxConformal η p)) := by
      have heq : Dx = fun q => μ⁻¹ ^ 2 * ((η q - Φχ q) * (V q * dxConformal η q)) := by
        funext q; dsimp only [Dx]; ring
      rw [heq]
      have hd1 := hηd.fun_sub hΦd
      have hd2 := hVd.fun_mul hηx_d
      change directional (directions 0) _ p = _
      rw [directional_mul_real (directions 0) (differentiableAt_const _) (hd1.fun_mul hd2),
          directional_const,
          directional_mul_real (directions 0) hd1 hd2,
          directional_sub_real (directions 0) hηd hΦd]
      unfold dxConformal; ring
    have hDy_dy : dyConformal Dy p =
        (η p - Φχ p) * dyConformal (fun q => V q * dyConformal η q) p +
          V p * ((dyConformal η p - dyConformal Φχ p) * dyConformal η p) := by
      have heq : Dy = fun q => (η q - Φχ q) * (V q * dyConformal η q) := by
        funext q; dsimp only [Dy]; ring
      rw [heq]
      have hd1 := hηd.fun_sub hΦd
      have hd2 := hVd.fun_mul hηy_d
      change directional (directions 1) _ p = _
      rw [directional_mul_real (directions 1) hd1 hd2,
          directional_sub_real (directions 1) hηd hΦd]
      unfold dyConformal; ring
    have hcomb : dxConformal Dx p + dyConformal Dy p =
        (η p - Φχ p) * conformalDiv μ V η p + S_cross p := by
      rw [hDx_dx, hDy_dy]; unfold S_cross conformalDiv conformalDot; ring
    rw [hcomb, hη_harm p hp, mul_zero, zero_add]
  have hdiv_D_Ds : ∀ p ∈ D_s, dxConformal Dx p + dyConformal Dy p = S_cross p :=
    continuousOn_orbitRect_eq_of_Ioo_eq hx_pos Real.pi_pos hdiv_D_cont hS_cross_cont hdiv_D_ioo
  have hi_Dx : IntegrableOn (dxConformal Dx) D_s volume :=
    ((contDiffOn_dxConformal (k := 0) hO_s hDx_c1).continuousOn.mono hSub_s).integrableOn_compact
      (orbitRect_isCompact 0 xs 0 Real.pi)
  have hi_Dy : IntegrableOn (dyConformal Dy) D_s volume :=
    ((contDiffOn_dyConformal (k := 0) hO_s hDy_c1).continuousOn.mono hSub_s).integrableOn_compact
      (orbitRect_isCompact 0 xs 0 Real.pi)
  have hcross_zero : (∫ p in D_s, S_cross p) = 0 := by
    rw [← setIntegral_congr_fun (orbitRect_measurableSet 0 xs 0 Real.pi) hdiv_D_Ds,
        integral_add hi_Dx hi_Dy,
        rect_integral_dxConformal_eq_boundary hx_pos.le hpi_le hO_s hSub_s hDx_c1,
        rect_integral_dyConformal_eq_boundary hx_pos.le hpi_le hO_s hSub_s hDy_c1]
    have hIx : (∫ y in (0 : ℝ)..Real.pi, (Dx (xs, y) - Dx (0, y))) = 0 := by
      have hc : ∀ y ∈ uIcc (0 : ℝ) Real.pi, Dx (xs, y) - Dx (0, y) = 0 := by
        intro y hy; rw [uIcc_of_le hpi_le] at hy
        dsimp only [Dx, Φχ]; rw [(hη_bnd y hy).1, (hη_bnd y hy).2, hχ0, hχx]; ring
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    have hIy : (∫ x in (0 : ℝ)..xs, (Dy (x, Real.pi) - Dy (x, 0))) = 0 := by
      have hc : ∀ x ∈ uIcc (0 : ℝ) xs, Dy (x, Real.pi) - Dy (x, 0) = 0 := by
        intro x hx; rw [uIcc_of_le hx_pos.le] at hx
        have h0Ω : ((x, 0) : OrbitPlane) ∈ Ω :=
          hSub ⟨⟨hx.1, hx.2.trans hx_le⟩, ⟨le_refl 0, hpi_le⟩⟩
        have hπΩ : ((x, Real.pi) : OrbitPlane) ∈ Ω :=
          hSub ⟨⟨hx.1, hx.2.trans hx_le⟩, ⟨hpi_le, le_refl _⟩⟩
        dsimp only [Dy]; rw [hV_fac (x, Real.pi) hπΩ, hV_fac (x, 0) h0Ω]; simp
      rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
    linarith
  let E_χ : OrbitPlane → ℝ := fun q => V q * conformalDot μ Φχ Φχ q
  have hE_χ_cont : ContinuousOn E_χ D_s := by
    have heq : E_χ = fun q => V q * (μ⁻¹ ^ 2 * (deriv χ q.1) ^ 2) := by
      funext q; dsimp only [E_χ]; unfold conformalDot; rw [hΦχ_dx, hΦχ_dy]; ring
    rw [heq]
    have hχ'_c : Continuous (deriv χ) := hχ_c1.continuous_deriv (by decide)
    exact (hV_c3.continuousOn.mono hSub_s).mul
      (continuousOn_const.mul ((hχ'_c.comp continuous_fst).pow 2).continuousOn)
  have hDir_le : (∫ p in D_s, V p * conformalDot μ η η p) ≤ ∫ p in D_s, E_χ p := by
    have hdiff_nn : 0 ≤ ∫ p in D_s, (E_χ p - V p * conformalDot μ η η p + 2 * S_cross p) := by
      refine setIntegral_nonneg (orbitRect_measurableSet 0 xs 0 Real.pi) fun p hp => ?_
      have hVp_nn : 0 ≤ V p := by
        rw [hV_fac p (hSub_s hp).1]
        exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
          (hv₀_pos p (hD_s_sub_D hp)).le
      have hsq : E_χ p - V p * conformalDot μ η η p + 2 * S_cross p =
          V p * (μ⁻¹ ^ 2 * (dxConformal Φχ p - dxConformal η p) ^ 2 +
            (dyConformal Φχ p - dyConformal η p) ^ 2) := by
        dsimp only [E_χ, S_cross]; unfold conformalDot; ring
      rw [hsq]
      exact mul_nonneg hVp_nn (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    have hi_Eη : IntegrableOn (fun q => V q * conformalDot μ η η q) D_s volume :=
      hE_ene_cont.integrableOn_compact (orbitRect_isCompact 0 xs 0 Real.pi)
    have hi_Eχ : IntegrableOn E_χ D_s volume :=
      hE_χ_cont.integrableOn_compact (orbitRect_isCompact 0 xs 0 Real.pi)
    have hi_Sc : IntegrableOn S_cross D_s volume :=
      hS_cross_cont.integrableOn_compact (orbitRect_isCompact 0 xs 0 Real.pi)
    have hfn_comb : (fun p : OrbitPlane => E_χ p - V p * conformalDot μ η η p + 2 * S_cross p) =
        fun p : OrbitPlane => (E_χ - fun q => V q * conformalDot μ η η q) p + 2 * S_cross p := rfl
    rw [hfn_comb, integral_add (hi_Eχ.sub hi_Eη) (hi_Sc.const_mul 2)] at hdiff_nn
    change 0 ≤ (∫ a in D_s, (E_χ a - V a * conformalDot μ η η a)) + ∫ a in D_s, 2 * S_cross a at hdiff_nn
    rw [integral_sub hi_Eχ hi_Eη, integral_const_mul, hcross_zero, mul_zero, add_zero] at hdiff_nn
    linarith
  have hFub_χ : (∫ p in D_s, E_χ p) =
      μ⁻¹ ^ 2 * ∫ x in (0 : ℝ)..xs,
        (deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y)) := by
    have hi_Eχ : IntegrableOn E_χ D_s volume :=
      hE_χ_cont.integrableOn_compact (orbitRect_isCompact 0 xs 0 Real.pi)
    dsimp only [D_s, orbitRect] at hi_Eχ ⊢
    rw [Measure.volume_eq_prod ℝ ℝ] at hi_Eχ ⊢
    rw [setIntegral_prod E_χ hi_Eχ, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hx_pos.le]
    have hpull : (∫ x in (0 : ℝ)..xs, ∫ y in Icc (0 : ℝ) Real.pi, E_χ (x, y)) =
        ∫ x in (0 : ℝ)..xs,
          μ⁻¹ ^ 2 * ((deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y))) := by
      refine intervalIntegral.integral_congr fun x _hx => ?_
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi_le]
      have hfn : (fun y : ℝ => E_χ (x, y)) =
          fun y : ℝ => (μ⁻¹ ^ 2 * (deriv χ x) ^ 2) * V (x, y) := by
        funext y; dsimp only [E_χ]; unfold conformalDot; rw [hΦχ_dx, hΦχ_dy]; ring
      rw [hfn, intervalIntegral.integral_const_mul]
      ring
    rw [hpull, intervalIntegral.integral_const_mul]
  have hCap_le :
      (∫ p in D_soo, V p * conformalDot μ η η p) ≤
        μ⁻¹ ^ 2 * ∫ x in (0 : ℝ)..xs,
          (deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y)) := by
    rw [setIntegral_Ioo_prod_eq_orbitRect]
    linarith [hDir_le, hFub_χ]
  -- (2c) Deduce the final collar flux bound:
  have hη_nx_nonneg : ∀ y ∈ Icc (0 : ℝ) Real.pi, 0 ≤ -dxConformal η (xs, y) := by
    intro y hy
    have hxsO : ((xs, y) : OrbitPlane) ∈ Ω_s := hSub_s ⟨⟨hx_pos.le, le_refl _⟩, hy⟩
    have hd : HasDerivAt (fun t : ℝ => η (t, y)) (dxConformal η (xs, y)) xs :=
      hasDerivAt_slice_first
        ((hη_c2_s.contDiffAt (hO_s.mem_nhds hxsO)).differentiableAt (by decide))
    by_contra hlt
    push Not at hlt
    have hpos_d : 0 < dxConformal η (xs, y) := by linarith
    have hlim : Tendsto (fun n : ℕ => xs - xs / ((n : ℝ) + 2)) atTop (𝓝[≠] xs) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have hdiv0 : Tendsto (fun n : ℕ => xs / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hdiv0
      · simp only [mem_compl_iff, mem_singleton_iff]
        have hpos_s : 0 < xs / ((n : ℝ) + 2) := div_pos hx_pos (by positivity)
        linarith
    have hslope_lim : Tendsto
        (slope (fun t : ℝ => η (t, y)) xs ∘ fun n : ℕ => xs - xs / ((n : ℝ) + 2))
        atTop (𝓝 (dxConformal η (xs, y))) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).comp hlim
    have hslope_le : ∀ n : ℕ,
        (slope (fun t : ℝ => η (t, y)) xs ∘ fun n : ℕ => xs - xs / ((n : ℝ) + 2)) n ≤ 0 := by
      intro n
      simp only [Function.comp_apply, slope_def_field]
      have hden_pos : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hstep_pos : 0 < xs / ((n : ℝ) + 2) := div_pos hx_pos (by positivity)
      have hstep_le : xs / ((n : ℝ) + 2) ≤ xs :=
        div_le_self hx_pos.le (by linarith)
      have hmem : ((xs - xs / ((n : ℝ) + 2), y) : OrbitPlane) ∈ D_s :=
        ⟨⟨by linarith, by linarith⟩, hy⟩
      have hη_nn := (hη_range _ hmem).1
      rw [(hη_bnd y hy).2, sub_zero]
      have hsub_neg : (xs - xs / ((n : ℝ) + 2)) - xs < 0 := by linarith
      exact div_nonpos_of_nonneg_of_nonpos hη_nn hsub_neg.le
    have hle0 : dxConformal η (xs, y) ≤ 0 :=
      le_of_tendsto hslope_lim (Filter.Eventually.of_forall hslope_le)
    linarith
  have hUmax_nn : 0 ≤ Umax := by
    have hhalf : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hxsO : ((xs, Real.pi / 2) : OrbitPlane) ∈ Ω :=
      hSub ⟨⟨hx_pos.le, hx_le⟩, hhalf⟩
    have hU_nn : 0 ≤ U (xs, Real.pi / 2) := by
      rw [hU_fac (xs, Real.pi / 2) hxsO]
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le hx_le)
        (hu₀_pos (xs, Real.pi / 2) ⟨⟨hx_pos.le, hx_le⟩, hhalf⟩).le
    exact le_trans hU_nn (hUmax _ hhalf)
  have hBnd_slice_le :
      (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) ≤
        Umax * (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (xs, y) * (-dxConformal η (xs, y))) := by
    have hcU := hU_c3.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => hSub_s ⟨⟨hx_pos.le, le_refl _⟩, hy⟩)
    have hcV := hV_c3.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => hSub_s ⟨⟨hx_pos.le, le_refl _⟩, hy⟩)
    have hcηx := (contDiffOn_dxConformal (k := 1) hO_s hη_c2_s).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => hSub_s ⟨⟨hx_pos.le, le_refl _⟩, hy⟩)
    have hi1 : IntervalIntegrable
        (fun y => U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) volume 0 Real.pi :=
      ((hcU.mul hcV).mul hcηx.neg).intervalIntegrable_of_Icc hpi_le
    have hi2 : IntervalIntegrable
        (fun y => Umax * (V (xs, y) * (-dxConformal η (xs, y)))) volume 0 Real.pi :=
      (continuousOn_const.mul (hcV.mul hcηx.neg)).intervalIntegrable_of_Icc hpi_le
    have hint_le :
        (∫ y in (0 : ℝ)..Real.pi, U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))) ≤
          ∫ y in (0 : ℝ)..Real.pi, Umax * (V (xs, y) * (-dxConformal η (xs, y))) := by
      refine intervalIntegral.integral_mono_on hpi_le hi1 hi2 fun y hy => ?_
      have hV_nn : 0 ≤ V (xs, y) := by
        rw [hV_fac (xs, y) (hSub ⟨⟨hx_pos.le, hx_le⟩, hy⟩)]
        exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
          (hv₀_pos (xs, y) ⟨⟨hx_pos.le, hx_le⟩, hy⟩).le
      have hprod_nn : 0 ≤ V (xs, y) * (-dxConformal η (xs, y)) :=
        mul_nonneg hV_nn (hη_nx_nonneg y hy)
      calc U (xs, y) * V (xs, y) * (-dxConformal η (xs, y))
          = U (xs, y) * (V (xs, y) * (-dxConformal η (xs, y))) := by ring
        _ ≤ Umax * (V (xs, y) * (-dxConformal η (xs, y))) :=
            mul_le_mul_of_nonneg_right (hUmax y hy) hprod_nn
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (sq_nonneg μ⁻¹)
    linarith
  have hDiv_zero_int : (∫ p in D_soo, U p * conformalDiv μ V η p) = 0 := by
    have hc : ∀ p ∈ D_soo, U p * conformalDiv μ V η p = 0 := by
      intro p hp; rw [hη_harm p hp, mul_zero]
    rw [setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet hc]; simp
  have hBulk_le :
      (∫ p in D_soo,
          η p * (Λ * Real.exp (2 * a p) * (U p * V p) -
            U p * conformalDot μ Y Y p / (2 * (V p) ^ 3))) ≤
        ∫ p in D_soo, Λ * Real.exp (2 * a p) * (U p * V p) := by
    let S_vols : OrbitPlane → ℝ := fun q => Λ * Real.exp (2 * a q) * (U q * V q)
    have hS_vols_cont : ContinuousOn S_vols D_s :=
      ((continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (ha_c3_s.continuousOn.mono hSub_s)))).mul
        ((hU_c3.continuousOn.mono hSub_s).mul (hV_c3.continuousOn.mono hSub_s)))
    have hi_lhs : IntegrableOn
        (fun p => η p * (Λ * Real.exp (2 * a p) * (U p * V p) -
          U p * conformalDot μ Y Y p / (2 * (V p) ^ 3))) D_soo volume := by
      have hsub_soo : D_soo ⊆ D_s :=
        fun p hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      have hi_Ds : IntegrableOn S_1 D_soo volume :=
        (hS_1_cont.integrableOn_compact
          (orbitRect_isCompact 0 xs 0 Real.pi)).mono_set hsub_soo
      refine hi_Ds.congr_fun (fun p hp => ?_) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
      have hp_oo : p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi :=
        ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hx_le⟩, hp.2⟩
      have hpDs : p ∈ D_s := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      have hVp : 0 < V p := by
        rw [hV_fac p (hSub_s hpDs).1]
        exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p (hD_s_sub_D hpDs))
      have hxY : dxConformal Y p = (V p) ^ 2 * (Real.sin p.1 * Real.sin p.2 * jx₀ p) :=
        (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjx_fac p hp_oo) |>.trans (mul_comm _ _)
      have hyY : dyConformal Y p = (V p) ^ 2 * (Real.sin p.2 * jy₀ p) :=
        (div_eq_iff (pow_ne_zero 2 hVp.ne')).mp (hjy_fac p hp_oo) |>.trans (mul_comm _ _)
      dsimp only [S_1]; unfold conformalDot; rw [hxY, hyY]
      have hVne := hVp.ne'
      field_simp [hVne]
    have hi_rhs : IntegrableOn S_vols D_soo volume :=
      (hS_vols_cont.integrableOn_compact (orbitRect_isCompact 0 xs 0 Real.pi)).mono_set
        (fun p (hp : p ∈ D_soo) => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩)
    refine setIntegral_mono_on hi_lhs hi_rhs (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun p hp => ?_
    have hpDs : p ∈ D_s := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hUp : 0 < U p := by
      rw [hU_fac p (hSub_s hpDs).1]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.1.1 (lt_of_lt_of_le hp.1.2 hx_le))
        (hu₀_pos p (hD_s_sub_D hpDs))
    have hVp : 0 < V p := by
      rw [hV_fac p (hSub_s hpDs).1]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2) (hv₀_pos p (hD_s_sub_D hpDs))
    have hdot_nn : 0 ≤ conformalDot μ Y Y p :=
      add_nonneg (mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    have hspin_nn : 0 ≤ U p * conformalDot μ Y Y p / (2 * (V p) ^ 3) :=
      div_nonneg (mul_nonneg hUp.le hdot_nn) (by positivity)
    have hvol_pos : 0 ≤ Λ * Real.exp (2 * a p) * (U p * V p) := by positivity
    rcases hη_range p hpDs with ⟨hη0, hη1⟩
    nlinarith
  refine ⟨hCap_eq, hCap_le, ?_⟩
  have hUmax_cap :
      Umax * (μ⁻¹ ^ 2 * ∫ y in (0 : ℝ)..Real.pi, V (xs, y) * (-dxConformal η (xs, y))) ≤
        Umax * (μ⁻¹ ^ 2 * ∫ x in (0 : ℝ)..xs,
          (deriv χ x) ^ 2 * (∫ y in (0 : ℝ)..Real.pi, V (x, y))) := by
    rw [hCap_eq]
    exact mul_le_mul_of_nonneg_left hCap_le hUmax_nn
  linarith [hGreen_eq, hDiv_zero_int, hBulk_le, hBnd_slice_le, hUmax_cap]

/-- **Theorem 35(3) — Closed-Form Half-Strip Harmonic-Measure Barrier (`(2 / π) arctan(sin y / sinh(μ x))`),
Cosmological Lower Barrier (`sinh(μ x) sin y / sinh(μ π)`), and `sin y`-Canceling Exponential Ratio**:
For every conformal modulus `0 < μ`:
1. Both `Φ_b(x, y) = (2 / π) arctan(sin y / sinh(μ x))` (`x > 0`) and
   `Ψ_c(x, y) = sinh(μ x) sin y / sinh(μ π)` (`(x, y) ∈ ℝ²`) solve `conformalLaplacian μ = 0`
   identically;
2. Every `C⁰([0, π]²) ∩ C²((0, π)²)` `μ`-subharmonic potential `P_b` (`0 ≤ Δ_μ P_b`) bounded by
   `P_b ≤ 1` on `[0, π]²` and `P_b ≤ 0` on `([0, π] × {0, π}) ∪ ({π} × [0, π])` satisfies
   `P_b(x, y) ≤ Φ_b(x, y) ≤ (2 / π) sin y / sinh(μ x)` across `(0, π] × [0, π]`;
3. Every `C⁰([0, π]²) ∩ C²((0, π)²)` `μ`-superharmonic potential `P_c` (`Δ_μ P_c ≤ 0`) satisfying
   `0 ≤ P_c` on `({0} × [0, π]) ∪ ([0, π] × {0, π})` and `sin y ≤ P_c(π, y)` on `{π} × [0, π]`
   satisfies `Ψ_c(x, y) ≤ P_c(x, y)` on `[0, π]²` and the uniform `sin y`-canceling ratio bound
   `P_b(x, y) / P_c(x, y) ≤ (2 / π) sinh(μ π) / sinh²(μ x)` across all of `(0, π)²`. -/
public theorem harmonic_measure_half_strip_barrier_and_ratio
    {μ : ℝ} (hμ : 0 < μ) :
    let Φb : OrbitPlane → ℝ := fun q =>
      (2 / Real.pi) * Real.arctan (Real.sin q.2 / Real.sinh (μ * q.1))
    let Ψc : OrbitPlane → ℝ := fun q =>
      Real.sinh (μ * q.1) * Real.sin q.2 / Real.sinh (μ * Real.pi)
    ((∀ p : OrbitPlane, 0 < p.1 → conformalLaplacian μ Φb p = 0) ∧
     (∀ p : OrbitPlane, conformalLaplacian μ Ψc p = 0)) ∧
    (∀ (Pb Pc : OrbitPlane → ℝ),
      ContinuousOn Pb (orbitRect 0 Real.pi 0 Real.pi) →
      ContDiffOn ℝ 2 Pb (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) →
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, 0 ≤ conformalLaplacian μ Pb p) →
      (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, Pb p ≤ 1) →
      (∀ x ∈ Icc (0 : ℝ) Real.pi, Pb (x, 0) ≤ 0 ∧ Pb (x, Real.pi) ≤ 0) →
      (∀ y ∈ Icc (0 : ℝ) Real.pi, Pb (Real.pi, y) ≤ 0) →
      ContinuousOn Pc (orbitRect 0 Real.pi 0 Real.pi) →
      ContDiffOn ℝ 2 Pc (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) →
      (∀ p ∈ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi, conformalLaplacian μ Pc p ≤ 0) →
      (∀ y ∈ Icc (0 : ℝ) Real.pi, 0 ≤ Pc (0, y) ∧ Real.sin y ≤ Pc (Real.pi, y)) →
      (∀ x ∈ Icc (0 : ℝ) Real.pi, 0 ≤ Pc (x, 0) ∧ 0 ≤ Pc (x, Real.pi)) →
      (∀ p ∈ Ioc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi,
        Pb p ≤ Φb p ∧ Φb p ≤ (2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1))) ∧
      (∀ p ∈ orbitRect 0 Real.pi 0 Real.pi, Ψc p ≤ Pc p) ∧
      (∀ p ∈ Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi,
        0 < Pc p ∧
        Pb p / Pc p ≤ (2 / Real.pi) * Real.sinh (μ * Real.pi) / (Real.sinh (μ * p.1)) ^ 2)) := by
  let Φb : OrbitPlane → ℝ := fun q =>
    (2 / Real.pi) * Real.arctan (Real.sin q.2 / Real.sinh (μ * q.1))
  let Ψc : OrbitPlane → ℝ := fun q =>
    Real.sinh (μ * q.1) * Real.sin q.2 / Real.sinh (μ * Real.pi)
  have hΨc_c2 : ContDiff ℝ 2 Ψc := by
    dsimp only [Ψc]
    exact ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_sin.comp contDiff_snd)).div_const _
  -- Harmonicity of `Ψc` via 1D slice derivatives (`hasDerivAt_slice_first` / `hasDerivAt_slice_second`):
  have hΨc_harm : ∀ p : OrbitPlane, conformalLaplacian μ Ψc p = 0 := by
    intro p
    have hdx_all : ∀ q : OrbitPlane,
        dxConformal Ψc q = (μ * Real.cosh (μ * q.1) * Real.sin q.2) / Real.sinh (μ * Real.pi) := by
      intro q
      have hd_2d : DifferentiableAt ℝ Ψc q := (hΨc_c2.contDiffAt (x := q)).differentiableAt (by decide)
      have hsl := hasDerivAt_slice_first hd_2d
      have h1d : HasDerivAt (fun t : ℝ => Ψc (t, q.2))
          ((μ * Real.cosh (μ * q.1) * Real.sin q.2) / Real.sinh (μ * Real.pi)) q.1 := by
        dsimp only [Ψc]
        have hlin : HasDerivAt (fun t : ℝ => μ * t) μ q.1 := by
          simpa using (hasDerivAt_id q.1).const_mul μ
        have hsh : HasDerivAt (fun t : ℝ => Real.sinh (μ * t)) (Real.cosh (μ * q.1) * μ) q.1 :=
          (Real.hasDerivAt_sinh (μ * q.1)).comp q.1 hlin
        convert (hsh.mul_const (Real.sin q.2)).div_const (Real.sinh (μ * Real.pi)) using 1
        ring
      exact hsl.unique h1d
    have hdxx : dxConformal (dxConformal Ψc) p =
        (μ ^ 2 * Real.sinh (μ * p.1) * Real.sin p.2) / Real.sinh (μ * Real.pi) := by
      have hfn : dxConformal Ψc = fun q =>
          (μ * Real.cosh (μ * q.1) * Real.sin q.2) / Real.sinh (μ * Real.pi) := funext hdx_all
      rw [hfn]
      have hc1 : ContDiff ℝ 1
          (fun q : OrbitPlane => (μ * Real.cosh (μ * q.1) * Real.sin q.2) / Real.sinh (μ * Real.pi)) :=
        (((contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst))).mul
          (Real.contDiff_sin.comp contDiff_snd)).div_const _)
      have hsl := hasDerivAt_slice_first ((hc1.contDiffAt (x := p)).differentiableAt (by decide))
      have h1d : HasDerivAt
          (fun t : ℝ => (μ * Real.cosh (μ * t) * Real.sin p.2) / Real.sinh (μ * Real.pi))
          ((μ ^ 2 * Real.sinh (μ * p.1) * Real.sin p.2) / Real.sinh (μ * Real.pi)) p.1 := by
        have hlin : HasDerivAt (fun t : ℝ => μ * t) μ p.1 := by
          simpa using (hasDerivAt_id p.1).const_mul μ
        have hch : HasDerivAt (fun t : ℝ => Real.cosh (μ * t)) (Real.sinh (μ * p.1) * μ) p.1 :=
          (Real.hasDerivAt_cosh (μ * p.1)).comp p.1 hlin
        convert ((hch.const_mul μ).mul_const (Real.sin p.2)).div_const (Real.sinh (μ * Real.pi)) using 1
        ring
      exact hsl.unique h1d
    have hdy_all : ∀ q : OrbitPlane,
        dyConformal Ψc q = (Real.sinh (μ * q.1) * Real.cos q.2) / Real.sinh (μ * Real.pi) := by
      intro q
      have hd_2d : DifferentiableAt ℝ Ψc q := (hΨc_c2.contDiffAt (x := q)).differentiableAt (by decide)
      have hsl := hasDerivAt_slice_second hd_2d
      have h1d : HasDerivAt (fun t : ℝ => Ψc (q.1, t))
          ((Real.sinh (μ * q.1) * Real.cos q.2) / Real.sinh (μ * Real.pi)) q.2 := by
        dsimp only [Ψc]
        exact ((Real.hasDerivAt_sin q.2).const_mul (Real.sinh (μ * q.1))).div_const
          (Real.sinh (μ * Real.pi))
      exact hsl.unique h1d
    have hdyy : dyConformal (dyConformal Ψc) p =
        -(Real.sinh (μ * p.1) * Real.sin p.2) / Real.sinh (μ * Real.pi) := by
      have hfn : dyConformal Ψc = fun q =>
          (Real.sinh (μ * q.1) * Real.cos q.2) / Real.sinh (μ * Real.pi) := funext hdy_all
      rw [hfn]
      have hc1 : ContDiff ℝ 1
          (fun q : OrbitPlane => (Real.sinh (μ * q.1) * Real.cos q.2) / Real.sinh (μ * Real.pi)) :=
        (((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).mul
          (Real.contDiff_cos.comp contDiff_snd)).div_const _)
      have hsl := hasDerivAt_slice_second ((hc1.contDiffAt (x := p)).differentiableAt (by decide))
      have h1d : HasDerivAt
          (fun t : ℝ => (Real.sinh (μ * p.1) * Real.cos t) / Real.sinh (μ * Real.pi))
          (-(Real.sinh (μ * p.1) * Real.sin p.2) / Real.sinh (μ * Real.pi)) p.2 := by
        convert ((Real.hasDerivAt_cos p.2).const_mul (Real.sinh (μ * p.1))).div_const
          (Real.sinh (μ * Real.pi)) using 1
        ring
      exact hsl.unique h1d
    unfold conformalLaplacian
    rw [hdxx, hdyy]
    have hμne : μ ≠ 0 := hμ.ne'
    field_simp [hμne]; ring
  -- Harmonicity of `Φb` on `{q | 0 < q.1}` via 1D slice derivatives:
  let Upos : Set OrbitPlane := {q : OrbitPlane | 0 < q.1}
  have hO_pos : IsOpen Upos := isOpen_lt continuous_const continuous_fst
  have hΦb_c2_pos : ContDiffOn ℝ 2 Φb Upos := by
    dsimp only [Φb]
    exact contDiffOn_const.mul (Real.contDiff_arctan.contDiffOn.comp
      (((Real.contDiff_sin.comp contDiff_snd).contDiffOn).div
        ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).contDiffOn)
        (fun q hq => (Real.sinh_pos_iff.mpr (mul_pos hμ hq)).ne'))
      (fun _ _ => mem_univ _))
  have hΦb_harm : ∀ p : OrbitPlane, 0 < p.1 → conformalLaplacian μ Φb p = 0 := by
    intro p hp1
    have hdx_pos : ∀ q ∈ Upos,
        dxConformal Φb q =
          (2 / Real.pi) * (-(μ * Real.sin q.2 * Real.cosh (μ * q.1)) /
            ((Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2)) := by
      intro q hq
      have hS_pos : 0 < Real.sinh (μ * q.1) := Real.sinh_pos_iff.mpr (mul_pos hμ hq)
      have hS_ne : Real.sinh (μ * q.1) ≠ 0 := hS_pos.ne'
      have hD_pos : 0 < (Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2 := by positivity
      have hsl := hasDerivAt_slice_first
        ((hΦb_c2_pos.contDiffAt (hO_pos.mem_nhds hq)).differentiableAt (by decide))
      have hlin : HasDerivAt (fun t : ℝ => μ * t) μ q.1 := by
        simpa using (hasDerivAt_id q.1).const_mul μ
      have hsh : HasDerivAt (fun t : ℝ => Real.sinh (μ * t)) (Real.cosh (μ * q.1) * μ) q.1 :=
        (Real.hasDerivAt_sinh (μ * q.1)).comp q.1 hlin
      have hquot : HasDerivAt (fun t : ℝ => Real.sin q.2 / Real.sinh (μ * t))
          (-(Real.sin q.2 * (Real.cosh (μ * q.1) * μ)) / (Real.sinh (μ * q.1)) ^ 2) q.1 := by
        convert (hasDerivAt_const q.1 (Real.sin q.2)).div hsh hS_ne using 1
        ring
      have hatan := ((Real.hasDerivAt_arctan (Real.sin q.2 / Real.sinh (μ * q.1))).comp q.1 hquot).const_mul
        (2 / Real.pi)
      have hval : (2 / Real.pi) *
          (1 / (1 + (Real.sin q.2 / Real.sinh (μ * q.1)) ^ 2) *
            (-(Real.sin q.2 * (Real.cosh (μ * q.1) * μ)) / (Real.sinh (μ * q.1)) ^ 2)) =
          (2 / Real.pi) * (-(μ * Real.sin q.2 * Real.cosh (μ * q.1)) /
            ((Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2)) := by
        field_simp [hS_ne, hD_pos.ne']
      rw [hval] at hatan
      exact hsl.unique hatan
    have hdy_pos : ∀ q ∈ Upos,
        dyConformal Φb q =
          (2 / Real.pi) * ((Real.cos q.2 * Real.sinh (μ * q.1)) /
            ((Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2)) := by
      intro q hq
      have hS_pos : 0 < Real.sinh (μ * q.1) := Real.sinh_pos_iff.mpr (mul_pos hμ hq)
      have hS_ne : Real.sinh (μ * q.1) ≠ 0 := hS_pos.ne'
      have hD_pos : 0 < (Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2 := by positivity
      have hsl := hasDerivAt_slice_second
        ((hΦb_c2_pos.contDiffAt (hO_pos.mem_nhds hq)).differentiableAt (by decide))
      have hquot : HasDerivAt (fun t : ℝ => Real.sin t / Real.sinh (μ * q.1))
          (Real.cos q.2 / Real.sinh (μ * q.1)) q.2 :=
        (Real.hasDerivAt_sin q.2).div_const (Real.sinh (μ * q.1))
      have hatan := ((Real.hasDerivAt_arctan (Real.sin q.2 / Real.sinh (μ * q.1))).comp q.2 hquot).const_mul
        (2 / Real.pi)
      have hval : (2 / Real.pi) *
          (1 / (1 + (Real.sin q.2 / Real.sinh (μ * q.1)) ^ 2) *
            (Real.cos q.2 / Real.sinh (μ * q.1))) =
          (2 / Real.pi) * ((Real.cos q.2 * Real.sinh (μ * q.1)) /
            ((Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2)) := by
        field_simp [hS_ne, hD_pos.ne']
      rw [hval] at hatan
      exact hsl.unique hatan
    have hS_pos : 0 < Real.sinh (μ * p.1) := Real.sinh_pos_iff.mpr (mul_pos hμ hp1)
    have hD_pos : 0 < (Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 := by positivity
    have hD_ne : (Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 ≠ 0 := hD_pos.ne'
    let fx_rhs : OrbitPlane → ℝ := fun q =>
      (2 / Real.pi) * (-(μ * Real.sin q.2 * Real.cosh (μ * q.1)) /
        ((Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2))
    let fy_rhs : OrbitPlane → ℝ := fun q =>
      (2 / Real.pi) * ((Real.cos q.2 * Real.sinh (μ * q.1)) /
        ((Real.sinh (μ * q.1)) ^ 2 + (Real.sin q.2) ^ 2))
    have hfx_c1 : ContDiffOn ℝ 1 fx_rhs Upos := by
      dsimp only [fx_rhs]
      exact contDiffOn_const.mul
        ((((contDiffOn_const.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn).mul
          (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst)).contDiffOn).neg).div
          ((((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).pow 2).add
            ((Real.contDiff_sin.comp contDiff_snd).pow 2)).contDiffOn)
          (fun q hq => by
            have : 0 < Real.sinh (μ * q.1) := Real.sinh_pos_iff.mpr (mul_pos hμ hq)
            positivity))
    have hfy_c1 : ContDiffOn ℝ 1 fy_rhs Upos := by
      dsimp only [fy_rhs]
      exact contDiffOn_const.mul
        ((((Real.contDiff_cos.comp contDiff_snd).contDiffOn).mul
          (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).contDiffOn).div
          ((((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).pow 2).add
            ((Real.contDiff_sin.comp contDiff_snd).pow 2)).contDiffOn)
          (fun q hq => by
            have : 0 < Real.sinh (μ * q.1) := Real.sinh_pos_iff.mpr (mul_pos hμ hq)
            positivity))
    have hdxx : dxConformal (dxConformal Φb) p =
        (2 / Real.pi) * (-(μ ^ 2 * Real.sin p.2 * Real.sinh (μ * p.1) *
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 - 2 * (Real.cosh (μ * p.1)) ^ 2)) /
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2) ^ 2) := by
      have hev : dxConformal Φb =ᶠ[𝓝 p] fx_rhs :=
        Filter.eventually_of_mem (hO_pos.mem_nhds hp1) hdx_pos
      change directional (directions 0) (dxConformal Φb) p = _
      rw [directional_congr (directions 0) hev]
      change dxConformal fx_rhs p = _
      have hsl := hasDerivAt_slice_first
        ((hfx_c1.contDiffAt (hO_pos.mem_nhds hp1)).differentiableAt (by decide))
      have hlin : HasDerivAt (fun t : ℝ => μ * t) μ p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul μ
      have hsh : HasDerivAt (fun t : ℝ => Real.sinh (μ * t)) (Real.cosh (μ * p.1) * μ) p.1 :=
        (Real.hasDerivAt_sinh (μ * p.1)).comp p.1 hlin
      have hch : HasDerivAt (fun t : ℝ => Real.cosh (μ * t)) (Real.sinh (μ * p.1) * μ) p.1 :=
        (Real.hasDerivAt_cosh (μ * p.1)).comp p.1 hlin
      have hnum : HasDerivAt (fun t : ℝ => -(μ * Real.sin p.2 * Real.cosh (μ * t)))
          (-(μ * Real.sin p.2 * (Real.sinh (μ * p.1) * μ))) p.1 :=
        (hch.const_mul (μ * Real.sin p.2)).neg
      have hden : HasDerivAt (fun t : ℝ => (Real.sinh (μ * t)) ^ 2 + (Real.sin p.2) ^ 2)
          (2 * Real.sinh (μ * p.1) * (Real.cosh (μ * p.1) * μ)) p.1 := by
        convert (hsh.pow 2).add_const ((Real.sin p.2) ^ 2) using 1
        ring
      have hq := (hnum.div hden hD_ne).const_mul (2 / Real.pi)
      have h1d : HasDerivAt (fun t : ℝ => fx_rhs (t, p.2))
          ((2 / Real.pi) * (-(μ ^ 2 * Real.sin p.2 * Real.sinh (μ * p.1) *
            ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 - 2 * (Real.cosh (μ * p.1)) ^ 2)) /
            ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2) ^ 2)) p.1 := by
        convert hq using 1
        ring
      exact hsl.unique h1d
    have hdyy : dyConformal (dyConformal Φb) p =
        (2 / Real.pi) * (-(Real.sin p.2 * Real.sinh (μ * p.1) *
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 + 2 * (Real.cos p.2) ^ 2)) /
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2) ^ 2) := by
      have hev : dyConformal Φb =ᶠ[𝓝 p] fy_rhs :=
        Filter.eventually_of_mem (hO_pos.mem_nhds hp1) hdy_pos
      change directional (directions 1) (dyConformal Φb) p = _
      rw [directional_congr (directions 1) hev]
      change dyConformal fy_rhs p = _
      have hsl := hasDerivAt_slice_second
        ((hfy_c1.contDiffAt (hO_pos.mem_nhds hp1)).differentiableAt (by decide))
      have hnum : HasDerivAt (fun t : ℝ => Real.cos t * Real.sinh (μ * p.1))
          (-Real.sin p.2 * Real.sinh (μ * p.1)) p.2 :=
        (Real.hasDerivAt_cos p.2).mul_const (Real.sinh (μ * p.1))
      have hden : HasDerivAt (fun t : ℝ => (Real.sinh (μ * p.1)) ^ 2 + (Real.sin t) ^ 2)
          (2 * Real.sin p.2 * Real.cos p.2) p.2 := by
        convert ((Real.hasDerivAt_sin p.2).pow 2).const_add ((Real.sinh (μ * p.1)) ^ 2) using 1
        ring
      have hq := (hnum.div hden hD_ne).const_mul (2 / Real.pi)
      have h1d : HasDerivAt (fun t : ℝ => fy_rhs (p.1, t))
          ((2 / Real.pi) * (-(Real.sin p.2 * Real.sinh (μ * p.1) *
            ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 + 2 * (Real.cos p.2) ^ 2)) /
            ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2) ^ 2)) p.2 := by
        convert hq using 1
        ring
      exact hsl.unique h1d
    unfold conformalLaplacian
    rw [hdxx, hdyy]
    have hμne : μ ≠ 0 := hμ.ne'
    have hhyp := Real.cosh_sq_sub_sinh_sq (μ * p.1)
    have htrig := Real.sin_sq_add_cos_sq p.2
    have hzero :
        ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 - 2 * (Real.cosh (μ * p.1)) ^ 2) +
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 + 2 * (Real.cos p.2) ^ 2) = 0 := by
      linarith [hhyp, htrig]
    have halg :
        μ⁻¹ ^ 2 *
          ((2 / Real.pi) * (-(μ ^ 2 * Real.sin p.2 * Real.sinh (μ * p.1) *
            ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 - 2 * (Real.cosh (μ * p.1)) ^ 2)) /
            ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2) ^ 2)) +
        (2 / Real.pi) * (-(Real.sin p.2 * Real.sinh (μ * p.1) *
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 + 2 * (Real.cos p.2) ^ 2)) /
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2) ^ 2) =
        -(2 / Real.pi) * Real.sin p.2 * Real.sinh (μ * p.1) *
          (((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 - 2 * (Real.cosh (μ * p.1)) ^ 2) +
            ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2 + 2 * (Real.cos p.2) ^ 2)) /
          ((Real.sinh (μ * p.1)) ^ 2 + (Real.sin p.2) ^ 2) ^ 2 := by
      field_simp [hμne, hD_ne]; ring
    rw [halg, hzero, mul_zero, zero_div]
  refine ⟨⟨hΦb_harm, hΨc_harm⟩, ?_⟩
  -- Maximum principle bounds on `Pb` and `Pc`:
  intro Pb Pc hPbC hPb2 hPbSub hPb1 hPbAxis hPbRight hPcC hPc2 hPcSup hPcX hPcAxis
  let D := orbitRect 0 Real.pi 0 Real.pi
  let D_oo := Ioo (0 : ℝ) Real.pi ×ˢ Ioo (0 : ℝ) Real.pi
  have hO_oo : IsOpen D_oo := isOpen_Ioo.prod isOpen_Ioo
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have harctan_mono : Monotone Real.arctan := by
    refine monotone_of_deriv_nonneg (fun x => (Real.hasDerivAt_arctan x).differentiableAt) fun x => ?_
    rw [(Real.hasDerivAt_arctan x).deriv]
    positivity
  have harctan_le_self : ∀ u : ℝ, 0 ≤ u → Real.arctan u ≤ u := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [Real.arctan_zero]
    · rcases exists_hasDerivAt_eq_slope Real.arctan (fun t => 1 / (1 + t ^ 2)) hu_pos
        Real.continuous_arctan.continuousOn
        (fun t _ => Real.hasDerivAt_arctan t) with ⟨c, _hc, hc_eq⟩
      rw [Real.arctan_zero, sub_zero, sub_zero] at hc_eq
      have h1 : 1 / (1 + c ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg c]
      have h2 : Real.arctan u = (1 / (1 + c ^ 2)) * u :=
        (div_eq_iff hu_pos.ne').mp hc_eq.symm
      nlinarith
  -- Lower bound `Ψc p ≤ Pc p` on `D`:
  have hΨc_le_Pc : ∀ p ∈ D, Ψc p ≤ Pc p := by
    have hdiff_le : ∀ p ∈ D, (fun q => Ψc q - Pc q) p ≤ 0 := by
      refine rect_subharmonic_le_zero (f := fun q => Ψc q - Pc q) (μ := μ) Real.pi_pos Real.pi_pos
        (hΨc_c2.continuous.continuousOn.sub hPcC)
        (hΨc_c2.contDiffOn.sub hPc2) ?_ ?_
      · intro p hp hb
        rcases hb with h0 | hπ | hy0 | hyπ
        · have hp_eq : p = (0, p.2) := Prod.ext h0 rfl
          have h0v : Ψc (0, p.2) = 0 := by
            dsimp [Ψc]; rw [mul_zero, Real.sinh_zero, zero_mul, zero_div]
          have hpc := (hPcX p.2 hp.2).1
          rw [hp_eq, h0v]; linarith
        · have hp_eq : p = (Real.pi, p.2) := Prod.ext hπ rfl
          have hπv : Ψc (Real.pi, p.2) = Real.sin p.2 := by
            dsimp [Ψc]
            have hne : Real.sinh (μ * Real.pi) ≠ 0 :=
              (Real.sinh_pos_iff.mpr (mul_pos hμ Real.pi_pos)).ne'
            field_simp [hne]
          have hpc := (hPcX p.2 hp.2).2
          rw [hp_eq, hπv]; linarith
        · have hp_eq : p = (p.1, 0) := Prod.ext rfl hy0
          have h0v : Ψc (p.1, 0) = 0 := by dsimp [Ψc]; rw [Real.sin_zero, mul_zero, zero_div]
          have hpc := (hPcAxis p.1 hp.1).1
          rw [hp_eq, h0v]; linarith
        · have hp_eq : p = (p.1, Real.pi) := Prod.ext rfl hyπ
          have hπv : Ψc (p.1, Real.pi) = 0 := by dsimp [Ψc]; rw [Real.sin_pi, mul_zero, zero_div]
          have hpc := (hPcAxis p.1 hp.1).2
          rw [hp_eq, hπv]; linarith
      · intro p hp
        have hΨc2_p := hΨc_c2.contDiffAt (x := p)
        have hPc2_p := hPc2.contDiffAt (hO_oo.mem_nhds hp)
        have hdx_eq : dxConformal (fun q => Ψc q - Pc q) =ᶠ[𝓝 p]
            fun q => dxConformal Ψc q - dxConformal Pc q := by
          filter_upwards [hO_oo.mem_nhds hp] with q hq
          exact directional_sub_real (directions 0)
            ((hΨc_c2.contDiffAt (x := q)).differentiableAt (by decide))
            ((hPc2.contDiffAt (hO_oo.mem_nhds hq)).differentiableAt (by decide))
        have hdy_eq : dyConformal (fun q => Ψc q - Pc q) =ᶠ[𝓝 p]
            fun q => dyConformal Ψc q - dyConformal Pc q := by
          filter_upwards [hO_oo.mem_nhds hp] with q hq
          exact directional_sub_real (directions 1)
            ((hΨc_c2.contDiffAt (x := q)).differentiableAt (by decide))
            ((hPc2.contDiffAt (hO_oo.mem_nhds hq)).differentiableAt (by decide))
        have hlap_sub : conformalLaplacian μ (fun q => Ψc q - Pc q) p =
            conformalLaplacian μ Ψc p - conformalLaplacian μ Pc p := by
          unfold conformalLaplacian
          have hx : dxConformal (dxConformal (fun q => Ψc q - Pc q)) p =
              dxConformal (dxConformal Ψc) p - dxConformal (dxConformal Pc) p := by
            change directional (directions 0) _ p = _
            rw [directional_congr (directions 0) hdx_eq]
            exact directional_sub_real (directions 0)
              ((dir_contDiffAt_ac (k := 1) (directions 0) hΨc2_p).differentiableAt (by decide))
              ((dir_contDiffAt_ac (k := 1) (directions 0) hPc2_p).differentiableAt (by decide))
          have hy : dyConformal (dyConformal (fun q => Ψc q - Pc q)) p =
              dyConformal (dyConformal Ψc) p - dyConformal (dyConformal Pc) p := by
            change directional (directions 1) _ p = _
            rw [directional_congr (directions 1) hdy_eq]
            exact directional_sub_real (directions 1)
              ((dir_contDiffAt_ac (k := 1) (directions 1) hΨc2_p).differentiableAt (by decide))
              ((dir_contDiffAt_ac (k := 1) (directions 1) hPc2_p).differentiableAt (by decide))
          rw [hx, hy]; ring
        rw [hlap_sub, hΨc_harm p]
        linarith [hPcSup p hp]
    intro p hp; have h := hdiff_le p hp; dsimp only at h; linarith
  -- Upper bound `Pb p ≤ Φb p ≤ (2 / π) sin p.2 / sinh(μ p.1)` on `(0, π] × [0, π]`:
  have hPb_le_Φb : ∀ p ∈ Ioc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi,
      Pb p ≤ Φb p ∧ Φb p ≤ (2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1)) := by
    intro p₀ hp₀
    have hp₀_S_pos : 0 < Real.sinh (μ * p₀.1) := Real.sinh_pos_iff.mpr (mul_pos hμ hp₀.1.1)
    have hp₀_sin_nn : 0 ≤ Real.sin p₀.2 := Real.sin_nonneg_of_nonneg_of_le_pi hp₀.2.1 hp₀.2.2
    have hΦ_le_lin : Φb p₀ ≤ (2 / Real.pi) * (Real.sin p₀.2 / Real.sinh (μ * p₀.1)) := by
      dsimp only [Φb]
      have hu_nn : 0 ≤ Real.sin p₀.2 / Real.sinh (μ * p₀.1) :=
        div_nonneg hp₀_sin_nn hp₀_S_pos.le
      exact mul_le_mul_of_nonneg_left (harctan_le_self _ hu_nn) (by positivity)
    refine ⟨le_of_forall_pos_le_add fun δ hδ => ?_, hΦ_le_lin⟩
    let δ' : ℝ := min (δ / 2) (1 / 2)
    have hδ'_pos : 0 < δ' := lt_min (by positivity) (by norm_num)
    have hδ'_le_δ : δ' ≤ δ := le_trans (min_le_left _ _) (by linarith)
    have hδ'_lt_one : δ' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have h00_D : ((0, 0) : OrbitPlane) ∈ D := ⟨⟨le_refl 0, hpi_le⟩, ⟨le_refl 0, hpi_le⟩⟩
    have h0π_D : ((0, Real.pi) : OrbitPlane) ∈ D := ⟨⟨le_refl 0, hpi_le⟩, ⟨hpi_le, le_refl _⟩⟩
    rcases Metric.continuousOn_iff.mp hPbC (0, 0) h00_D δ' hδ'_pos with ⟨r₁, hr₁_pos, hr₁⟩
    rcases Metric.continuousOn_iff.mp hPbC (0, Real.pi) h0π_D δ' hδ'_pos with ⟨r₂, hr₂_pos, hr₂⟩
    let r : ℝ := min (min r₁ r₂) (Real.pi / 2)
    have hr_pos : 0 < r := lt_min (lt_min hr₁_pos hr₂_pos) (by positivity)
    have hr_le_r₁ : r ≤ r₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_le_r₂ : r ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_le_hpi : r ≤ Real.pi / 2 := min_le_right _ _
    let M : ℝ := Real.tan ((Real.pi / 2) * (1 - δ'))
    have hangle_pos : 0 < (Real.pi / 2) * (1 - δ') :=
      mul_pos (by positivity) (by linarith)
    have hangle_lt : (Real.pi / 2) * (1 - δ') < Real.pi / 2 := by
      nlinarith [Real.pi_pos, hδ'_pos]
    have hM_pos : 0 < M := Real.tan_pos_of_pos_of_lt_pi_div_two hangle_pos hangle_lt
    have hatan_M : Real.arctan M = (Real.pi / 2) * (1 - δ') :=
      Real.arctan_tan (by linarith [Real.pi_pos, hangle_pos]) hangle_lt
    have hsin_r2_pos : 0 < Real.sin (r / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    let τ : ℝ := Real.sin (r / 2) / (M + 1)
    have hτ_pos : 0 < τ := div_pos hsin_r2_pos (by positivity)
    have hsh_cont : Continuous (fun ε : ℝ => Real.sinh (μ * ε)) :=
      Real.continuous_sinh.comp (continuous_const.mul continuous_id)
    have hsh_at0 : ContinuousAt (fun ε : ℝ => Real.sinh (μ * ε)) 0 := hsh_cont.continuousAt
    rcases Metric.continuousAt_iff.mp hsh_at0 τ hτ_pos with ⟨η_x, hη_x_pos, hη_x⟩
    let ε : ℝ := (min (min (p₀.1 / 2) (r / 2)) η_x) / 2
    have hmin_pos : 0 < min (min (p₀.1 / 2) (r / 2)) η_x :=
      lt_min (lt_min (by linarith [hp₀.1.1]) (by positivity)) hη_x_pos
    have hε_pos : 0 < ε := half_pos hmin_pos
    have hε_lt_p₀ : ε < p₀.1 := by
      have : ε < p₀.1 / 2 := lt_of_lt_of_le (half_lt_self hmin_pos)
        (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [hp₀.1.1]
    have hε_lt_π : ε < Real.pi := lt_of_lt_of_le hε_lt_p₀ hp₀.1.2
    have hε_lt_r2 : ε < r / 2 := lt_of_lt_of_le (half_lt_self hmin_pos)
      (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε_lt_ηx : ε < η_x := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_right _ _)
    have hsh_ε_lt : Real.sinh (μ * ε) < τ := by
      have hd : dist ε 0 < η_x := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_ηx
      have h1 := hη_x hd
      rw [mul_zero, Real.sinh_zero, Real.dist_eq, sub_zero,
          abs_of_pos (Real.sinh_pos_iff.mpr (mul_pos hμ hε_pos))] at h1
      exact h1
    have hSub_pos : orbitRect ε Real.pi 0 Real.pi ⊆ Upos :=
      fun q hq => lt_of_lt_of_le hε_pos hq.1.1
    have hSub_D : orbitRect ε Real.pi 0 Real.pi ⊆ D :=
      fun q hq => ⟨⟨le_trans hε_pos.le hq.1.1, hq.1.2⟩, hq.2⟩
    have hp₀_in_ε : p₀ ∈ orbitRect ε Real.pi 0 Real.pi :=
      ⟨⟨hε_lt_p₀.le, hp₀.1.2⟩, hp₀.2⟩
    let Fdiff : OrbitPlane → ℝ := fun q => Pb q - (Φb q + δ')
    have hFdiff_C : ContinuousOn Fdiff (orbitRect ε Real.pi 0 Real.pi) :=
      (hPbC.mono hSub_D).sub ((hΦb_c2_pos.continuousOn.mono hSub_pos).add continuousOn_const)
    have hFdiff_2 : ContDiffOn ℝ 2 Fdiff (Ioo ε Real.pi ×ˢ Ioo 0 Real.pi) :=
      (hPb2.mono (fun q hq => ⟨⟨lt_trans hε_pos hq.1.1, hq.1.2⟩, hq.2⟩)).sub
        ((hΦb_c2_pos.mono (fun q hq => lt_trans hε_pos hq.1.1)).add contDiffOn_const)
    have hdiff_le : Fdiff p₀ ≤ 0 := by
      refine rect_subharmonic_le_zero (f := Fdiff) (μ := μ) hε_lt_π Real.pi_pos
        hFdiff_C hFdiff_2 ?_ ?_ p₀ hp₀_in_ε
      · intro q hq hb
        dsimp only [Fdiff]
        have hqD := hSub_D hq
        have hq_S_pos : 0 < Real.sinh (μ * q.1) :=
          Real.sinh_pos_iff.mpr (mul_pos hμ (hSub_pos hq))
        have hΦb_nn : 0 ≤ Φb q := by
          dsimp only [Φb]
          have hu_nn : 0 ≤ Real.sin q.2 / Real.sinh (μ * q.1) :=
            div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hq.2.1 hq.2.2) hq_S_pos.le
          have hat_nn : 0 ≤ Real.arctan (Real.sin q.2 / Real.sinh (μ * q.1)) := by
            rw [← Real.arctan_zero]; exact harctan_mono hu_nn
          exact mul_nonneg (by positivity) hat_nn
        rcases hb with hxε | hxπ | hy0 | hyπ
        · by_cases hy_low : q.2 ≤ r / 2
          · have hdist : dist q (0, 0) < r₁ := by
              rw [Prod.dist_eq]
              simp only [Real.dist_eq, sub_zero]
              rw [hxε, abs_of_pos hε_pos, abs_of_nonneg hq.2.1]
              have hm : max ε q.2 ≤ r / 2 := max_le hε_lt_r2.le hy_low
              linarith [hr_pos, hr_le_r₁]
            have h1 := hr₁ q hqD hdist
            rw [Real.dist_eq] at h1
            have hpb00 := (hPbAxis 0 ⟨le_refl 0, hpi_le⟩).1
            have hpb_lt : Pb q < δ' := by linarith [(abs_lt.mp h1).2, hpb00]
            linarith [hΦb_nn, hpb_lt]
          · by_cases hy_high : Real.pi - r / 2 ≤ q.2
            · have hdist : dist q (0, Real.pi) < r₂ := by
                rw [Prod.dist_eq]
                simp only [Real.dist_eq, sub_zero]
                rw [hxε, abs_of_pos hε_pos]
                have habs_y : |q.2 - Real.pi| ≤ r / 2 := by
                  rw [abs_le]; constructor <;> linarith [hq.2.2, hy_high]
                have hm : max ε |q.2 - Real.pi| ≤ r / 2 := max_le hε_lt_r2.le habs_y
                linarith [hr_pos, hr_le_r₂]
              have h1 := hr₂ q hqD hdist
              rw [Real.dist_eq] at h1
              have hpb0π := (hPbAxis 0 ⟨le_refl 0, hpi_le⟩).2
              have hpb_lt : Pb q < δ' := by linarith [(abs_lt.mp h1).2, hpb0π]
              linarith [hΦb_nn, hpb_lt]
            · push Not at hy_low hy_high
              have hsin_ge : Real.sin (r / 2) ≤ Real.sin q.2 := by
                by_cases hmid : q.2 ≤ Real.pi / 2
                · exact Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [Real.pi_pos, hr_pos]) hmid hy_low.le
                · push Not at hmid
                  rw [← Real.sin_pi_sub q.2]
                  exact Real.sin_le_sin_of_le_of_le_pi_div_two
                    (by linarith [Real.pi_pos, hr_pos]) (by linarith) (by linarith)
              have hsh_pos : 0 < Real.sinh (μ * ε) :=
                Real.sinh_pos_iff.mpr (mul_pos hμ hε_pos)
              have hM_le_quot : M ≤ Real.sin q.2 / Real.sinh (μ * ε) := by
                have h1 : (M + 1) * Real.sinh (μ * ε) ≤ Real.sin (r / 2) := by
                  have hlt := mul_lt_mul_of_pos_left hsh_ε_lt (by positivity : 0 < M + 1)
                  have heq : (M + 1) * τ = Real.sin (r / 2) := by
                    dsimp [τ]; exact mul_div_cancel₀ _ (by positivity)
                  linarith
                rw [le_div_iff₀ hsh_pos]
                nlinarith [h1, hsin_ge, hsh_pos]
              have hat_ge : (Real.pi / 2) * (1 - δ') ≤
                  Real.arctan (Real.sin q.2 / Real.sinh (μ * q.1)) := by
                rw [hxε, ← hatan_M]
                exact harctan_mono hM_le_quot
              have hΦ_ge : 1 ≤ Φb q + δ' := by
                dsimp only [Φb]
                have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
                have h1 : (2 / Real.pi) * ((Real.pi / 2) * (1 - δ')) + δ' = 1 := by
                  field_simp [hpi_ne]; ring
                have h2 : (2 / Real.pi) * ((Real.pi / 2) * (1 - δ')) ≤
                    (2 / Real.pi) * Real.arctan (Real.sin q.2 / Real.sinh (μ * q.1)) :=
                  mul_le_mul_of_nonneg_left hat_ge (by positivity)
                linarith
              linarith [hPb1 q hqD, hΦ_ge]
        · have hp_eq : q = (Real.pi, q.2) := Prod.ext hxπ rfl
          have hpb := hPbRight q.2 hq.2
          rw [← hp_eq] at hpb
          linarith [hpb, hΦb_nn, hδ'_pos]
        · have hp_eq : q = (q.1, 0) := Prod.ext rfl hy0
          have hpb := (hPbAxis q.1 hqD.1).1
          rw [← hp_eq] at hpb
          linarith [hpb, hΦb_nn, hδ'_pos]
        · have hp_eq : q = (q.1, Real.pi) := Prod.ext rfl hyπ
          have hpb := (hPbAxis q.1 hqD.1).2
          rw [← hp_eq] at hpb
          linarith [hpb, hΦb_nn, hδ'_pos]
      · intro q hq
        have hq_oo : q ∈ D_oo := ⟨⟨lt_trans hε_pos hq.1.1, hq.1.2⟩, hq.2⟩
        have hq_pos : 0 < q.1 := hq_oo.1.1
        have hPb2_q := hPb2.contDiffAt (hO_oo.mem_nhds hq_oo)
        have hΦ2_raw := hΦb_c2_pos.contDiffAt (hO_pos.mem_nhds hq_pos)
        have hdx_eq : dxConformal Fdiff =ᶠ[𝓝 q]
            fun pt => dxConformal Pb pt - dxConformal Φb pt := by
          filter_upwards [hO_oo.mem_nhds hq_oo] with pt hpt
          have hd1 := (hPb2.contDiffAt (hO_oo.mem_nhds hpt)).differentiableAt (by decide)
          have hd2 := (hΦb_c2_pos.contDiffAt (hO_pos.mem_nhds hpt.1.1)).differentiableAt (by decide)
          change directional (directions 0) (fun s => Pb s - (Φb s + δ')) pt = _
          rw [directional_sub_real (directions 0) hd1 (hd2.fun_add (differentiableAt_const _)),
              directional_add_real (directions 0) hd2 (differentiableAt_const _),
              directional_const, add_zero]
          rfl
        have hdy_eq : dyConformal Fdiff =ᶠ[𝓝 q]
            fun pt => dyConformal Pb pt - dyConformal Φb pt := by
          filter_upwards [hO_oo.mem_nhds hq_oo] with pt hpt
          have hd1 := (hPb2.contDiffAt (hO_oo.mem_nhds hpt)).differentiableAt (by decide)
          have hd2 := (hΦb_c2_pos.contDiffAt (hO_pos.mem_nhds hpt.1.1)).differentiableAt (by decide)
          change directional (directions 1) (fun s => Pb s - (Φb s + δ')) pt = _
          rw [directional_sub_real (directions 1) hd1 (hd2.fun_add (differentiableAt_const _)),
              directional_add_real (directions 1) hd2 (differentiableAt_const _),
              directional_const, add_zero]
          rfl
        have hlap_sub : conformalLaplacian μ Fdiff q =
            conformalLaplacian μ Pb q - conformalLaplacian μ Φb q := by
          unfold conformalLaplacian
          have hx : dxConformal (dxConformal Fdiff) q =
              dxConformal (dxConformal Pb) q - dxConformal (dxConformal Φb) q := by
            change directional (directions 0) _ q = _
            rw [directional_congr (directions 0) hdx_eq]
            exact directional_sub_real (directions 0)
              ((dir_contDiffAt_ac (k := 1) (directions 0) hPb2_q).differentiableAt (by decide))
              ((dir_contDiffAt_ac (k := 1) (directions 0) hΦ2_raw).differentiableAt (by decide))
          have hy : dyConformal (dyConformal Fdiff) q =
              dyConformal (dyConformal Pb) q - dyConformal (dyConformal Φb) q := by
            change directional (directions 1) _ q = _
            rw [directional_congr (directions 1) hdy_eq]
            exact directional_sub_real (directions 1)
              ((dir_contDiffAt_ac (k := 1) (directions 1) hPb2_q).differentiableAt (by decide))
              ((dir_contDiffAt_ac (k := 1) (directions 1) hΦ2_raw).differentiableAt (by decide))
          rw [hx, hy]; ring
        rw [hlap_sub, hΦb_harm q hq_pos, sub_zero]
        exact hPbSub q hq_oo
    dsimp only [Fdiff] at hdiff_le
    linarith [hdiff_le, hδ'_le_δ]
  refine ⟨hPb_le_Φb, hΨc_le_Pc, fun p hp => ?_⟩
  have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hp_ioc : p ∈ Ioc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi :=
    ⟨⟨hp.1.1, hp.1.2.le⟩, Ioo_subset_Icc_self hp.2⟩
  have hsh_x : 0 < Real.sinh (μ * p.1) := Real.sinh_pos_iff.mpr (mul_pos hμ hp.1.1)
  have hsh_π : 0 < Real.sinh (μ * Real.pi) := Real.sinh_pos_iff.mpr (mul_pos hμ Real.pi_pos)
  have hsn_y : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
  have hΨ_pos : 0 < Ψc p := div_pos (mul_pos hsh_x hsn_y) hsh_π
  have hPc_ge := hΨc_le_Pc p hpD
  have hPc_pos : 0 < Pc p := lt_of_lt_of_le hΨ_pos hPc_ge
  have hPb_le : Pb p ≤ (2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1)) :=
    le_trans (hPb_le_Φb p hp_ioc).1 (hPb_le_Φb p hp_ioc).2
  refine ⟨hPc_pos, ?_⟩
  have h1 : Pb p / Pc p ≤ ((2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1))) / Pc p :=
    div_le_div_of_nonneg_right hPb_le hPc_pos.le
  have h2 : ((2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1))) / Pc p ≤
      ((2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1))) / Ψc p :=
    div_le_div_of_nonneg_left (by positivity) hΨ_pos hPc_ge
  have h3 : ((2 / Real.pi) * (Real.sin p.2 / Real.sinh (μ * p.1))) / Ψc p =
      (2 / Real.pi) * Real.sinh (μ * Real.pi) / (Real.sinh (μ * p.1)) ^ 2 := by
    dsimp only [Ψc]
    have h1_ne := hsh_x.ne'
    have h2_ne := hsh_π.ne'
    have h3_ne := hsn_y.ne'
    field_simp [h1_ne, h2_ne, h3_ne]
  linarith [h1, h2, h3]

/-- **Theorem 36(a–b) — `(12, 5, 4, 1)` Four-Current Exact All-Edge/All-Corner Invariant and
Phase-Free Rational SOS Box Coercivity**. -/
public theorem fourCurrent_12_5_4_1_invariant_and_box_coercivity :
    (∀ (n2 : ℝ) (L Sz : ℂ),
      Complex.normSq L = n2 →
      Complex.normSq Sz = n2 →
      fourCurrentK11 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (359 / 20) * n2 ∧
      fourCurrentK22 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (1415 / 192) * n2 ∧
      4 * fourCurrentK11 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 *
          fourCurrentK22 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 -
        Complex.normSq (fourCurrentKappa 12 5 4 1 L Sz (starRingEnd ℂ Sz) 0) =
          (78365 / 192) * n2 ^ 2) ∧
    (∀ (n2 : ℝ) (L A C beta : ℂ),
      0 < n2 →
      Complex.normSq L ≤ n2 →
      Complex.normSq A ≤ (9 / 4) * n2 →
      Complex.normSq C ≤ (9 / 4) * n2 →
      Complex.normSq beta ≤ (1 / 4) * n2 →
      (1299 / 80) * n2 ≤ fourCurrentK11 12 5 4 1 n2 A C beta ∧
      (4431 / 768) * n2 ≤ fourCurrentK22 12 5 4 1 n2 A C beta ∧
      Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) ≤ (77841 / 256) * n2 ^ 2 ∧
      (361803 / 5120) * n2 ^ 2 ≤
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta -
          Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) ∧
      0 < fourCurrentK11 12 5 4 1 n2 A C beta ∧
      Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) <
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta) := by
  refine ⟨?_, ?_⟩
  · intro n2 L Sz hL hSz
    have hK11 : fourCurrentK11 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (359 / 20) * n2 := by
      unfold fourCurrentK11
      have h1 : (((12 / 2 - 4 : ℝ) : ℂ) * Sz - ((1 : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ Sz)) = Sz := by
        rw [RingHomCompTriple.comp_apply, RingHom.id_apply]
        norm_num; ring
      rw [h1, hSz, map_zero]
      ring
    have hK22 : fourCurrentK22 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (1415 / 192) * n2 := by
      unfold fourCurrentK22
      have h1 : (((5 / 2 - 1 : ℝ) : ℂ) * starRingEnd ℂ Sz - ((4 : ℝ) : ℂ) * starRingEnd ℂ Sz) =
          (-(5 / 2 : ℂ)) * starRingEnd ℂ Sz := by norm_num; ring
      have h2 : Complex.normSq ((-(5 / 2 : ℂ)) * starRingEnd ℂ Sz) = (25 / 4) * n2 := by
        rw [map_mul, Complex.normSq_conj, hSz]
        have hc : Complex.normSq (-(5 / 2 : ℂ)) = 25 / 4 := by
          norm_num [Complex.normSq_apply]
        rw [hc]
      rw [h1, h2, map_zero]
      ring
    have hκ : Complex.normSq (fourCurrentKappa 12 5 4 1 L Sz (starRingEnd ℂ Sz) 0) =
        121 * n2 ^ 2 := by
      unfold fourCurrentKappa
      have h1 : (1 / 2 : ℂ) * L *
          (((12 + 4 : ℝ) : ℂ) * starRingEnd ℂ Sz + ((5 + 1 : ℝ) : ℂ) * starRingEnd ℂ Sz) +
          starRingEnd ℂ (0 : ℂ) *
            (((5 / 4 - 1 : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ Sz) -
              ((12 / 4 - 4 : ℝ) : ℂ) * Sz) =
          (11 : ℂ) * L * starRingEnd ℂ Sz := by
        rw [map_zero, zero_mul, add_zero]
        norm_num; ring
      have hc : Complex.normSq (11 : ℂ) = 121 := by norm_num [Complex.normSq_apply]
      rw [h1, map_mul, map_mul, Complex.normSq_conj, hc, hL, hSz]
      ring
    refine ⟨hK11, hK22, ?_⟩
    rw [hK11, hK22, hκ]; ring
  · intro n2 L A C beta hn2 hL hA hC hB
    have hsos1 : Complex.normSq (((12 / 2 - 4 : ℝ) : ℂ) * A - ((1 : ℝ) : ℂ) * starRingEnd ℂ C) ≤
        6 * Complex.normSq A + 3 * Complex.normSq C := by
      have hnn : 0 ≤ (2 * A.re + 2 * C.re) ^ 2 + (2 * A.im - 2 * C.im) ^ 2 := by positivity
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    have hsos2 : Complex.normSq (((5 / 2 - 1 : ℝ) : ℂ) * C - ((4 : ℝ) : ℂ) * starRingEnd ℂ A) ≤
        (33 / 4) * Complex.normSq C + 22 * Complex.normSq A := by
      have hnn : 0 ≤ (C.re + A.re) ^ 2 + (C.im - A.im) ^ 2 := by positivity
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith
    have hK11 : (1299 / 80) * n2 ≤ fourCurrentK11 12 5 4 1 n2 A C beta := by
      unfold fourCurrentK11
      linarith [hsos1, hA, hC, hB]
    have hK22 : (4431 / 768) * n2 ≤ fourCurrentK22 12 5 4 1 n2 A C beta := by
      unfold fourCurrentK22
      linarith [hsos2, hA, hC, hB]
    let u₁ : ℂ := (1 / 2 : ℂ) * L *
      (((12 + 4 : ℝ) : ℂ) * starRingEnd ℂ A + ((5 + 1 : ℝ) : ℂ) * C)
    let u₂ : ℂ := starRingEnd ℂ beta *
      (((5 / 4 - 1 : ℝ) : ℂ) * starRingEnd ℂ C - ((12 / 4 - 4 : ℝ) : ℂ) * A)
    have hκ_eq : fourCurrentKappa 12 5 4 1 L A C beta = u₁ + u₂ := rfl
    have hu₁_bd : Complex.normSq u₁ ≤ (1089 / 4) * n2 ^ 2 := by
      have h1 : Complex.normSq
          ((1 / 2 : ℂ) * (((12 + 4 : ℝ) : ℂ) * starRingEnd ℂ A + ((5 + 1 : ℝ) : ℂ) * C)) ≤
          88 * Complex.normSq A + 33 * Complex.normSq C := by
        have hnn : 0 ≤ (A.re - C.re) ^ 2 + (A.im + C.im) ^ 2 := by positivity
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
        nlinarith
      have heq : u₁ = L * ((1 / 2 : ℂ) *
          (((12 + 4 : ℝ) : ℂ) * starRingEnd ℂ A + ((5 + 1 : ℝ) : ℂ) * C)) := by
        dsimp only [u₁]; ring
      rw [heq, map_mul]
      have h2 : Complex.normSq
          ((1 / 2 : ℂ) * (((12 + 4 : ℝ) : ℂ) * starRingEnd ℂ A + ((5 + 1 : ℝ) : ℂ) * C)) ≤
          (1089 / 4) * n2 := by linarith [h1, hA, hC]
      calc Complex.normSq L *
            Complex.normSq ((1 / 2 : ℂ) *
              (((12 + 4 : ℝ) : ℂ) * starRingEnd ℂ A + ((5 + 1 : ℝ) : ℂ) * C))
          ≤ n2 * ((1089 / 4) * n2) :=
            mul_le_mul hL h2 (Complex.normSq_nonneg _) hn2.le
        _ = (1089 / 4) * n2 ^ 2 := by ring
    have hu₂_bd : Complex.normSq u₂ ≤ (225 / 256) * n2 ^ 2 := by
      have h1 : Complex.normSq
          (((5 / 4 - 1 : ℝ) : ℂ) * starRingEnd ℂ C - ((12 / 4 - 4 : ℝ) : ℂ) * A) ≤
          (5 / 16) * Complex.normSq C + (5 / 4) * Complex.normSq A := by
        have hnn : 0 ≤ (C.re - A.re) ^ 2 + (C.im + A.im) ^ 2 := by positivity
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        nlinarith
      dsimp only [u₂]
      rw [map_mul, Complex.normSq_conj]
      have h2 : Complex.normSq
          (((5 / 4 - 1 : ℝ) : ℂ) * starRingEnd ℂ C - ((12 / 4 - 4 : ℝ) : ℂ) * A) ≤
          (225 / 64) * n2 := by linarith [h1, hA, hC]
      calc Complex.normSq beta *
            Complex.normSq
              (((5 / 4 - 1 : ℝ) : ℂ) * starRingEnd ℂ C - ((12 / 4 - 4 : ℝ) : ℂ) * A)
          ≤ ((1 / 4) * n2) * ((225 / 64) * n2) :=
            mul_le_mul hB h2 (Complex.normSq_nonneg _) (by positivity)
        _ = (225 / 256) * n2 ^ 2 := by ring
    have hu_sum : Complex.normSq (u₁ + u₂) ≤
        (93 / 88) * Complex.normSq u₁ + (93 / 5) * Complex.normSq u₂ := by
      have hnn : 0 ≤ (5 * u₁.re - 88 * u₂.re) ^ 2 + (5 * u₁.im - 88 * u₂.im) ^ 2 := by positivity
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
      nlinarith
    have hκ_bd : Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) ≤ (77841 / 256) * n2 ^ 2 := by
      rw [hκ_eq]
      linarith [hu_sum, hu₁_bd, hu₂_bd]
    have hProd : 4 * ((1299 / 80) * n2) * ((4431 / 768) * n2) ≤
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta := by
      have h1_nn : 0 ≤ (1299 / 80) * n2 := by positivity
      have hK11_nn : 0 ≤ fourCurrentK11 12 5 4 1 n2 A C beta := le_trans h1_nn hK11
      have h2_nn : 0 ≤ (4431 / 768) * n2 := by positivity
      have hm := mul_le_mul hK11 hK22 h2_nn hK11_nn
      linarith
    have hDet : (361803 / 5120) * n2 ^ 2 ≤
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta -
          Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) := by
      nlinarith [hProd, hκ_bd]
    have hK11_pos : 0 < fourCurrentK11 12 5 4 1 n2 A C beta :=
      lt_of_lt_of_le (by positivity) hK11
    have hDet_lt : Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) <
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta := by
      have : 0 < (361803 / 5120) * n2 ^ 2 := by positivity
      linarith [hDet, this]
    exact ⟨hK11, hK22, hκ_bd, hDet, hK11_pos, hDet_lt⟩

private theorem dzConformal_real_re_im (μ : ℝ) (f : OrbitPlane → ℝ) (p : OrbitPlane) :
    (dzConformal μ (fun q => (f q : ℂ)) p).re = (1 / 2) * (μ⁻¹ * dxConformal f p) ∧
    (dzConformal μ (fun q => (f q : ℂ)) p).im = -(1 / 2) * dyConformal f p := by
  have h0x : dxConformal (fun _ : OrbitPlane => (0 : ℝ)) p = 0 := by
    unfold dxConformal; simp [directional_const]
  have h0y : dyConformal (fun _ : OrbitPlane => (0 : ℝ)) p = 0 := by
    unfold dyConformal; simp [directional_const]
  rw [dzConformal_re, dzConformal_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, h0x, h0y]
  constructor <;> ring

private theorem div_ofReal_re_im (z : ℂ) (d : ℝ) :
    (z / (d : ℂ)).re = z.re / d ∧ (z / (d : ℂ)).im = z.im / d := by
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private theorem collar_area_grad_lower_algebra (μi cx cy rx_s ry_s : ℝ) :
    (3 / 4) * ((1 / 4) * (cx ^ 2 + cy ^ 2)) -
      3 * ((1 / 4) * (μi ^ 2 * rx_s ^ 2 + ry_s ^ 2)) ≤
      ((1 / 2) * (cx + μi * rx_s)) * ((1 / 2) * (cx + μi * rx_s)) +
        (-(1 / 2) * (cy + ry_s)) * (-(1 / 2) * (cy + ry_s)) := by
  have h : ((1 / 2) * (cx + μi * rx_s)) * ((1 / 2) * (cx + μi * rx_s)) +
      (-(1 / 2) * (cy + ry_s)) * (-(1 / 2) * (cy + ry_s)) -
      ((3 / 4) * ((1 / 4) * (cx ^ 2 + cy ^ 2)) -
        3 * ((1 / 4) * (μi ^ 2 * rx_s ^ 2 + ry_s ^ 2))) =
      (1 / 16) * ((cx + 4 * μi * rx_s) ^ 2 + (cy + 4 * ry_s) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 16 : ℝ) * ((cx + 4 * μi * rx_s) ^ 2 + (cy + 4 * ry_s) ^ 2) := by positivity
  linarith

private theorem collar_ratio_twist_upper_algebra (cx cy ax ay bx by_ : ℝ) :
    ((1 / 2) * (-cx + ax) + (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) *
        ((1 / 2) * (-cx + ax) + (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) +
      (-(1 / 2) * (cy + ay) + (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_))) *
        (-(1 / 2) * (cy + ay) + (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_))) ≤
      (9 / 8) * ((1 / 4) * (cx ^ 2 + cy ^ 2)) +
        18 * ((1 / 4) * (ax ^ 2 + ay ^ 2) + (1 / 4) * (by_ ^ 2 + bx ^ 2)) := by
  have h : (9 / 8) * ((1 / 4) * (cx ^ 2 + cy ^ 2)) +
      18 * ((1 / 4) * (ax ^ 2 + ay ^ 2) + (1 / 4) * (by_ ^ 2 + bx ^ 2)) -
      (((1 / 2) * (-cx + ax) + (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) *
          ((1 / 2) * (-cx + ax) + (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) +
        (-(1 / 2) * (cy + ay) + (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_))) *
          (-(1 / 2) * (cy + ay) + (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_)))) =
      (1 / 32) * ((cx + 8 * (ax + bx)) ^ 2 + (cy - 8 * (ay - by_)) ^ 2) +
        (9 / 4) * ((ax - bx) ^ 2 + (ay + by_) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 32 : ℝ) * ((cx + 8 * (ax + bx)) ^ 2 + (cy - 8 * (ay - by_)) ^ 2) +
      (9 / 4) * ((ax - bx) ^ 2 + (ay + by_) ^ 2) := by positivity
  linarith

private theorem collar_ratio_twist_minus_upper_algebra (cx cy ax ay bx by_ : ℝ) :
    ((1 / 2) * (-cx + ax) - (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) *
        ((1 / 2) * (-cx + ax) - (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) +
      (-(1 / 2) * (cy + ay) - (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_))) *
        (-(1 / 2) * (cy + ay) - (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_))) ≤
      (9 / 8) * ((1 / 4) * (cx ^ 2 + cy ^ 2)) +
        18 * ((1 / 4) * (ax ^ 2 + ay ^ 2) + (1 / 4) * (by_ ^ 2 + bx ^ 2)) := by
  have h : (9 / 8) * ((1 / 4) * (cx ^ 2 + cy ^ 2)) +
      18 * ((1 / 4) * (ax ^ 2 + ay ^ 2) + (1 / 4) * (by_ ^ 2 + bx ^ 2)) -
      (((1 / 2) * (-cx + ax) - (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) *
          ((1 / 2) * (-cx + ax) - (0 * ((1 / 2) * by_) - 1 * (-(1 / 2) * bx))) +
        (-(1 / 2) * (cy + ay) - (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_))) *
          (-(1 / 2) * (cy + ay) - (0 * (-(1 / 2) * bx) + 1 * ((1 / 2) * by_)))) =
      (1 / 32) * ((cx + 8 * (ax - bx)) ^ 2 + (cy - 8 * (ay + by_)) ^ 2) +
        (9 / 4) * ((ax + bx) ^ 2 + (ay - by_) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 32 : ℝ) * ((cx + 8 * (ax - bx)) ^ 2 + (cy - 8 * (ay + by_)) ^ 2) +
      (9 / 4) * ((ax + bx) ^ 2 + (ay - by_) ^ 2) := by positivity
  linarith

/-- **Theorem 36(c) — Unconditional `(12, 5, 4, 1)` Boundary-and-Corner Collar Coercivity on
`SmoothTwoHorizonConformalEinstein`**. -/
public theorem smoothTwoHorizon_fourCurrent_12_5_4_1_collar_coercivity
    {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ}
    (hS : SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam) :
    ∃ δ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∀ p ∈ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) \
          orbitRect δ (Real.pi - δ) δ (Real.pi - δ),
        let n2 := wirtingerCosmoWeightSq μ Λ U V a p
        let L := wirtingerAreaGrad μ U V p
        let A := coulombShearA μ U V Y lam p
        let C := coulombShearC μ U V Y lam p
        let beta := coulombBoostDrift μ V Y lam p
        0 < n2 ∧
        Complex.normSq L ≤ n2 ∧
        Complex.normSq A ≤ (9 / 4) * n2 ∧
        Complex.normSq C ≤ (9 / 4) * n2 ∧
        Complex.normSq beta ≤ (1 / 4) * n2 ∧
        (1299 / 80) * n2 ≤ fourCurrentK11 12 5 4 1 n2 A C beta ∧
        (361803 / 5120) * n2 ^ 2 ≤
          4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta -
            Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) := by
  rcases hS with ⟨hμ, hΛ, Ω, u₀, v₀, lam₀, jx₀, jy₀, hO, hSub,
    hu₀_c3, hv₀_c3, _ha_c3, hlam₀_c3, hjx_c1, hjy_c1, _hY_c3,
    hu₀_pos, hv₀_pos, hU_fac, hV_fac, hlam_fac, hjx_fac, hjy_fac,
    _, _, _, _, _, _, _, _, _, _, _, _⟩
  let D := orbitRect 0 Real.pi 0 Real.pi
  have hComp : IsCompact D := orbitRect_isCompact 0 Real.pi 0 Real.pi
  have hsin1_c3 : ContDiffOn ℝ 3 (fun q : OrbitPlane => Real.sin q.1) Ω :=
    (Real.contDiff_sin.comp contDiff_fst).contDiffOn
  have hsin2_c3 : ContDiffOn ℝ 3 (fun q : OrbitPlane => Real.sin q.2) Ω :=
    (Real.contDiff_sin.comp contDiff_snd).contDiffOn
  have hlam_c3 : ContDiffOn ℝ 3 lam Ω :=
    ((hsin1_c3.mul hsin2_c3).mul hlam₀_c3).congr fun q hq => hlam_fac q hq
  let rx_u : OrbitPlane → ℝ := fun q => dxConformal u₀ q / u₀ q
  let ry_u : OrbitPlane → ℝ := fun q => dyConformal u₀ q / u₀ q
  let rx_v : OrbitPlane → ℝ := fun q => dxConformal v₀ q / v₀ q
  let ry_v : OrbitPlane → ℝ := fun q => dyConformal v₀ q / v₀ q
  let RL_sq : OrbitPlane → ℝ := fun q =>
    (1 / 4) * (μ⁻¹ ^ 2 * (rx_u q + rx_v q) ^ 2 + (ry_u q + ry_v q) ^ 2)
  let RS_sq : OrbitPlane → ℝ := fun q =>
    (1 / 4) * (μ⁻¹ ^ 2 * (rx_v q - rx_u q) ^ 2 + (ry_v q - ry_u q) ^ 2)
  let jz_sq : OrbitPlane → ℝ := fun q =>
    (1 / 4) * (μ⁻¹ ^ 2 * (Real.sin q.1 * Real.sin q.2 * jx₀ q) ^ 2 + (Real.sin q.2 * jy₀ q) ^ 2)
  let beta_sq : OrbitPlane → ℝ := fun q =>
    (1 / 4) * ((μ⁻¹ * dxConformal lam q + Real.sin q.2 * jy₀ q) ^ 2 +
      (Real.sin q.1 * Real.sin q.2 * μ⁻¹ * jx₀ q - dyConformal lam q) ^ 2)
  have hrx_u_c : ContinuousOn rx_u D :=
    ((contDiffOn_dxConformal (k := 2) hO hu₀_c3).continuousOn.mono hSub).div
      (hu₀_c3.continuousOn.mono hSub) fun q hq => (hu₀_pos q hq).ne'
  have hry_u_c : ContinuousOn ry_u D :=
    ((contDiffOn_dyConformal (k := 2) hO hu₀_c3).continuousOn.mono hSub).div
      (hu₀_c3.continuousOn.mono hSub) fun q hq => (hu₀_pos q hq).ne'
  have hrx_v_c : ContinuousOn rx_v D :=
    ((contDiffOn_dxConformal (k := 2) hO hv₀_c3).continuousOn.mono hSub).div
      (hv₀_c3.continuousOn.mono hSub) fun q hq => (hv₀_pos q hq).ne'
  have hry_v_c : ContinuousOn ry_v D :=
    ((contDiffOn_dyConformal (k := 2) hO hv₀_c3).continuousOn.mono hSub).div
      (hv₀_c3.continuousOn.mono hSub) fun q hq => (hv₀_pos q hq).ne'
  have hlam_dx_c : ContinuousOn (dxConformal lam) D :=
    (contDiffOn_dxConformal (k := 2) hO hlam_c3).continuousOn.mono hSub
  have hlam_dy_c : ContinuousOn (dyConformal lam) D :=
    (contDiffOn_dyConformal (k := 2) hO hlam_c3).continuousOn.mono hSub
  have hs1_c : ContinuousOn (fun q : OrbitPlane => Real.sin q.1) D :=
    (Real.continuous_sin.comp continuous_fst).continuousOn
  have hs2_c : ContinuousOn (fun q : OrbitPlane => Real.sin q.2) D :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hjx_c : ContinuousOn jx₀ D := hjx_c1.continuousOn.mono hSub
  have hjy_c : ContinuousOn jy₀ D := hjy_c1.continuousOn.mono hSub
  let env_fn : OrbitPlane → ℝ := fun q =>
    1 + RL_sq q + RS_sq q + jz_sq q + beta_sq q + |lam₀ q|
  have henv_c : ContinuousOn env_fn D := by
    have h1 : ContinuousOn RL_sq D :=
      continuousOn_const.mul
        ((continuousOn_const.mul ((hrx_u_c.add hrx_v_c).pow 2)).add
          ((hry_u_c.add hry_v_c).pow 2))
    have h2 : ContinuousOn RS_sq D :=
      continuousOn_const.mul
        ((continuousOn_const.mul ((hrx_v_c.sub hrx_u_c).pow 2)).add
          ((hry_v_c.sub hry_u_c).pow 2))
    have h3 : ContinuousOn jz_sq D :=
      continuousOn_const.mul
        ((continuousOn_const.mul (((hs1_c.mul hs2_c).mul hjx_c).pow 2)).add
          ((hs2_c.mul hjy_c).pow 2))
    have h4 : ContinuousOn beta_sq D :=
      continuousOn_const.mul
        ((((continuousOn_const.mul hlam_dx_c).add (hs2_c.mul hjy_c)).pow 2).add
          (((((hs1_c.mul hs2_c).mul continuousOn_const).mul hjx_c).sub hlam_dy_c).pow 2))
    have h5 : ContinuousOn (fun q => |lam₀ q|) D :=
      continuous_abs.comp_continuousOn (hlam₀_c3.continuousOn.mono hSub)
    exact ((((continuousOn_const.add h1).add h2).add h3).add h4).add h5
  rcases hComp.exists_bound_of_continuousOn henv_c with ⟨C₀, hC₀⟩
  let M : ℝ := max C₀ 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_bd : ∀ q ∈ D,
      RL_sq q ≤ M ∧ RS_sq q ≤ M ∧ jz_sq q ≤ M ∧ beta_sq q ≤ M ∧ |lam₀ q| ≤ M := by
    intro q hq
    have h1 : env_fn q ≤ M := le_trans (le_abs_self _) (le_trans (hC₀ q hq) (le_max_left _ _))
    have hRL_nn : 0 ≤ RL_sq q := by dsimp [RL_sq]; positivity
    have hRS_nn : 0 ≤ RS_sq q := by dsimp [RS_sq]; positivity
    have hjz_nn : 0 ≤ jz_sq q := by dsimp [jz_sq]; positivity
    have hbt_nn : 0 ≤ beta_sq q := by dsimp [beta_sq]; positivity
    have hlm_nn : 0 ≤ |lam₀ q| := abs_nonneg _
    dsimp only [env_fn] at h1
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let c_μ : ℝ := (3 / 16) * min (μ⁻¹ ^ 2) 1
  have hc_μ_pos : 0 < c_μ :=
    mul_pos (by norm_num) (lt_min (sq_pos_of_ne_zero (inv_ne_zero hμ)) zero_lt_one)
  let δ : ℝ := min (min (1 / 2) (Real.pi / 4))
    (min (1 / (18 * M)) (Real.sqrt (c_μ / (200 * M))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have hδ_lt_hpi : δ < Real.pi / 2 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith [Real.pi_pos])
  have hδ_le_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le_18M : δ ≤ 1 / (18 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_sqrt : δ ≤ Real.sqrt (c_μ / (200 * M)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hδ2_le : δ ^ 2 ≤ c_μ / (200 * M) := by
    calc δ ^ 2 ≤ (Real.sqrt (c_μ / (200 * M))) ^ 2 :=
          pow_le_pow_left₀ hδ_pos.le hδ_le_sqrt 2
      _ = c_μ / (200 * M) := Real.sq_sqrt (by positivity)
  refine ⟨δ, ⟨hδ_pos, hδ_lt_hpi⟩, ?_⟩
  intro p hp_col
  rcases hp_col with ⟨hp_oo, hp_not_core⟩
  have hpD : p ∈ D := ⟨Ioo_subset_Icc_self hp_oo.1, Ioo_subset_Icc_self hp_oo.2⟩
  have hpΩ : p ∈ Ω := hSub hpD
  have hsn1_pos : 0 < Real.sin p.1 := Real.sin_pos_of_pos_of_lt_pi hp_oo.1.1 hp_oo.1.2
  have hsn2_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hp_oo.2.1 hp_oo.2.2
  have hUp_pos : 0 < U p := by rw [hU_fac p hpΩ]; exact mul_pos hsn1_pos (hu₀_pos p hpD)
  have hVp_pos : 0 < V p := by rw [hV_fac p hpΩ]; exact mul_pos hsn2_pos (hv₀_pos p hpD)
  have hU_dx : dxConformal U p / U p = Real.cos p.1 / Real.sin p.1 + rx_u p := by
    have hev : U =ᶠ[𝓝 p] fun r => Real.sin r.1 * u₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hpΩ) hU_fac
    have hs_d := (hsin1_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hu_d := (hu₀_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hdx : dxConformal U p = Real.cos p.1 * u₀ p + Real.sin p.1 * dxConformal u₀ p := by
      change directional (directions 0) U p = _
      rw [directional_congr (directions 0) hev, directional_mul_real (directions 0) hs_d hu_d]
      change dxConformal (fun r : OrbitPlane => Real.sin r.1) p * u₀ p +
        Real.sin p.1 * dxConformal u₀ p = _
      rw [dir_sin_fst_dx]
    rw [hdx, hU_fac p hpΩ]; dsimp only [rx_u]
    have hsne := hsn1_pos.ne'
    have hune := (hu₀_pos p hpD).ne'
    field_simp [hsne, hune]
  have hU_dy : dyConformal U p / U p = ry_u p := by
    have hev : U =ᶠ[𝓝 p] fun r => Real.sin r.1 * u₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hpΩ) hU_fac
    have hs_d := (hsin1_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hu_d := (hu₀_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hdy : dyConformal U p = Real.sin p.1 * dyConformal u₀ p := by
      change directional (directions 1) U p = _
      rw [directional_congr (directions 1) hev, directional_mul_real (directions 1) hs_d hu_d]
      change dyConformal (fun r : OrbitPlane => Real.sin r.1) p * u₀ p +
        Real.sin p.1 * dyConformal u₀ p = _
      rw [dir_sin_fst_dy]; ring
    rw [hdy, hU_fac p hpΩ]; dsimp only [ry_u]
    have hsne := hsn1_pos.ne'
    have hune := (hu₀_pos p hpD).ne'
    field_simp [hsne, hune]
  have hV_dx : dxConformal V p / V p = rx_v p := by
    have hev : V =ᶠ[𝓝 p] fun r => Real.sin r.2 * v₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hpΩ) hV_fac
    have hs_d := (hsin2_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hv_d := (hv₀_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hdx : dxConformal V p = Real.sin p.2 * dxConformal v₀ p := by
      change directional (directions 0) V p = _
      rw [directional_congr (directions 0) hev, directional_mul_real (directions 0) hs_d hv_d]
      change dxConformal (fun r : OrbitPlane => Real.sin r.2) p * v₀ p +
        Real.sin p.2 * dxConformal v₀ p = _
      rw [dir_sin_snd_dx]; ring
    rw [hdx, hV_fac p hpΩ]; dsimp only [rx_v]
    have hsne := hsn2_pos.ne'
    have hvne := (hv₀_pos p hpD).ne'
    field_simp [hsne, hvne]
  have hV_dy : dyConformal V p / V p = Real.cos p.2 / Real.sin p.2 + ry_v p := by
    have hev : V =ᶠ[𝓝 p] fun r => Real.sin r.2 * v₀ r :=
      Filter.eventually_of_mem (hO.mem_nhds hpΩ) hV_fac
    have hs_d := (hsin2_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hv_d := (hv₀_c3.contDiffAt (hO.mem_nhds hpΩ)).differentiableAt (by decide)
    have hdy : dyConformal V p = Real.cos p.2 * v₀ p + Real.sin p.2 * dyConformal v₀ p := by
      change directional (directions 1) V p = _
      rw [directional_congr (directions 1) hev, directional_mul_real (directions 1) hs_d hv_d]
      change dyConformal (fun r : OrbitPlane => Real.sin r.2) p * v₀ p +
        Real.sin p.2 * dyConformal v₀ p = _
      rw [dir_sin_snd_dy]
    rw [hdy, hV_fac p hpΩ]; dsimp only [ry_v]
    have hsne := hsn2_pos.ne'
    have hvne := (hv₀_pos p hpD).ne'
    field_simp [hsne, hvne]
  let cx : ℝ := μ⁻¹ * (Real.cos p.1 / Real.sin p.1)
  let cy : ℝ := Real.cos p.2 / Real.sin p.2
  let L₀_sq : ℝ := (1 / 4) * (cx ^ 2 + cy ^ 2)
  have hL_re_im :
      (wirtingerAreaGrad μ U V p).re = (1 / 2) * (cx + μ⁻¹ * (rx_u p + rx_v p)) ∧
      (wirtingerAreaGrad μ U V p).im = -(1 / 2) * (cy + (ry_u p + ry_v p)) := by
    unfold wirtingerAreaGrad
    simp only [Complex.add_re, Complex.add_im,
      (div_ofReal_re_im _ (U p)).1, (div_ofReal_re_im _ (U p)).2,
      (div_ofReal_re_im _ (V p)).1, (div_ofReal_re_im _ (V p)).2,
      (dzConformal_real_re_im μ U p).1, (dzConformal_real_re_im μ U p).2,
      (dzConformal_real_re_im μ V p).1, (dzConformal_real_re_im μ V p).2]
    have heqxU : (1 / 2) * (μ⁻¹ * dxConformal U p) / U p = (1 / 2) * (μ⁻¹ * (dxConformal U p / U p)) := by ring
    have heqyU : -(1 / 2) * dyConformal U p / U p = -(1 / 2) * (dyConformal U p / U p) := by ring
    have heqxV : (1 / 2) * (μ⁻¹ * dxConformal V p) / V p = (1 / 2) * (μ⁻¹ * (dxConformal V p / V p)) := by ring
    have heqyV : -(1 / 2) * dyConformal V p / V p = -(1 / 2) * (dyConformal V p / V p) := by ring
    rw [heqxU, heqyU, heqxV, heqyV, hU_dx, hU_dy, hV_dx, hV_dy]
    dsimp only [cx, cy]
    constructor <;> ring
  have hSz_re_im :
      (wirtingerRatioGrad μ U V p).re = (1 / 2) * (-cx + μ⁻¹ * (rx_v p - rx_u p)) ∧
      (wirtingerRatioGrad μ U V p).im = -(1 / 2) * (cy + (ry_v p - ry_u p)) := by
    unfold wirtingerRatioGrad
    simp only [Complex.sub_re, Complex.sub_im,
      (div_ofReal_re_im _ (U p)).1, (div_ofReal_re_im _ (U p)).2,
      (div_ofReal_re_im _ (V p)).1, (div_ofReal_re_im _ (V p)).2,
      (dzConformal_real_re_im μ U p).1, (dzConformal_real_re_im μ U p).2,
      (dzConformal_real_re_im μ V p).1, (dzConformal_real_re_im μ V p).2]
    have heqxU : (1 / 2) * (μ⁻¹ * dxConformal U p) / U p = (1 / 2) * (μ⁻¹ * (dxConformal U p / U p)) := by ring
    have heqyU : -(1 / 2) * dyConformal U p / U p = -(1 / 2) * (dyConformal U p / U p) := by ring
    have heqxV : (1 / 2) * (μ⁻¹ * dxConformal V p) / V p = (1 / 2) * (μ⁻¹ * (dxConformal V p / V p)) := by ring
    have heqyV : -(1 / 2) * dyConformal V p / V p = -(1 / 2) * (dyConformal V p / V p) := by ring
    rw [heqxU, heqyU, heqxV, heqyV, hU_dx, hU_dy, hV_dx, hV_dy]
    dsimp only [cx, cy]
    constructor <;> ring
  have hjz_re_im :
      (wirtingerTwist μ V Y p).re = (1 / 2) * (μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p)) ∧
      (wirtingerTwist μ V Y p).im = -(1 / 2) * (Real.sin p.2 * jy₀ p) := by
    unfold wirtingerTwist
    have hV2c : ((V p : ℂ) ^ 2) = (((V p) ^ 2 : ℝ) : ℂ) := by norm_cast
    rw [hV2c, (div_ofReal_re_im _ ((V p) ^ 2)).1, (div_ofReal_re_im _ ((V p) ^ 2)).2,
        (dzConformal_real_re_im μ Y p).1, (dzConformal_real_re_im μ Y p).2]
    have hx : (1 / 2) * (μ⁻¹ * dxConformal Y p) / (V p) ^ 2 =
        (1 / 2) * (μ⁻¹ * (dxConformal Y p / (V p) ^ 2)) := by ring
    have hy : -(1 / 2) * dyConformal Y p / (V p) ^ 2 =
        -(1 / 2) * (dyConformal Y p / (V p) ^ 2) := by ring
    rw [hx, hy, hjx_fac p hp_oo, hjy_fac p hp_oo]
    exact ⟨rfl, rfl⟩
  have hbeta_norm : Complex.normSq (coulombBoostDrift μ V Y lam p) = beta_sq p := by
    unfold coulombBoostDrift
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im,
      (dzConformal_real_re_im μ lam p).1, (dzConformal_real_re_im μ lam p).2,
      hjz_re_im.1, hjz_re_im.2]
    dsimp only [beta_sq]; ring
  rcases hM_bd p hpD with ⟨hRL_M, hRS_M, hjz_M, hbeta_M, hlam₀_M⟩
  have hL_low : (3 / 4) * L₀_sq - 3 * RL_sq p ≤ Complex.normSq (wirtingerAreaGrad μ U V p) := by
    rw [Complex.normSq_apply, hL_re_im.1, hL_re_im.2]
    exact collar_area_grad_lower_algebra μ⁻¹ cx cy (rx_u p + rx_v p) (ry_u p + ry_v p)
  have hSzj_up :
      Complex.normSq (wirtingerRatioGrad μ U V p + Complex.I * wirtingerTwist μ V Y p) ≤
        (9 / 8) * L₀_sq + 18 * (RS_sq p + jz_sq p) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, hSz_re_im.1, hSz_re_im.2, hjz_re_im.1, hjz_re_im.2]
    have hRS_eq : RS_sq p = (1 / 4) * ((μ⁻¹ * (rx_v p - rx_u p)) ^ 2 + (ry_v p - ry_u p) ^ 2) := by
      dsimp only [RS_sq]; ring
    have hjz_eq : jz_sq p = (1 / 4) * ((μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p)) ^ 2 +
        (Real.sin p.2 * jy₀ p) ^ 2) := by
      dsimp only [jz_sq]; ring
    rw [hRS_eq, hjz_eq]
    exact collar_ratio_twist_upper_algebra cx cy (μ⁻¹ * (rx_v p - rx_u p)) (ry_v p - ry_u p)
      (Real.sin p.2 * jy₀ p) (μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p))
  have hSzj_minus_up :
      Complex.normSq (wirtingerRatioGrad μ U V p - Complex.I * wirtingerTwist μ V Y p) ≤
        (9 / 8) * L₀_sq + 18 * (RS_sq p + jz_sq p) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, hSz_re_im.1, hSz_re_im.2, hjz_re_im.1, hjz_re_im.2]
    have hRS_eq : RS_sq p = (1 / 4) * ((μ⁻¹ * (rx_v p - rx_u p)) ^ 2 + (ry_v p - ry_u p) ^ 2) := by
      dsimp only [RS_sq]; ring
    have hjz_eq : jz_sq p = (1 / 4) * ((μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p)) ^ 2 +
        (Real.sin p.2 * jy₀ p) ^ 2) := by
      dsimp only [jz_sq]; ring
    rw [hRS_eq, hjz_eq]
    exact collar_ratio_twist_minus_upper_algebra cx cy (μ⁻¹ * (rx_v p - rx_u p)) (ry_v p - ry_u p)
      (Real.sin p.2 * jy₀ p) (μ⁻¹ * (Real.sin p.1 * Real.sin p.2 * jx₀ p))
  have hcollar_cases :
      (p.1 < δ ∨ Real.pi - δ < p.1) ∨ (p.2 < δ ∨ Real.pi - δ < p.2) := by
    dsimp only [orbitRect] at hp_not_core
    by_contra hneg
    push Not at hneg
    exact hp_not_core ⟨⟨hneg.1.1, hneg.1.2⟩, ⟨hneg.2.1, hneg.2.2⟩⟩
  have hcot_collar : ∀ t : ℝ, 0 < t → t < Real.pi → (t < δ ∨ Real.pi - δ < t) →
      0 < Real.sin t ∧ Real.sin t ≤ δ ∧ (3 / 4) / δ ^ 2 ≤ (Real.cos t / Real.sin t) ^ 2 := by
    intro t ht0 htπ htc
    have hst_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    have hst_le : Real.sin t ≤ δ := by
      rcases htc with h1 | h2
      · exact le_trans (Real.sin_le ht0.le) h1.le
      · rw [← Real.sin_pi_sub t]
        exact le_trans (Real.sin_le (by linarith)) (by linarith)
    have hst2_le : (Real.sin t) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ hst_pos.le hst_le 2
    have hδ2_quarter : δ ^ 2 ≤ 1 / 4 := by
      calc δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le_half 2
        _ = 1 / 4 := by norm_num
    have hcs2_ge : 3 / 4 ≤ (Real.cos t) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq t
      linarith [hst2_le, hδ2_quarter]
    have hquot_ge : (3 / 4) / δ ^ 2 ≤ (Real.cos t / Real.sin t) ^ 2 := by
      rw [div_pow]
      calc (3 / 4) / δ ^ 2 ≤ (3 / 4) / (Real.sin t) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (pow_pos hst_pos 2) hst2_le
        _ ≤ (Real.cos t) ^ 2 / (Real.sin t) ^ 2 :=
            div_le_div_of_nonneg_right hcs2_ge (sq_nonneg _)
    exact ⟨hst_pos, hst_le, hquot_ge⟩
  have hL₀_ge_200M : 200 * M ≤ L₀_sq ∧ Real.sin p.1 * Real.sin p.2 ≤ δ := by
    have hcμ_div : 200 * M ≤ c_μ / δ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hδ_pos 2)]
      have := mul_le_mul_of_nonneg_left hδ2_le (by positivity : 0 ≤ 200 * M)
      have hcancel : 200 * M * (c_μ / (200 * M)) = c_μ :=
        mul_div_cancel₀ _ (by positivity)
      linarith
    rcases hcollar_cases with hx_col | hy_col
    · rcases hcot_collar p.1 hp_oo.1.1 hp_oo.1.2 hx_col with ⟨_, hs1_δ, hcot1⟩
      have hs2_1 : Real.sin p.2 ≤ 1 := Real.sin_le_one p.2
      have hL₀_c : c_μ / δ ^ 2 ≤ L₀_sq := by
        dsimp only [L₀_sq, cx, c_μ]
        have h1 : min (μ⁻¹ ^ 2) 1 * ((3 / 4) / δ ^ 2) ≤
            μ⁻¹ ^ 2 * (Real.cos p.1 / Real.sin p.1) ^ 2 :=
          mul_le_mul (min_le_left _ _) hcot1 (by positivity) (sq_nonneg _)
        have h2 : 0 ≤ cy ^ 2 := sq_nonneg _
        have h3 : (μ⁻¹ * (Real.cos p.1 / Real.sin p.1)) ^ 2 =
            μ⁻¹ ^ 2 * (Real.cos p.1 / Real.sin p.1) ^ 2 := by ring
        have h4 : (1 / 4) * (min (μ⁻¹ ^ 2) 1 * ((3 / 4) / δ ^ 2)) =
            (3 / 16) * min (μ⁻¹ ^ 2) 1 / δ ^ 2 := by ring
        linarith
      exact ⟨le_trans hcμ_div hL₀_c, by calc Real.sin p.1 * Real.sin p.2 ≤ δ * 1 := mul_le_mul hs1_δ hs2_1 hsn2_pos.le hδ_pos.le
          _ = δ := mul_one δ⟩
    · rcases hcot_collar p.2 hp_oo.2.1 hp_oo.2.2 hy_col with ⟨_, hs2_δ, hcot2⟩
      have hs1_1 : Real.sin p.1 ≤ 1 := Real.sin_le_one p.1
      have hL₀_c : c_μ / δ ^ 2 ≤ L₀_sq := by
        dsimp only [L₀_sq, cy, c_μ]
        have h1 : min (μ⁻¹ ^ 2) 1 * ((3 / 4) / δ ^ 2) ≤
            1 * (Real.cos p.2 / Real.sin p.2) ^ 2 :=
          mul_le_mul (min_le_right _ _) hcot2 (by positivity) zero_le_one
        have h2 : 0 ≤ cx ^ 2 := sq_nonneg _
        have h4 : (1 / 4) * (min (μ⁻¹ ^ 2) 1 * ((3 / 4) / δ ^ 2)) =
            (3 / 16) * min (μ⁻¹ ^ 2) 1 / δ ^ 2 := by ring
        linarith
      exact ⟨le_trans hcμ_div hL₀_c, by calc Real.sin p.1 * Real.sin p.2 ≤ 1 * δ := mul_le_mul hs1_1 hs2_δ hsn2_pos.le zero_le_one
          _ = δ := one_mul δ⟩
  have hexp_lam_le : Real.exp (-(2 * lam p)) ≤ 5 / 4 ∧ Real.exp (2 * lam p) ≤ 5 / 4 := by
    have habs_lam : 2 * |lam p| ≤ 1 / 9 := by
      rw [hlam_fac p hpΩ, abs_mul, abs_of_pos (mul_pos hsn1_pos hsn2_pos)]
      have h1 : Real.sin p.1 * Real.sin p.2 * |lam₀ p| ≤ δ * M :=
        mul_le_mul hL₀_ge_200M.2 hlam₀_M (abs_nonneg _) hδ_pos.le
      have h2 : 2 * (δ * M) ≤ 2 * ((1 / (18 * M)) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le_18M hM_pos.le) (by norm_num)
      have h3 : 2 * ((1 / (18 * M)) * M) = 1 / 9 := by
        have hMne := hM_pos.ne'
        field_simp [hMne]; ring
      linarith
    have hexp_le_of_le : ∀ w : ℝ, w ≤ 1 / 9 → Real.exp w ≤ 5 / 4 := by
      intro w hw
      have h1 : (8 / 9 : ℝ) ≤ Real.exp (-w) := by
        linarith [Real.add_one_le_exp (-w), hw]
      have h2 : Real.exp w * Real.exp (-w) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 : (8 / 9) * Real.exp w ≤ Real.exp (-w) * Real.exp w :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos w).le
      linarith
    have habs2 : |2 * lam p| ≤ 1 / 9 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact habs_lam
    rcases abs_le.mp habs2 with ⟨hlow, hhigh⟩
    exact ⟨hexp_le_of_le _ (by linarith), hexp_le_of_le _ hhigh⟩
  let n2 := wirtingerCosmoWeightSq μ Λ U V a p
  let L := wirtingerAreaGrad μ U V p
  let A := coulombShearA μ U V Y lam p
  let C := coulombShearC μ U V Y lam p
  let beta := coulombBoostDrift μ V Y lam p
  have hn2_pos : 0 < n2 := by
    dsimp only [n2, wirtingerCosmoWeightSq]
    have : 0 < (Λ / 3) * Real.exp (2 * a p) := by positivity
    linarith [Complex.normSq_nonneg L]
  have hL_le_n2 : Complex.normSq L ≤ n2 := by
    dsimp only [n2, wirtingerCosmoWeightSq]
    have : 0 < (Λ / 3) * Real.exp (2 * a p) := by positivity
    linarith
  have hn2_ge_L₀ : (3 / 4) * L₀_sq - 3 * M ≤ n2 := by
    linarith [hL_le_n2, hL_low, hRL_M]
  have hA_le : Complex.normSq A ≤ (9 / 4) * n2 := by
    dsimp only [A, coulombShearA]
    rw [map_mul, Complex.normSq_ofReal, ← Real.exp_add]
    have h2l : -lam p + -lam p = -(2 * lam p) := by ring
    rw [h2l]
    have h1 : Real.exp (-(2 * lam p)) *
        Complex.normSq (wirtingerRatioGrad μ U V p + Complex.I * wirtingerTwist μ V Y p) ≤
        (5 / 4) * ((9 / 8) * L₀_sq + 18 * (M + M)) :=
      mul_le_mul hexp_lam_le.1
        (by linarith [hSzj_up, hRS_M, hjz_M])
        (Complex.normSq_nonneg _) (by norm_num)
    linarith [h1, hn2_ge_L₀, hL₀_ge_200M.1]
  have hC_le : Complex.normSq C ≤ (9 / 4) * n2 := by
    dsimp only [C, coulombShearC]
    rw [map_mul, Complex.normSq_ofReal, ← Real.exp_add]
    have h2l : lam p + lam p = 2 * lam p := by ring
    rw [h2l]
    have hconj_eq :
        Complex.normSq (starRingEnd ℂ (wirtingerRatioGrad μ U V p) +
          Complex.I * starRingEnd ℂ (wirtingerTwist μ V Y p)) =
        Complex.normSq (wirtingerRatioGrad μ U V p - Complex.I * wirtingerTwist μ V Y p) := by
      have : starRingEnd ℂ (wirtingerRatioGrad μ U V p - Complex.I * wirtingerTwist μ V Y p) =
          starRingEnd ℂ (wirtingerRatioGrad μ U V p) +
            Complex.I * starRingEnd ℂ (wirtingerTwist μ V Y p) := by
        simp
      rw [← this, Complex.normSq_conj]
    rw [hconj_eq]
    have h1 : Real.exp (2 * lam p) *
        Complex.normSq (wirtingerRatioGrad μ U V p - Complex.I * wirtingerTwist μ V Y p) ≤
        (5 / 4) * ((9 / 8) * L₀_sq + 18 * (M + M)) :=
      mul_le_mul hexp_lam_le.2
        (by linarith [hSzj_minus_up, hRS_M, hjz_M])
        (Complex.normSq_nonneg _) (by norm_num)
    linarith [h1, hn2_ge_L₀, hL₀_ge_200M.1]
  have hbeta_le : Complex.normSq beta ≤ (1 / 4) * n2 := by
    dsimp only [beta]
    rw [hbeta_norm]
    linarith [hbeta_M, hn2_ge_L₀, hL₀_ge_200M.1]
  rcases fourCurrent_12_5_4_1_invariant_and_box_coercivity.2
    n2 L A C beta hn2_pos hL_le_n2 hA_le hC_le hbeta_le with
    ⟨hK11, _, _, hDet, _, _⟩
  exact ⟨hn2_pos, hL_le_n2, hA_le, hC_le, hbeta_le, hK11, hDet⟩

/-- **Theorem 36 — Combined `(12, 5, 4, 1)` Four-Current All-Edge/All-Corner Invariant,
Phase-Free Rational SOS Box Coercivity, and Unconditional Boundary-Collar Localization**. -/
public theorem fourCurrent_12_5_4_1_box_and_collar_coercivity :
    (∀ (n2 : ℝ) (L Sz : ℂ),
      Complex.normSq L = n2 →
      Complex.normSq Sz = n2 →
      fourCurrentK11 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (359 / 20) * n2 ∧
      fourCurrentK22 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 = (1415 / 192) * n2 ∧
      4 * fourCurrentK11 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 *
          fourCurrentK22 12 5 4 1 n2 Sz (starRingEnd ℂ Sz) 0 -
        Complex.normSq (fourCurrentKappa 12 5 4 1 L Sz (starRingEnd ℂ Sz) 0) =
          (78365 / 192) * n2 ^ 2) ∧
    (∀ (n2 : ℝ) (L A C beta : ℂ),
      0 < n2 →
      Complex.normSq L ≤ n2 →
      Complex.normSq A ≤ (9 / 4) * n2 →
      Complex.normSq C ≤ (9 / 4) * n2 →
      Complex.normSq beta ≤ (1 / 4) * n2 →
      (1299 / 80) * n2 ≤ fourCurrentK11 12 5 4 1 n2 A C beta ∧
      (4431 / 768) * n2 ≤ fourCurrentK22 12 5 4 1 n2 A C beta ∧
      Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) ≤ (77841 / 256) * n2 ^ 2 ∧
      (361803 / 5120) * n2 ^ 2 ≤
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta -
          Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) ∧
      0 < fourCurrentK11 12 5 4 1 n2 A C beta ∧
      Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta) <
        4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta) ∧
    (∀ {μ Λ : ℝ} {U V a Y lam : OrbitPlane → ℝ},
      SmoothTwoHorizonConformalEinstein μ Λ U V a Y lam →
      ∃ δ ∈ Ioo (0 : ℝ) (Real.pi / 2),
        ∀ p ∈ (Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi) \
            orbitRect δ (Real.pi - δ) δ (Real.pi - δ),
          let n2 := wirtingerCosmoWeightSq μ Λ U V a p
          let L := wirtingerAreaGrad μ U V p
          let A := coulombShearA μ U V Y lam p
          let C := coulombShearC μ U V Y lam p
          let beta := coulombBoostDrift μ V Y lam p
          0 < n2 ∧
          Complex.normSq L ≤ n2 ∧
          Complex.normSq A ≤ (9 / 4) * n2 ∧
          Complex.normSq C ≤ (9 / 4) * n2 ∧
          Complex.normSq beta ≤ (1 / 4) * n2 ∧
          (1299 / 80) * n2 ≤ fourCurrentK11 12 5 4 1 n2 A C beta ∧
          (361803 / 5120) * n2 ^ 2 ≤
            4 * fourCurrentK11 12 5 4 1 n2 A C beta * fourCurrentK22 12 5 4 1 n2 A C beta -
              Complex.normSq (fourCurrentKappa 12 5 4 1 L A C beta)) :=
  ⟨fourCurrent_12_5_4_1_invariant_and_box_coercivity.1,
   fourCurrent_12_5_4_1_invariant_and_box_coercivity.2,
   fun hS => smoothTwoHorizon_fourCurrent_12_5_4_1_collar_coercivity hS⟩

end TruthMines.Results.KerrDeSitterUniqueness
end
