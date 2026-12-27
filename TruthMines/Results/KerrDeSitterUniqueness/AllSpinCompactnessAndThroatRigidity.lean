module

public import TruthMines.Results.KerrDeSitterUniqueness.Statement.Definitions
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import TruthMines.Results.KerrDeSitterUniqueness.LinearDiracAndAreaUniqueness
import TruthMines.Results.KerrDeSitterUniqueness.StaticAndConnectedRigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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

/-- Real Dirichlet harmonic uniqueness (`Δ_μ g = 0` on `(a₁, b₁) × (a₂, b₂)`, `g ∈ C⁰([a₁, b₁] × [a₂, b₂])`,
`g|_{∂D} = 0 ⟹ g ≡ 0`) via the strict subharmonic barrier `g_ε(x, y) = g(x, y) + ε (y - a₂)(y - b₂)`. -/
public theorem rect_dirichlet_harmonic_eq_zero
    {μ a₁ b₁ a₂ b₂ : ℝ} (_h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    {g : OrbitPlane → ℝ}
    (hCont : ContinuousOn g (orbitRect a₁ b₁ a₂ b₂))
    (hg2 : ContDiffOn ℝ 2 g (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hDir : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → g p = 0)
    (hHarm : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, conformalLaplacian μ g p = 0) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, g p = 0 := by
  let D := orbitRect a₁ b₁ a₂ b₂
  let D_oo := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO_oo : IsOpen D_oo := isOpen_Ioo.prod isOpen_Ioo
  have hComp : IsCompact D := orbitRect_isCompact a₁ b₁ a₂ b₂
  have hmax_nonpos : ∀ (f : OrbitPlane → ℝ),
      ContinuousOn f D → ContDiffOn ℝ 2 f D_oo →
      (∀ p ∈ D, (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → f p = 0) →
      (∀ p ∈ D_oo, conformalLaplacian μ f p = 0) →
      ∀ p ∈ D, f p ≤ 0 := by
    intro f hfC hf2 hfDir hfHarm p₀ hp₀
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
        dsimp only [fε]; rw [hf0]; nlinarith [hε_pos, hb_np]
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
    -- Compute `conformalLaplacian μ fε pₘ = conformalLaplacian μ f pₘ + 2 ε = 2 ε > 0`:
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
    rw [hLap_fε, hfHarm pₘ hpₘ_oo, hLap_b] at hLap_le
    linarith
  have hle := hmax_nonpos g hCont hg2 hDir hHarm
  have hneg_lap : ∀ p ∈ D_oo, conformalLaplacian μ (fun q => -g q) p = 0 := by
    intro p hp
    have hlap : conformalLaplacian μ (fun q => -g q) p = -conformalLaplacian μ g p := by
      unfold conformalLaplacian dxConformal dyConformal
      have hdn (v : OrbitPlane) (h : OrbitPlane → ℝ) :
          directional v (fun q => -h q) = fun q => -directional v h q := by
        funext q; exact dir_neg_ac v h q
      rw [hdn, hdn, hdn, hdn]; ring
    rw [hlap, hHarm p hp, neg_zero]
  have hge := hmax_nonpos (fun q => -g q) hCont.neg hg2.neg
    (fun p hp hb => by simp [hDir p hp hb]) hneg_lap
  intro p hp
  linarith [hle p hp, hge p hp]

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

end TruthMines.Results.KerrDeSitterUniqueness
end
