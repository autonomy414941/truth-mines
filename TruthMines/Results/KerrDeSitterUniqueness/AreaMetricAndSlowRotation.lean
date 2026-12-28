module

public import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Area-Metric `G₃ = V² h₂ + ρ² dθ²` Differential Identities, Monotonicity-Free Duhamel Gap Closure, Slow-Rotation Uniqueness, and Universal All-Spin Komar Bounds (Theorems 13–16)

Formalizes the PDE, geodesic-ODE, and scaling pillars of Theorems 13–16 for `N = 2`
stationary axisymmetric Einstein–de Sitter black holes (`Ric(g) = Λ g`, `Λ > 0`),
together with the new universal all-`J` cosmological Komar angular-momentum bound:

1. **Exact Bakry–Émery `N = 4` Weighted Ricci Identity & Quadratic-Form Lower Bound (`(R2)`)**:
   For `σ = -ln(U V)` on `(D, h₂ = e^{2a}(μ² dx² + dy²))`, proves that the self-dual Weyl
   real part `Re E` cancels identically between `K_{h₂} h₂` and `Hess_{h₂}(σ)`, expressing
   `Ric_σ^{N=4}(h₂) = K_{h₂} h₂ + Hess_{h₂}(σ) - (1/2) dσ ⊗ dσ` as an exact linear combination
   of `(conformalEqV, conformalEqU, conformalEqA, virasoroSym, virasoroIm)` plus
   `Λ h₂ - (1/2) (*j)² + (1/2) (d ln(V/U))²`, and proving the universal quadratic-form lower bound
   `Ric_σ^{N=4}(h₂)(v, v) ≥ (Λ - (1/2) |j|_{h₂}²) h₂(v, v)` across **all** `J` (`0` `Re E` hypothesis).
2. **Area-Metric Twist PDEs `(R6)` & `(R7)` and Interior Maximum Principle on `q = (Y - c) / V⁴`**:
   Proves the exact 2nd-order Fréchet identities for `η = (Y - c) / V²`, `η²`, and
   `q = (Y - c) / V⁴` (`div_μ(U V⁵ ∇q) = U V⁵ q (2 |j|_μ² + 4 Λ e^{2a})` modulo `(eq_V, eq_Y)`),
   and proves that `|q|` satisfies the global maximum principle on `[a₁, b₁] × [a₂, b₂]`.
3. **Monotonicity-Free Duhamel Geodesic Variation-of-Constants, Gap Closure `4 θ (1 + N_*) < 2/5`,
   and Non-Perturbative Slow-Rotation Threshold `|J| ≤ 10⁻²³ Λ³ min(A_b, A_c)⁴`**:
   Proves via two exact trigonometric Wronskians (`0` monotonicity assumption on `σ`) that
   `σ''(s) + ω² σ(s) ≥ 0` with `σ(0) = σ'(0) = 0` and `(ω ℓ)² ≤ 2` forces `σ ≥ 0` on `[0, ℓ]`
   and `(1 - (ω ℓ)² / 2) σ(ℓ) ≤ ℓ σ'(ℓ)`, derives the AM-GM `N_*` bound, closes the Theorem 16(a)
   arithmetic gap (`4 θ (1 + N_*) < 2/5` and `e^{2a} Re E ≥ -(127/100) n²` for `0 ≤ θ ≤ 1/100`),
   and connects Theorem 15's threshold `|J| ≤ 10⁻²³ Λ³ min(A_b, A_c)⁴` directly to Theorem 11's
   `E = 0`-free frame-defect coercivity (`c = (13/50) n² > 0`).
4. **Universal All-Spin Cosmological Komar Angular-Momentum Bound**:
   Cancels `d(p)` between Theorem 14(i) (`|j|_{ĥ} ≤ √48 / d`) and Theorem 14(iii) (`V² ≤ C₃ d`)
   right up to the polar axes (`|dY|_{ĥ} = V² |j|_{ĥ} ≤ 4 √3 C₃`), yielding
   `|J| ≤ (√3 π C₃² / (2 c₁)) Λ⁻¹` across **all** smooth `N = 2` solutions without assuming Type D.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Exact Bakry–Émery `N = 4` Weighted Ricci Identity `(R2)` (`Re E` Cancellation, All `J`) -/

private theorem dir_contDiffAt_am {k : ℕ} {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (v : OrbitPlane) (hf : ContDiffAt ℝ (k + 1 : ℕ) f p) :
    ContDiffAt ℝ k (directional v f) p := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ f) p :=
    hf.fderiv_right (m := k) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p h1

private theorem dx_dy_comm_am {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) :
    dxConformal (dyConformal f) p = dyConformal (dxConformal f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  unfold dxConformal dyConformal
  rw [hd (directions 0) (directions 1), hd (directions 1) (directions 0),
    hsym.eq (directions 0) (directions 1)]

private theorem dir_div_am (v : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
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

private theorem diffAt_div_am {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt

private theorem dir_log_pos_am (v : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hpos : 0 < f p) :
    directional v (fun q => Real.log (f q)) p = directional v f p / f p := by
  have hl : HasFDerivAt (fun q => Real.log (f q)) ((f p)⁻¹ • fderiv ℝ f p) p :=
    (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt p hf.hasFDerivAt
  unfold directional; rw [hl.fderiv]
  change (f p)⁻¹ * fderiv ℝ f p v = fderiv ℝ f p v / f p
  rw [div_eq_inv_mul]

private theorem bakry_emery_four_ricci_algebraic_xx
    {μ u v : ℝ} (hμ : μ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (Λ e2a ux uy vx0 vy0 yx yy ax ay uxx uyy vxx vyy axx ayy : ℝ) :
    -(μ ^ 2 * (μ⁻¹ ^ 2 * axx + ayy)) +
        (-((uxx * u - ux ^ 2) / u ^ 2 + (vxx * v - vx0 ^ 2) / v ^ 2) -
          ax * -(ux / u + vx0 / v) +
          μ ^ 2 * ay * -(uy / u + vy0 / v)) -
      (1 / 2) * (-(ux / u + vx0 / v)) ^ 2 -
      (μ ^ 2 * Λ * e2a - (1 / 2) * μ ^ 2 * (yy / v ^ 2) ^ 2 +
        (1 / 2) * (vx0 / v - ux / u) ^ 2) =
    -(μ ^ 2 / (2 * v)) *
        ((μ⁻¹ ^ 2 * vxx + vyy) +
          (μ⁻¹ ^ 2 * (ux * vx0) + uy * vy0) / u +
          (μ⁻¹ ^ 2 * (yx * yx) + yy * yy) / (2 * v ^ 3) +
          Λ * e2a * v) -
      (μ ^ 2 / (2 * u)) *
        ((μ⁻¹ ^ 2 * uxx + uyy) +
          (μ⁻¹ ^ 2 * (ux * vx0) + uy * vy0) / v -
          u * (μ⁻¹ ^ 2 * (yx * yx) + yy * yy) / (2 * v ^ 4) +
          Λ * e2a * u) -
      μ ^ 2 *
        ((μ⁻¹ ^ 2 * axx + ayy) -
          (μ⁻¹ ^ 2 * (ux * vx0) + uy * vy0) / (u * v) -
          (μ⁻¹ ^ 2 * (yx * yx) + yy * yy) / (4 * v ^ 4)) +
      (μ ^ 2 / (2 * u * v)) *
        ((u * vyy + v * uyy) -
          μ⁻¹ ^ 2 * (u * vxx + v * uxx) +
          2 * μ⁻¹ ^ 2 * (ux * v + u * vx0) * ax -
          2 * (uy * v + u * vy0) * ay -
          (u / (2 * v ^ 3)) * (μ⁻¹ ^ 2 * yx ^ 2 - yy ^ 2)) := by
  rw [inv_pow]
  field_simp [hμ, hu, hv]
  ring

private theorem bakry_emery_four_ricci_algebraic_yy
    {μ u v : ℝ} (hμ : μ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (Λ e2a ux uy vx0 vy0 yx yy ax ay uxx uyy vxx vyy axx ayy : ℝ) :
    -(μ⁻¹ ^ 2 * axx + ayy) +
        (-((uyy * u - uy ^ 2) / u ^ 2 + (vyy * v - vy0 ^ 2) / v ^ 2) +
          μ⁻¹ ^ 2 * ax * -(ux / u + vx0 / v) -
          ay * -(uy / u + vy0 / v)) -
      (1 / 2) * (-(uy / u + vy0 / v)) ^ 2 -
      (Λ * e2a - (1 / 2) * μ⁻¹ ^ 2 * (yx / v ^ 2) ^ 2 +
        (1 / 2) * (vy0 / v - uy / u) ^ 2) =
    -(1 / (2 * v)) *
        ((μ⁻¹ ^ 2 * vxx + vyy) +
          (μ⁻¹ ^ 2 * (ux * vx0) + uy * vy0) / u +
          (μ⁻¹ ^ 2 * (yx * yx) + yy * yy) / (2 * v ^ 3) +
          Λ * e2a * v) -
      (1 / (2 * u)) *
        ((μ⁻¹ ^ 2 * uxx + uyy) +
          (μ⁻¹ ^ 2 * (ux * vx0) + uy * vy0) / v -
          u * (μ⁻¹ ^ 2 * (yx * yx) + yy * yy) / (2 * v ^ 4) +
          Λ * e2a * u) -
      ((μ⁻¹ ^ 2 * axx + ayy) -
        (μ⁻¹ ^ 2 * (ux * vx0) + uy * vy0) / (u * v) -
        (μ⁻¹ ^ 2 * (yx * yx) + yy * yy) / (4 * v ^ 4)) -
      (1 / (2 * u * v)) *
        ((u * vyy + v * uyy) -
          μ⁻¹ ^ 2 * (u * vxx + v * uxx) +
          2 * μ⁻¹ ^ 2 * (ux * v + u * vx0) * ax -
          2 * (uy * v + u * vy0) * ay -
          (u / (2 * v ^ 3)) * (μ⁻¹ ^ 2 * yx ^ 2 - yy ^ 2)) := by
  rw [inv_pow]
  field_simp [hμ, hu, hv]
  ring

private theorem bakry_emery_four_ricci_algebraic_xy
    {μ u v : ℝ} (hμ : μ ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (ux uy vx0 vy0 yx yy ax ay uxy vxy : ℝ) :
    (-((uxy * u - uy * ux) / u ^ 2 + (vxy * v - vy0 * vx0) / v ^ 2) -
        ax * -(uy / u + vy0 / v) - ay * -(ux / u + vx0 / v) -
        (1 / 2) * (-(ux / u + vx0 / v) * -(uy / u + vy0 / v))) -
      ((1 / 2) * (yx / v ^ 2) * (yy / v ^ 2) +
        (1 / 2) * (vx0 / v - ux / u) * (vy0 / v - uy / u)) =
    -(μ / (2 * u * v)) *
      (μ⁻¹ *
        (2 * (u * vxy + v * uxy) -
          2 * (ux * v + u * vx0) * ay -
          2 * (uy * v + u * vy0) * ax +
          (u / v ^ 3) * yx * yy)) := by
  field_simp [hμ, hu, hv]
  ring

private theorem bakry_emery_four_ricci_algebraic_qform
    {μ v e2a : ℝ} (hμ : μ ≠ 0) (hv : v ≠ 0) (he2a : e2a ≠ 0)
    (Λ yx yy Sx Sy vx vy : ℝ) :
    let jx := yx / v ^ 2
    let jy := yy / v ^ 2
    ((μ ^ 2 * Λ * e2a - (1 / 2) * μ ^ 2 * jy ^ 2 + (1 / 2) * Sx ^ 2) * vx ^ 2 +
        2 * ((1 / 2) * jx * jy + (1 / 2) * Sx * Sy) * vx * vy +
        (Λ * e2a - (1 / 2) * μ⁻¹ ^ 2 * jx ^ 2 + (1 / 2) * Sy ^ 2) * vy ^ 2) -
      (Λ - (1 / 2) * (e2a⁻¹ * (μ⁻¹ ^ 2 * (yx * yx) + yy * yy) / v ^ 4)) *
        (e2a * (μ ^ 2 * vx ^ 2 + vy ^ 2)) =
    (1 / 2) * (jx * vx + jy * vy) ^ 2 + (1 / 2) * (Sx * vx + Sy * vy) ^ 2 := by
  dsimp only
  rw [inv_pow]
  field_simp [hμ, hv, he2a]
  ring

private theorem neg_log_prod_derivs
    {U V : OrbitPlane → ℝ} {Ωopen : Set OrbitPlane} {p : OrbitPlane}
    (hO : IsOpen Ωopen) (hp : p ∈ Ωopen)
    (hU2 : ContDiffOn ℝ 2 U Ωopen) (hV2 : ContDiffOn ℝ 2 V Ωopen)
    (hUV_pos : ∀ q ∈ Ωopen, 0 < U q ∧ 0 < V q) :
    let σ : OrbitPlane → ℝ := fun q => -Real.log (U q * V q)
    dxConformal σ p = -(dxConformal U p / U p + dxConformal V p / V p) ∧
    dyConformal σ p = -(dyConformal U p / U p + dyConformal V p / V p) ∧
    dxConformal (dxConformal σ) p =
      -((dxConformal (dxConformal U) p * U p - (dxConformal U p) ^ 2) / (U p) ^ 2 +
        (dxConformal (dxConformal V) p * V p - (dxConformal V p) ^ 2) / (V p) ^ 2) ∧
    dyConformal (dyConformal σ) p =
      -((dyConformal (dyConformal U) p * U p - (dyConformal U p) ^ 2) / (U p) ^ 2 +
        (dyConformal (dyConformal V) p * V p - (dyConformal V p) ^ 2) / (V p) ^ 2) ∧
    dxConformal (dyConformal σ) p =
      -((dxConformal (dyConformal U) p * U p - dyConformal U p * dxConformal U p) / (U p) ^ 2 +
        (dxConformal (dyConformal V) p * V p - dyConformal V p * dxConformal V p) / (V p) ^ 2) := by
  dsimp only
  set σ : OrbitPlane → ℝ := fun q => -Real.log (U q * V q)
  have hσ_dx_on : ∀ q ∈ Ωopen,
      dxConformal σ q = -(dxConformal U q / U q + dxConformal V q / V q) := by
    intro q hq
    have hnh := hO.mem_nhds hq
    have hdUq := (hU2.contDiffAt hnh).differentiableAt (by decide)
    have hdVq := (hV2.contDiffAt hnh).differentiableAt (by decide)
    have hUVq : 0 < U q * V q := mul_pos (hUV_pos q hq).1 (hUV_pos q hq).2
    have hneg : directional (directions 0) σ q =
        -directional (directions 0) (fun r => Real.log (U r * V r)) q := by
      dsimp only [σ]; unfold directional; rw [fderiv_fun_neg]; rfl
    unfold dxConformal
    rw [hneg, dir_log_pos_am (directions 0) (hdUq.fun_mul hdVq) hUVq,
      directional_mul_real (directions 0) hdUq hdVq]
    field_simp [(hUV_pos q hq).1.ne', (hUV_pos q hq).2.ne']
  have hσ_dy_on : ∀ q ∈ Ωopen,
      dyConformal σ q = -(dyConformal U q / U q + dyConformal V q / V q) := by
    intro q hq
    have hnh := hO.mem_nhds hq
    have hdUq := (hU2.contDiffAt hnh).differentiableAt (by decide)
    have hdVq := (hV2.contDiffAt hnh).differentiableAt (by decide)
    have hUVq : 0 < U q * V q := mul_pos (hUV_pos q hq).1 (hUV_pos q hq).2
    have hneg : directional (directions 1) σ q =
        -directional (directions 1) (fun r => Real.log (U r * V r)) q := by
      dsimp only [σ]; unfold directional; rw [fderiv_fun_neg]; rfl
    unfold dyConformal
    rw [hneg, dir_log_pos_am (directions 1) (hdUq.fun_mul hdVq) hUVq,
      directional_mul_real (directions 1) hdUq hdVq]
    field_simp [(hUV_pos q hq).1.ne', (hUV_pos q hq).2.ne']
  have hnh_p := hO.mem_nhds hp
  have hU2p := hU2.contDiffAt hnh_p
  have hV2p := hV2.contDiffAt hnh_p
  have hdU := hU2p.differentiableAt (by decide)
  have hdV := hV2p.differentiableAt (by decide)
  have hUp : U p ≠ 0 := (hUV_pos p hp).1.ne'
  have hVp : V p ≠ 0 := (hUV_pos p hp).2.ne'
  have hdxU : DifferentiableAt ℝ (dxConformal U) p :=
    (dir_contDiffAt_am (k := 1) (directions 0) hU2p).differentiableAt (by decide)
  have hdyU : DifferentiableAt ℝ (dyConformal U) p :=
    (dir_contDiffAt_am (k := 1) (directions 1) hU2p).differentiableAt (by decide)
  have hdxV : DifferentiableAt ℝ (dxConformal V) p :=
    (dir_contDiffAt_am (k := 1) (directions 0) hV2p).differentiableAt (by decide)
  have hdyV : DifferentiableAt ℝ (dyConformal V) p :=
    (dir_contDiffAt_am (k := 1) (directions 1) hV2p).differentiableAt (by decide)
  have hdUx : DifferentiableAt ℝ (fun q => dxConformal U q / U q) p := diffAt_div_am hdxU hdU hUp
  have hdUy : DifferentiableAt ℝ (fun q => dyConformal U q / U q) p := diffAt_div_am hdyU hdU hUp
  have hdVx : DifferentiableAt ℝ (fun q => dxConformal V q / V q) p := diffAt_div_am hdxV hdV hVp
  have hdVy : DifferentiableAt ℝ (fun q => dyConformal V q / V q) p := diffAt_div_am hdyV hdV hVp
  refine ⟨hσ_dx_on p hp, hσ_dy_on p hp, ?_, ?_, ?_⟩
  · have hev : dxConformal σ =ᶠ[𝓝 p]
        fun q => -(dxConformal U q / U q + dxConformal V q / V q) := by
      filter_upwards [hnh_p] with q hq using hσ_dx_on q hq
    change directional (directions 0) (dxConformal σ) p = _
    rw [directional_congr (directions 0) hev]
    have hneg : directional (directions 0)
        (fun q => -(dxConformal U q / U q + dxConformal V q / V q)) p =
      -directional (directions 0)
        (fun q => dxConformal U q / U q + dxConformal V q / V q) p := by
      unfold directional; rw [fderiv_fun_neg]; rfl
    rw [hneg, directional_add_real (directions 0) hdUx hdVx,
      dir_div_am (directions 0) hdxU hdU hUp, dir_div_am (directions 0) hdxV hdV hVp]
    simp only [dxConformal, sq]
  · have hev : dyConformal σ =ᶠ[𝓝 p]
        fun q => -(dyConformal U q / U q + dyConformal V q / V q) := by
      filter_upwards [hnh_p] with q hq using hσ_dy_on q hq
    change directional (directions 1) (dyConformal σ) p = _
    rw [directional_congr (directions 1) hev]
    have hneg : directional (directions 1)
        (fun q => -(dyConformal U q / U q + dyConformal V q / V q)) p =
      -directional (directions 1)
        (fun q => dyConformal U q / U q + dyConformal V q / V q) p := by
      unfold directional; rw [fderiv_fun_neg]; rfl
    rw [hneg, directional_add_real (directions 1) hdUy hdVy,
      dir_div_am (directions 1) hdyU hdU hUp, dir_div_am (directions 1) hdyV hdV hVp]
    simp only [dyConformal, sq]
  · have hev : dyConformal σ =ᶠ[𝓝 p]
        fun q => -(dyConformal U q / U q + dyConformal V q / V q) := by
      filter_upwards [hnh_p] with q hq using hσ_dy_on q hq
    change directional (directions 0) (dyConformal σ) p = _
    rw [directional_congr (directions 0) hev]
    have hneg : directional (directions 0)
        (fun q => -(dyConformal U q / U q + dyConformal V q / V q)) p =
      -directional (directions 0)
        (fun q => dyConformal U q / U q + dyConformal V q / V q) p := by
      unfold directional; rw [fderiv_fun_neg]; rfl
    rw [hneg, directional_add_real (directions 0) hdUy hdVy,
      dir_div_am (directions 0) hdyU hdU hUp, dir_div_am (directions 0) hdyV hdV hVp]
    rfl

/-- **Universal `(R2)` Bakry–Émery `N = 4` Weighted Ricci Identity and Quadratic-Form Lower Bound**:
For `σ(q) = -ln(U(q) V(q))` on an open set `Ωopen ⊆ OrbitPlane` (`μ ≠ 0`, `0 < U`, `0 < V`, `C²`
fields `U, V`), `Ric_σ^{N=4}(h₂) = K_{h₂} h₂ + Hess_{h₂}(σ) - (1/2) dσ ⊗ dσ` satisfies exact
2nd-order linear-combination identities in `(conformalEqV, conformalEqU, conformalEqA,
virasoroSym, virasoroIm)` where `Re E` cancels identically, and on solutions of those equations
satisfies the universal all-`J` quadratic-form bound
`Ric_σ^{N=4}(h₂)(v, v) ≥ (Λ - (1/2) |j|_{h₂}²) h₂(v, v)` for every `(vx, vy) ∈ ℝ²`. -/
theorem bakry_emery_four_ricci_identities_and_lower_bound
    {μ Λ : ℝ} (hμ : μ ≠ 0)
    {U V a Y : OrbitPlane → ℝ} {Ωopen : Set OrbitPlane} {p : OrbitPlane}
    (hO : IsOpen Ωopen) (hp : p ∈ Ωopen)
    (hU2 : ContDiffOn ℝ 2 U Ωopen) (hV2 : ContDiffOn ℝ 2 V Ωopen)
    (hUV_pos : ∀ q ∈ Ωopen, 0 < U q ∧ 0 < V q) :
    let σ : OrbitPlane → ℝ := fun q => -Real.log (U q * V q)
    let jx := dxConformal Y p / (V p) ^ 2
    let jy := dyConformal Y p / (V p) ^ 2
    let Sx := dxConformal V p / V p - dxConformal U p / U p
    let Sy := dyConformal V p / V p - dyConformal U p / U p
    (bakryEmeryFourRicciXX μ a σ p -
        (μ ^ 2 * Λ * Real.exp (2 * a p) - (1 / 2) * μ ^ 2 * jy ^ 2 + (1 / 2) * Sx ^ 2) =
      -(μ ^ 2 / (2 * V p)) * conformalEqV μ Λ U V a Y p -
        (μ ^ 2 / (2 * U p)) * conformalEqU μ Λ U V a Y p -
        μ ^ 2 * conformalEqA μ U V a Y p +
        (μ ^ 2 / (2 * U p * V p)) * virasoroSym μ U V a Y p) ∧
    (bakryEmeryFourRicciYY μ a σ p -
        (Λ * Real.exp (2 * a p) - (1 / 2) * μ⁻¹ ^ 2 * jx ^ 2 + (1 / 2) * Sy ^ 2) =
      -(1 / (2 * V p)) * conformalEqV μ Λ U V a Y p -
        (1 / (2 * U p)) * conformalEqU μ Λ U V a Y p -
        conformalEqA μ U V a Y p -
        (1 / (2 * U p * V p)) * virasoroSym μ U V a Y p) ∧
    (bakryEmeryFourRicciXY a σ p - ((1 / 2) * jx * jy + (1 / 2) * Sx * Sy) =
      -(μ / (2 * U p * V p)) * virasoroIm μ U V a Y p) ∧
    (conformalEqV μ Λ U V a Y p = 0 →
      conformalEqU μ Λ U V a Y p = 0 →
      conformalEqA μ U V a Y p = 0 →
      virasoroSym μ U V a Y p = 0 →
      virasoroIm μ U V a Y p = 0 →
      ∀ vx vy : ℝ,
        (Λ - (1 / 2) * (Real.exp (-(2 * a p)) * conformalDot μ Y Y p / (V p) ^ 4)) *
            (Real.exp (2 * a p) * (μ ^ 2 * vx ^ 2 + vy ^ 2)) ≤
          bakryEmeryFourRicciXX μ a σ p * vx ^ 2 +
            2 * bakryEmeryFourRicciXY a σ p * vx * vy +
            bakryEmeryFourRicciYY μ a σ p * vy ^ 2) := by
  dsimp only
  have hUp : U p ≠ 0 := (hUV_pos p hp).1.ne'
  have hVp : V p ≠ 0 := (hUV_pos p hp).2.ne'
  rcases neg_log_prod_derivs hO hp hU2 hV2 hUV_pos with
    ⟨hdx_σ, hdy_σ, hdxx_σ, hdyy_σ, hdxy_σ⟩
  set σ : OrbitPlane → ℝ := fun q => -Real.log (U q * V q)
  have hid_xx :
      bakryEmeryFourRicciXX μ a σ p -
          (μ ^ 2 * Λ * Real.exp (2 * a p) -
            (1 / 2) * μ ^ 2 * (dyConformal Y p / (V p) ^ 2) ^ 2 +
            (1 / 2) * (dxConformal V p / V p - dxConformal U p / U p) ^ 2) =
        -(μ ^ 2 / (2 * V p)) * conformalEqV μ Λ U V a Y p -
          (μ ^ 2 / (2 * U p)) * conformalEqU μ Λ U V a Y p -
          μ ^ 2 * conformalEqA μ U V a Y p +
          (μ ^ 2 / (2 * U p * V p)) * virasoroSym μ U V a Y p := by
    unfold bakryEmeryFourRicciXX conformalHessianXX
    rw [hdxx_σ, hdx_σ, hdy_σ]
    unfold conformalEqV conformalEqU conformalEqA virasoroSym conformalLaplacian conformalDot
    exact bakry_emery_four_ricci_algebraic_xx hμ hUp hVp Λ (Real.exp (2 * a p))
      (dxConformal U p) (dyConformal U p) (dxConformal V p) (dyConformal V p)
      (dxConformal Y p) (dyConformal Y p) (dxConformal a p) (dyConformal a p)
      (dxConformal (dxConformal U) p) (dyConformal (dyConformal U) p)
      (dxConformal (dxConformal V) p) (dyConformal (dyConformal V) p)
      (dxConformal (dxConformal a) p) (dyConformal (dyConformal a) p)
  have hid_yy :
      bakryEmeryFourRicciYY μ a σ p -
          (Λ * Real.exp (2 * a p) -
            (1 / 2) * μ⁻¹ ^ 2 * (dxConformal Y p / (V p) ^ 2) ^ 2 +
            (1 / 2) * (dyConformal V p / V p - dyConformal U p / U p) ^ 2) =
        -(1 / (2 * V p)) * conformalEqV μ Λ U V a Y p -
          (1 / (2 * U p)) * conformalEqU μ Λ U V a Y p -
          conformalEqA μ U V a Y p -
          (1 / (2 * U p * V p)) * virasoroSym μ U V a Y p := by
    unfold bakryEmeryFourRicciYY conformalHessianYY
    rw [hdyy_σ, hdx_σ, hdy_σ]
    unfold conformalEqV conformalEqU conformalEqA virasoroSym conformalLaplacian conformalDot
    exact bakry_emery_four_ricci_algebraic_yy hμ hUp hVp Λ (Real.exp (2 * a p))
      (dxConformal U p) (dyConformal U p) (dxConformal V p) (dyConformal V p)
      (dxConformal Y p) (dyConformal Y p) (dxConformal a p) (dyConformal a p)
      (dxConformal (dxConformal U) p) (dyConformal (dyConformal U) p)
      (dxConformal (dxConformal V) p) (dyConformal (dyConformal V) p)
      (dxConformal (dxConformal a) p) (dyConformal (dyConformal a) p)
  have hid_xy :
      bakryEmeryFourRicciXY a σ p -
          ((1 / 2) * (dxConformal Y p / (V p) ^ 2) * (dyConformal Y p / (V p) ^ 2) +
            (1 / 2) * (dxConformal V p / V p - dxConformal U p / U p) *
              (dyConformal V p / V p - dyConformal U p / U p)) =
        -(μ / (2 * U p * V p)) * virasoroIm μ U V a Y p := by
    unfold bakryEmeryFourRicciXY conformalHessianXY
    rw [hdxy_σ, hdx_σ, hdy_σ]
    unfold virasoroIm
    exact bakry_emery_four_ricci_algebraic_xy hμ hUp hVp
      (dxConformal U p) (dyConformal U p) (dxConformal V p) (dyConformal V p)
      (dxConformal Y p) (dyConformal Y p) (dxConformal a p) (dyConformal a p)
      (dxConformal (dyConformal U) p) (dxConformal (dyConformal V) p)
  refine ⟨hid_xx, hid_yy, hid_xy, fun heqV heqU heqA hvirS hvirI vx vy => ?_⟩
  have hxx : bakryEmeryFourRicciXX μ a σ p =
      μ ^ 2 * Λ * Real.exp (2 * a p) -
        (1 / 2) * μ ^ 2 * (dyConformal Y p / (V p) ^ 2) ^ 2 +
        (1 / 2) * (dxConformal V p / V p - dxConformal U p / U p) ^ 2 :=
    sub_eq_zero.mp (by rw [hid_xx, heqV, heqU, heqA, hvirS]; ring)
  have hyy : bakryEmeryFourRicciYY μ a σ p =
      Λ * Real.exp (2 * a p) -
        (1 / 2) * μ⁻¹ ^ 2 * (dxConformal Y p / (V p) ^ 2) ^ 2 +
        (1 / 2) * (dyConformal V p / V p - dyConformal U p / U p) ^ 2 :=
    sub_eq_zero.mp (by rw [hid_yy, heqV, heqU, heqA, hvirS]; ring)
  have hxy : bakryEmeryFourRicciXY a σ p =
      (1 / 2) * (dxConformal Y p / (V p) ^ 2) * (dyConformal Y p / (V p) ^ 2) +
        (1 / 2) * (dxConformal V p / V p - dxConformal U p / U p) *
          (dyConformal V p / V p - dyConformal U p / U p) :=
    sub_eq_zero.mp (by rw [hid_xy, hvirI]; ring)
  rw [hxx, hyy, hxy]
  unfold conformalDot
  rw [Real.exp_neg (2 * a p)]
  have hdiff := bakry_emery_four_ricci_algebraic_qform hμ hVp (Real.exp_pos (2 * a p)).ne'
    Λ (dxConformal Y p) (dyConformal Y p)
    (dxConformal V p / V p - dxConformal U p / U p)
    (dyConformal V p / V p - dyConformal U p / U p) vx vy
  exact sub_nonneg.mp (by rw [hdiff]; positivity)

/-! ### 2. Area-Metric Twist Identities `(R6)` & `(R7)` and Interior Maximum Principle on `q` -/

private theorem conformalDiv_expand_am (μ : ℝ) {w f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hw : DifferentiableAt ℝ w p) (hf : ContDiffAt ℝ 2 f p) :
    conformalDiv μ w f p = w p * conformalLaplacian μ f p + conformalDot μ w f p := by
  have hfx := (dir_contDiffAt_am (k := 1) (directions 0) hf).differentiableAt (by decide)
  have hfy := (dir_contDiffAt_am (k := 1) (directions 1) hf).differentiableAt (by decide)
  unfold conformalDiv conformalLaplacian conformalDot dxConformal dyConformal
  rw [directional_mul_real (directions 0) hw hfx,
    directional_mul_real (directions 1) hw hfy]
  ring

/-- **Area-Metric Twist PDEs `(R6)` and `(R7)` (All `J`)**:
For any `C²` fields `(U, V, Y)` at `p` (`U p ≠ 0`, `V p ≠ 0`) and constant `c ∈ ℝ`:
1. **`(R6)` Linear & Quadratic Identities**: `η = (Y - c) / V²` satisfies
   `Δ_ρ η - η (4 |dw|_{ĥ}² + |j|_{ĥ}² + 2 Λ V⁻²) = eq_Y / (U V e^{2a}) - 2 η eq_V / (V³ e^{2a})`,
   and when `eq_V = eq_Y = 0` (`0 < U p`, `0 < V p`),
   `(1 / 2) Δ_ρ(η²) ≥ (1 / 2) |j|_{ĥ}² + 2 Λ V⁻² η²`;
2. **`(R7)` Axis-Regular Twist Quotient Identity**: `q = (Y - c) / V⁴` satisfies
   `div_μ(U V⁵ ∇q) - U V⁵ q (2 |j|_μ² + 4 Λ e^{2a}) = V⁴ eq_Y - 4 U V⁴ q eq_V`. -/
theorem area_metric_r6_and_r7_twist_identities
    (μ Λ c : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU2 : ContDiffAt ℝ 2 U p) (hV2 : ContDiffAt ℝ 2 V p) (hY2 : ContDiffAt ℝ 2 Y p)
    (hUp : U p ≠ 0) (hVp : V p ≠ 0) :
    let η := areaMetricNormalizedTwistEta c V Y
    let q := areaMetricAxisTwistQuotientQ c V Y
    (areaMetricRhoLaplacian μ U V a η p -
        η p * (4 * (conformalDot μ V V p / ((V p) ^ 4 * Real.exp (2 * a p))) +
          conformalDot μ Y Y p / ((V p) ^ 6 * Real.exp (2 * a p)) +
          2 * Λ / (V p) ^ 2) =
      conformalEqY μ U V Y p / (U p * V p * Real.exp (2 * a p)) -
        2 * η p * conformalEqV μ Λ U V a Y p / ((V p) ^ 3 * Real.exp (2 * a p))) ∧
    (0 < U p → 0 < V p →
      conformalEqV μ Λ U V a Y p = 0 → conformalEqY μ U V Y p = 0 →
      (1 / 2) * (conformalDot μ Y Y p / ((V p) ^ 6 * Real.exp (2 * a p))) +
          2 * Λ * (η p) ^ 2 / (V p) ^ 2 ≤
        (1 / 2) * areaMetricRhoLaplacian μ U V a (fun r => (η r) ^ 2) p) ∧
    (conformalDiv μ (fun r => U r * (V r) ^ 5) q p -
        U p * (V p) ^ 5 * q p *
          (2 * (conformalDot μ Y Y p / (V p) ^ 4) + 4 * Λ * Real.exp (2 * a p)) =
      (V p) ^ 4 * conformalEqY μ U V Y p -
        4 * U p * (V p) ^ 4 * q p * conformalEqV μ Λ U V a Y p) := by
  dsimp only
  set η := areaMetricNormalizedTwistEta c V Y
  set q := areaMetricAxisTwistQuotientQ c V Y
  have hdU := hU2.differentiableAt (by decide)
  have hdV := hV2.differentiableAt (by decide)
  have hdY := hY2.differentiableAt (by decide)
  have he2a_ne : Real.exp (2 * a p) ≠ 0 := (Real.exp_pos _).ne'
  have hV2_ne : (V p) ^ 2 ≠ 0 := pow_ne_zero 2 hVp
  have hV3_ne : (V p) ^ 3 ≠ 0 := pow_ne_zero 3 hVp
  have hV4_ne : (V p) ^ 4 ≠ 0 := pow_ne_zero 4 hVp
  -- Expand eq_Y:
  have hwY_d : DifferentiableAt ℝ (fun r => U r / (V r) ^ 3) p :=
    diffAt_div_am hdU (hdV.fun_pow 3) hV3_ne
  have heqY_exp : conformalEqY μ U V Y p =
      (U p / (V p) ^ 3) * conformalLaplacian μ Y p +
        conformalDot μ (fun r => U r / (V r) ^ 3) Y p :=
    conformalDiv_expand_am μ hwY_d hY2
  have hdir_UV3 (v : OrbitPlane) :
      directional v (fun r => U r / (V r) ^ 3) p =
        (directional v U p * V p - 3 * U p * directional v V p) / (V p) ^ 4 := by
    rw [dir_div_am v hdU (hdV.fun_pow 3) hV3_ne]
    have hp3 : directional v (fun r => (V r) ^ 3) p = 3 * (V p) ^ 2 * directional v V p := by
      have hfn : (fun r => (V r) ^ 3) = fun r => (V r * V r) * V r := funext fun _ => by ring
      rw [hfn, directional_mul_real v (hdV.fun_mul hdV) hdV,
        directional_mul_real v hdV hdV]; ring
    rw [hp3]; field_simp [hVp]
  -- C² regularity and derivatives of η = (Y - c) / V²:
  have hη_c2 : ContDiffAt ℝ 2 η p :=
    (hY2.sub contDiffAt_const).div (hV2.pow 2) hV2_ne
  have hdir_η_ev (v : OrbitPlane) :
      directional v η =ᶠ[𝓝 p]
        fun r => (directional v Y r * V r - 2 * (Y r - c) * directional v V r) / (V r) ^ 3 := by
    filter_upwards [hY2.eventually (by norm_num), hV2.eventually (by norm_num),
      (hV2.continuousAt.eventually_ne hVp)] with r hYr hVr hVrne
    have hdYr := hYr.differentiableAt (by decide)
    have hdVr := hVr.differentiableAt (by decide)
    dsimp only [η]; unfold areaMetricNormalizedTwistEta
    rw [dir_div_am v (hdYr.fun_sub (differentiableAt_const c)) (hdVr.fun_pow 2)
      (pow_ne_zero 2 hVrne)]
    have hsub : directional v (fun z => Y z - c) r = directional v Y r := by
      rw [directional_sub_real v hdYr (differentiableAt_const c), directional_const, sub_zero]
    have hp2 : directional v (fun z => (V z) ^ 2) r = 2 * V r * directional v V r := by
      have hfn : (fun z => (V z) ^ 2) = fun z => V z * V z := funext fun _ => sq _
      rw [hfn, directional_mul_real v hdVr hdVr]; ring
    rw [hsub, hp2]; field_simp [hVrne]
  have hdir_η_p (v : OrbitPlane) :
      directional v η p =
        (directional v Y p * V p - 2 * (Y p - c) * directional v V p) / (V p) ^ 3 :=
    (hdir_η_ev v).self_of_nhds
  have hdir2_η (v : OrbitPlane)
      (hdvY : DifferentiableAt ℝ (directional v Y) p)
      (hdvV : DifferentiableAt ℝ (directional v V) p) :
      directional v (directional v η) p =
        ((directional v (directional v Y) p * V p + directional v Y p * directional v V p -
            (2 * directional v Y p * directional v V p +
              2 * (Y p - c) * directional v (directional v V) p)) * (V p) ^ 3 -
          (directional v Y p * V p - 2 * (Y p - c) * directional v V p) *
            (3 * (V p) ^ 2 * directional v V p)) / ((V p) ^ 3) ^ 2 := by
    rw [directional_congr v (hdir_η_ev v)]
    have hnum_d : DifferentiableAt ℝ
        (fun r => directional v Y r * V r - 2 * (Y r - c) * directional v V r) p :=
      (hdvY.fun_mul hdV).fun_sub
        (((differentiableAt_const 2).fun_mul (hdY.fun_sub (differentiableAt_const c))).fun_mul hdvV)
    rw [dir_div_am v hnum_d (hdV.fun_pow 3) hV3_ne,
      directional_sub_real v (hdvY.fun_mul hdV)
        (((differentiableAt_const 2).fun_mul (hdY.fun_sub (differentiableAt_const c))).fun_mul hdvV),
      directional_mul_real v hdvY hdV,
      directional_mul_real v
        ((differentiableAt_const 2).fun_mul (hdY.fun_sub (differentiableAt_const c))) hdvV,
      directional_mul_real v (differentiableAt_const 2) (hdY.fun_sub (differentiableAt_const c)),
      directional_const, zero_mul, zero_add,
      directional_sub_real v hdY (differentiableAt_const c), directional_const, sub_zero]
    have hp3 : directional v (fun r => (V r) ^ 3) p = 3 * (V p) ^ 2 * directional v V p := by
      have hfn : (fun r => (V r) ^ 3) = fun r => (V r * V r) * V r := funext fun _ => by ring
      rw [hfn, directional_mul_real v (hdV.fun_mul hdV) hdV,
        directional_mul_real v hdV hdV]; ring
    rw [hp3]
  have hdxV := (dir_contDiffAt_am (k := 1) (directions 0) hV2).differentiableAt (by decide)
  have hdyV := (dir_contDiffAt_am (k := 1) (directions 1) hV2).differentiableAt (by decide)
  have hdxY := (dir_contDiffAt_am (k := 1) (directions 0) hY2).differentiableAt (by decide)
  have hdyY := (dir_contDiffAt_am (k := 1) (directions 1) hY2).differentiableAt (by decide)
  have hR6 :
      areaMetricRhoLaplacian μ U V a η p -
          η p * (4 * (conformalDot μ V V p / ((V p) ^ 4 * Real.exp (2 * a p))) +
            conformalDot μ Y Y p / ((V p) ^ 6 * Real.exp (2 * a p)) +
            2 * Λ / (V p) ^ 2) =
        conformalEqY μ U V Y p / (U p * V p * Real.exp (2 * a p)) -
          2 * η p * conformalEqV μ Λ U V a Y p / ((V p) ^ 3 * Real.exp (2 * a p)) := by
    unfold areaMetricRhoLaplacian
    rw [conformalDiv_expand_am μ (hdU.fun_mul hdV) hη_c2, heqY_exp]
    unfold conformalEqV conformalLaplacian conformalDot dxConformal dyConformal
    rw [directional_mul_real (directions 0) hdU hdV,
      directional_mul_real (directions 1) hdU hdV,
      hdir_UV3 (directions 0), hdir_UV3 (directions 1),
      hdir2_η (directions 0) hdxY hdxV, hdir2_η (directions 1) hdyY hdyV,
      hdir_η_p (directions 0), hdir_η_p (directions 1)]
    dsimp only [η]; unfold areaMetricNormalizedTwistEta
    field_simp [hUp, hVp, he2a_ne]
    ring
  -- (R6_sq): Δ_ρ(η²) = 2 η Δ_ρ η + 2 e^{-2a} V⁻² |∇η|_μ²!
  have hR6_sq :
      0 < U p → 0 < V p →
      conformalEqV μ Λ U V a Y p = 0 → conformalEqY μ U V Y p = 0 →
      (1 / 2) * (conformalDot μ Y Y p / ((V p) ^ 6 * Real.exp (2 * a p))) +
          2 * Λ * (η p) ^ 2 / (V p) ^ 2 ≤
        (1 / 2) * areaMetricRhoLaplacian μ U V a (fun r => (η r) ^ 2) p := by
    intro hUpos hVpos heqV0 heqY0
    have hη_lap : areaMetricRhoLaplacian μ U V a η p =
        η p * (4 * (conformalDot μ V V p / ((V p) ^ 4 * Real.exp (2 * a p))) +
          conformalDot μ Y Y p / ((V p) ^ 6 * Real.exp (2 * a p)) +
          2 * Λ / (V p) ^ 2) := by
      have h := hR6; rw [heqV0, heqY0] at h
      simp only [zero_div, mul_zero, sub_zero] at h
      linarith
    have hη2_lap : areaMetricRhoLaplacian μ U V a (fun r => (η r) ^ 2) p =
        2 * η p * areaMetricRhoLaplacian μ U V a η p +
          2 * conformalDot μ η η p / ((V p) ^ 2 * Real.exp (2 * a p)) := by
      have hη_d := hη_c2.differentiableAt (by decide)
      have hdir_sq_ev (v : OrbitPlane) :
          directional v (fun r => (η r) ^ 2) =ᶠ[𝓝 p] fun r => 2 * η r * directional v η r := by
        filter_upwards [hη_c2.eventually (by norm_num)] with r hηr
        have hdr := hηr.differentiableAt (by decide)
        have hfn : (fun z => (η z) ^ 2) = fun z => η z * η z := funext fun _ => sq _
        rw [hfn, directional_mul_real v hdr hdr]; ring
      have hdxη := (dir_contDiffAt_am (k := 1) (directions 0) hη_c2).differentiableAt (by decide)
      have hdyη := (dir_contDiffAt_am (k := 1) (directions 1) hη_c2).differentiableAt (by decide)
      unfold areaMetricRhoLaplacian
      rw [conformalDiv_expand_am μ (hdU.fun_mul hdV) (hη_c2.pow 2),
        conformalDiv_expand_am μ (hdU.fun_mul hdV) hη_c2]
      unfold conformalLaplacian conformalDot dxConformal dyConformal
      rw [directional_congr (directions 0) (hdir_sq_ev (directions 0)),
        directional_congr (directions 1) (hdir_sq_ev (directions 1)),
        (hdir_sq_ev (directions 0)).self_of_nhds,
        (hdir_sq_ev (directions 1)).self_of_nhds,
        directional_mul_real (directions 0) ((differentiableAt_const 2).fun_mul hη_d) hdxη,
        directional_mul_real (directions 0) (differentiableAt_const 2) hη_d,
        directional_const, zero_mul, zero_add,
        directional_mul_real (directions 1) ((differentiableAt_const 2).fun_mul hη_d) hdyη,
        directional_mul_real (directions 1) (differentiableAt_const 2) hη_d,
        directional_const, zero_mul, zero_add]
      field_simp [hUp, hVp, he2a_ne]; ring
    rw [hη2_lap, hη_lap]
    unfold conformalDot dxConformal dyConformal
    rw [hdir_η_p (directions 0), hdir_η_p (directions 1)]
    dsimp only [η]; unfold areaMetricNormalizedTwistEta
    have hdiff :
        (1 / 2) *
          (2 * ((Y p - c) / (V p) ^ 2) *
              (((Y p - c) / (V p) ^ 2) *
                (4 * ((μ⁻¹ ^ 2 * (directional (directions 0) V p * directional (directions 0) V p) +
                      directional (directions 1) V p * directional (directions 1) V p) /
                    ((V p) ^ 4 * Real.exp (2 * a p))) +
                  (μ⁻¹ ^ 2 * (directional (directions 0) Y p * directional (directions 0) Y p) +
                      directional (directions 1) Y p * directional (directions 1) Y p) /
                    ((V p) ^ 6 * Real.exp (2 * a p)) +
                  2 * Λ / (V p) ^ 2)) +
            2 *
              (μ⁻¹ ^ 2 *
                  (((directional (directions 0) Y p * V p -
                        2 * (Y p - c) * directional (directions 0) V p) / (V p) ^ 3) *
                    ((directional (directions 0) Y p * V p -
                        2 * (Y p - c) * directional (directions 0) V p) / (V p) ^ 3)) +
                ((directional (directions 1) Y p * V p -
                      2 * (Y p - c) * directional (directions 1) V p) / (V p) ^ 3) *
                  ((directional (directions 1) Y p * V p -
                      2 * (Y p - c) * directional (directions 1) V p) / (V p) ^ 3)) /
              ((V p) ^ 2 * Real.exp (2 * a p))) -
        ((1 / 2) *
            ((μ⁻¹ ^ 2 * (directional (directions 0) Y p * directional (directions 0) Y p) +
                directional (directions 1) Y p * directional (directions 1) Y p) /
              ((V p) ^ 6 * Real.exp (2 * a p))) +
          2 * Λ * ((Y p - c) / (V p) ^ 2) ^ 2 / (V p) ^ 2) =
      ((1 / 2) *
          (μ⁻¹ ^ 2 *
              (directional (directions 0) Y p * V p -
                4 * (Y p - c) * directional (directions 0) V p) ^ 2 +
            (directional (directions 1) Y p * V p -
              4 * (Y p - c) * directional (directions 1) V p) ^ 2) +
        ((Y p - c) / V p) ^ 2 *
          (μ⁻¹ ^ 2 * (directional (directions 0) Y p) ^ 2 +
            (directional (directions 1) Y p) ^ 2)) /
        ((V p) ^ 8 * Real.exp (2 * a p)) := by
      field_simp [hVp, he2a_ne]; ring
    have hrhs_nn : 0 ≤
        ((1 / 2) *
            (μ⁻¹ ^ 2 *
                (directional (directions 0) Y p * V p -
                  4 * (Y p - c) * directional (directions 0) V p) ^ 2 +
              (directional (directions 1) Y p * V p -
                4 * (Y p - c) * directional (directions 1) V p) ^ 2) +
          ((Y p - c) / V p) ^ 2 *
            (μ⁻¹ ^ 2 * (directional (directions 0) Y p) ^ 2 +
              (directional (directions 1) Y p) ^ 2)) /
          ((V p) ^ 8 * Real.exp (2 * a p)) := by
      have hden_pos : 0 < (V p) ^ 8 * Real.exp (2 * a p) :=
        mul_pos (pow_pos hVpos 8) (Real.exp_pos _)
      positivity
    linarith
  -- (R7): div_μ(U V⁵ ∇q) identity!
  have hq_c2 : ContDiffAt ℝ 2 q p :=
    (hY2.sub contDiffAt_const).div (hV2.pow 4) hV4_ne
  have hdir_q_ev (v : OrbitPlane) :
      directional v q =ᶠ[𝓝 p]
        fun r => (directional v Y r * V r - 4 * (Y r - c) * directional v V r) / (V r) ^ 5 := by
    filter_upwards [hY2.eventually (by norm_num), hV2.eventually (by norm_num),
      (hV2.continuousAt.eventually_ne hVp)] with r hYr hVr hVrne
    have hdYr := hYr.differentiableAt (by decide)
    have hdVr := hVr.differentiableAt (by decide)
    dsimp only [q]; unfold areaMetricAxisTwistQuotientQ
    rw [dir_div_am v (hdYr.fun_sub (differentiableAt_const c)) (hdVr.fun_pow 4)
      (pow_ne_zero 4 hVrne)]
    have hsub : directional v (fun z => Y z - c) r = directional v Y r := by
      rw [directional_sub_real v hdYr (differentiableAt_const c), directional_const, sub_zero]
    have hp4 : directional v (fun z => (V z) ^ 4) r = 4 * (V r) ^ 3 * directional v V r := by
      have hfn : (fun z => (V z) ^ 4) = fun z => (V z * V z) * (V z * V z) :=
        funext fun _ => by ring
      rw [hfn, directional_mul_real v (hdVr.fun_mul hdVr) (hdVr.fun_mul hdVr),
        directional_mul_real v hdVr hdVr]; ring
    rw [hsub, hp4]; field_simp [hVrne]
  have hdir_q_p (v : OrbitPlane) :
      directional v q p =
        (directional v Y p * V p - 4 * (Y p - c) * directional v V p) / (V p) ^ 5 :=
    (hdir_q_ev v).self_of_nhds
  have hV5_ne : (V p) ^ 5 ≠ 0 := pow_ne_zero 5 hVp
  have hdir2_q (v : OrbitPlane)
      (hdvY : DifferentiableAt ℝ (directional v Y) p)
      (hdvV : DifferentiableAt ℝ (directional v V) p) :
      directional v (directional v q) p =
        ((directional v (directional v Y) p * V p + directional v Y p * directional v V p -
            (4 * directional v Y p * directional v V p +
              4 * (Y p - c) * directional v (directional v V) p)) * (V p) ^ 5 -
          (directional v Y p * V p - 4 * (Y p - c) * directional v V p) *
            (5 * (V p) ^ 4 * directional v V p)) / ((V p) ^ 5) ^ 2 := by
    rw [directional_congr v (hdir_q_ev v)]
    have hnum_d : DifferentiableAt ℝ
        (fun r => directional v Y r * V r - 4 * (Y r - c) * directional v V r) p :=
      (hdvY.fun_mul hdV).fun_sub
        (((differentiableAt_const 4).fun_mul (hdY.fun_sub (differentiableAt_const c))).fun_mul hdvV)
    rw [dir_div_am v hnum_d (hdV.fun_pow 5) hV5_ne,
      directional_sub_real v (hdvY.fun_mul hdV)
        (((differentiableAt_const 4).fun_mul (hdY.fun_sub (differentiableAt_const c))).fun_mul hdvV),
      directional_mul_real v hdvY hdV,
      directional_mul_real v
        ((differentiableAt_const 4).fun_mul (hdY.fun_sub (differentiableAt_const c))) hdvV,
      directional_mul_real v (differentiableAt_const 4) (hdY.fun_sub (differentiableAt_const c)),
      directional_const, zero_mul, zero_add,
      directional_sub_real v hdY (differentiableAt_const c), directional_const, sub_zero]
    have hp5 : directional v (fun r => (V r) ^ 5) p = 5 * (V p) ^ 4 * directional v V p := by
      have hfn : (fun r => (V r) ^ 5) = fun r => ((V r * V r) * (V r * V r)) * V r :=
        funext fun _ => by ring
      rw [hfn,
        directional_mul_real v ((hdV.fun_mul hdV).fun_mul (hdV.fun_mul hdV)) hdV,
        directional_mul_real v (hdV.fun_mul hdV) (hdV.fun_mul hdV),
        directional_mul_real v hdV hdV]; ring
    rw [hp5]
  have hR7 :
      conformalDiv μ (fun r => U r * (V r) ^ 5) q p -
          U p * (V p) ^ 5 * q p *
            (2 * (conformalDot μ Y Y p / (V p) ^ 4) + 4 * Λ * Real.exp (2 * a p)) =
        (V p) ^ 4 * conformalEqY μ U V Y p -
          4 * U p * (V p) ^ 4 * q p * conformalEqV μ Λ U V a Y p := by
    rw [conformalDiv_expand_am μ (hdU.fun_mul (hdV.fun_pow 5)) hq_c2, heqY_exp]
    unfold conformalEqV conformalLaplacian conformalDot dxConformal dyConformal
    have hdir_UV5 (v : OrbitPlane) :
        directional v (fun r => U r * (V r) ^ 5) p =
          directional v U p * (V p) ^ 5 + 5 * U p * (V p) ^ 4 * directional v V p := by
      rw [directional_mul_real v hdU (hdV.fun_pow 5)]
      have hp5 : directional v (fun r => (V r) ^ 5) p = 5 * (V p) ^ 4 * directional v V p := by
        have hfn : (fun r => (V r) ^ 5) = fun r => ((V r * V r) * (V r * V r)) * V r :=
          funext fun _ => by ring
        rw [hfn,
          directional_mul_real v ((hdV.fun_mul hdV).fun_mul (hdV.fun_mul hdV)) hdV,
          directional_mul_real v (hdV.fun_mul hdV) (hdV.fun_mul hdV),
          directional_mul_real v hdV hdV]; ring
      rw [hp5]; ring
    rw [hdir_UV5 (directions 0), hdir_UV5 (directions 1),
      hdir_UV3 (directions 0), hdir_UV3 (directions 1),
      hdir2_q (directions 0) hdxY hdxV, hdir2_q (directions 1) hdyY hdyV,
      hdir_q_p (directions 0), hdir_q_p (directions 1)]
    dsimp only [q]; unfold areaMetricAxisTwistQuotientQ
    field_simp [hUp, hVp]
    ring
  exact ⟨hR6, hR6_sq, hR7⟩

/-- **`(R7)` Interior Maximum Principle for `q = (Y - c) / V⁴`**:
For any continuous field `q` on `orbitRect a₁ b₁ a₂ b₂` (`a₁ < b₁`, `a₂ < b₂`, `0 < Λ`, `0 ≤ B`)
that is `C²` on `(a₁, b₁) × (a₂, b₂)` and solves
`div_μ(w ∇q) = w q (2 |j|_μ² + 4 Λ e^{2a})` (`0 < w`, `0 ≤ jSq`, `C¹` weight `w`) on
`(a₁, b₁) × (a₂, b₂)`, bounding `|q| ≤ B` on `∂(orbitRect a₁ b₁ a₂ b₂)` forces `|q p| ≤ B`
across the entire closed rectangle `orbitRect a₁ b₁ a₂ b₂`. -/
theorem area_metric_r7_quotient_max_principle
    (μ Λ : ℝ) {a₁ b₁ a₂ b₂ B : ℝ} (hΛ : 0 < Λ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (hB : 0 ≤ B)
    {w q a jSq : OrbitPlane → ℝ}
    (hq_cont : ContinuousOn q (orbitRect a₁ b₁ a₂ b₂))
    (hq_c2 : ContDiffOn ℝ 2 q (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hw_c1 : ContDiffOn ℝ 1 w (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hw_pos : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 < w p)
    (hj_nn : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ jSq p)
    (hBnd : ∀ p ∈ orbitRect a₁ b₁ a₂ b₂,
      (p.1 = a₁ ∨ p.1 = b₁ ∨ p.2 = a₂ ∨ p.2 = b₂) → |q p| ≤ B)
    (hPDE : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      conformalDiv μ w q p = w p * q p * (2 * jSq p + 4 * Λ * Real.exp (2 * a p))) :
    ∀ p ∈ orbitRect a₁ b₁ a₂ b₂, |q p| ≤ B := by
  let D := orbitRect a₁ b₁ a₂ b₂
  have hD_comp : IsCompact D := orbitRect_isCompact a₁ b₁ a₂ b₂
  have hD_ne : D.Nonempty := ⟨(a₁, a₂), ⟨⟨le_rfl, h₁.le⟩, ⟨le_rfl, h₂.le⟩⟩⟩
  have habs_cont : ContinuousOn (fun p => |q p|) D := continuous_abs.comp_continuousOn hq_cont
  rcases hD_comp.exists_isMaxOn hD_ne habs_cont with ⟨pₘ, hpₘD, hpₘMax⟩
  suffices hpm_le : |q pₘ| ≤ B from fun p hp => (hpₘMax hp).trans hpm_le
  by_contra hgt
  push Not at hgt
  have hnot_bnd : ¬ (pₘ.1 = a₁ ∨ pₘ.1 = b₁ ∨ pₘ.2 = a₂ ∨ pₘ.2 = b₂) := by
    intro hb; linarith [hBnd pₘ hpₘD hb]
  push Not at hnot_bnd
  have hpₘ_oo : pₘ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ :=
    ⟨⟨lt_of_le_of_ne hpₘD.1.1 (Ne.symm hnot_bnd.1), lt_of_le_of_ne hpₘD.1.2 hnot_bnd.2.1⟩,
     ⟨lt_of_le_of_ne hpₘD.2.1 (Ne.symm hnot_bnd.2.2.1), lt_of_le_of_ne hpₘD.2.2 hnot_bnd.2.2.2⟩⟩
  have hO_oo : IsOpen (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := isOpen_Ioo.prod isOpen_Ioo
  have hqpm_pos : 0 < |q pₘ| := lt_of_le_of_lt hB hgt
  let s : ℝ := if 0 ≤ q pₘ then 1 else -1
  let g : OrbitPlane → ℝ := fun r => s * q r
  have hg_pm : g pₘ = |q pₘ| := by
    dsimp only [g, s]
    split_ifs with hq0
    · rw [one_mul, abs_of_nonneg hq0]
    · push Not at hq0; rw [neg_one_mul, abs_of_neg hq0]
  have hs_abs : |s| = 1 := by
    dsimp only [s]; split_ifs <;> simp
  have hg_max : ∀ r ∈ D, g r ≤ g pₘ := by
    intro r hr
    rw [hg_pm]
    calc
      s * q r ≤ |s * q r| := le_abs_self _
      _ = |q r| := by rw [abs_mul, hs_abs, one_mul]
      _ ≤ |q pₘ| := hpₘMax hr
  have hg_c2 : ContDiffOn ℝ 2 g (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := contDiffOn_const.mul hq_c2
  have hgc_pm : ContDiffAt ℝ 2 g pₘ := hg_c2.contDiffAt (hO_oo.mem_nhds hpₘ_oo)
  let gx : ℝ → ℝ := fun t => g (t, pₘ.2)
  let gy : ℝ → ℝ := fun t => g (pₘ.1, t)
  have hgx_c2 : ContDiffAt ℝ 2 gx pₘ.1 := by
    have hpm : (pₘ.1, pₘ.2) = pₘ := Prod.mk.eta
    have hg_eta : ContDiffAt ℝ 2 g (pₘ.1, pₘ.2) := by rwa [hpm]
    exact ContDiffAt.comp (g := g) (f := fun t : ℝ => (t, pₘ.2)) pₘ.1 hg_eta
      (contDiff_fun_id.prodMk contDiff_const).contDiffAt
  have hgy_c2 : ContDiffAt ℝ 2 gy pₘ.2 := by
    have hpm : (pₘ.1, pₘ.2) = pₘ := Prod.mk.eta
    have hg_eta : ContDiffAt ℝ 2 g (pₘ.1, pₘ.2) := by rwa [hpm]
    exact ContDiffAt.comp (g := g) (f := fun t : ℝ => (pₘ.1, t)) pₘ.2 hg_eta
      (contDiff_const.prodMk contDiff_fun_id).contDiffAt
  have hx_test : deriv gx pₘ.1 = 0 ∧ deriv (deriv gx) pₘ.1 ≤ 0 :=
    deriv_zero_and_second_deriv_nonpos_of_interior_max
      hpₘ_oo.1.1 hpₘ_oo.1.2 hgx_c2
      (fun t ht => by dsimp only [gx]; simpa only [Prod.mk.eta] using hg_max (t, pₘ.2) ⟨ht, hpₘD.2⟩)
  have hy_test : deriv gy pₘ.2 = 0 ∧ deriv (deriv gy) pₘ.2 ≤ 0 :=
    deriv_zero_and_second_deriv_nonpos_of_interior_max
      hpₘ_oo.2.1 hpₘ_oo.2.2 hgy_c2
      (fun t ht => by dsimp only [gy]; simpa only [Prod.mk.eta] using hg_max (pₘ.1, t) ⟨hpₘD.1, ht⟩)
  have hgx_d1_ev : deriv gx =ᶠ[𝓝 pₘ.1] fun t => dxConformal g (t, pₘ.2) := by
    have hopen_x : IsOpen {t : ℝ | (t, pₘ.2) ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂} :=
      hO_oo.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen_x.mem_nhds hpₘ_oo] with t ht
    exact (hasDerivAt_slice_first
      ((hg_c2.contDiffAt (hO_oo.mem_nhds ht)).differentiableAt (by decide))).deriv
  have hgy_d1_ev : deriv gy =ᶠ[𝓝 pₘ.2] fun t => dyConformal g (pₘ.1, t) := by
    have hopen_y : IsOpen {t : ℝ | (pₘ.1, t) ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂} :=
      hO_oo.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hopen_y.mem_nhds hpₘ_oo] with t ht
    exact (hasDerivAt_slice_second
      ((hg_c2.contDiffAt (hO_oo.mem_nhds ht)).differentiableAt (by decide))).deriv
  have hdxg0 : dxConformal g pₘ = 0 := by
    have h := hgx_d1_ev.self_of_nhds; dsimp only at h; rw [Prod.mk.eta] at h
    linarith [hx_test.1]
  have hdyg0 : dyConformal g pₘ = 0 := by
    have h := hgy_d1_ev.self_of_nhds; dsimp only at h; rw [Prod.mk.eta] at h
    linarith [hy_test.1]
  have hdxx_le : dxConformal (dxConformal g) pₘ ≤ 0 := by
    have hd2 := hgx_d1_ev.deriv_eq
    have hdx_diff : DifferentiableAt ℝ (dxConformal g) (pₘ.1, pₘ.2) := by
      rw [Prod.mk.eta]
      exact ((contDiffOn_dxConformal (k := 1) hO_oo hg_c2).contDiffAt
        (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
    have hsl := (hasDerivAt_slice_first hdx_diff).deriv
    rw [Prod.mk.eta] at hsl; linarith [hx_test.2]
  have hdyy_le : dyConformal (dyConformal g) pₘ ≤ 0 := by
    have hd2 := hgy_d1_ev.deriv_eq
    have hdy_diff : DifferentiableAt ℝ (dyConformal g) (pₘ.1, pₘ.2) := by
      rw [Prod.mk.eta]
      exact ((contDiffOn_dyConformal (k := 1) hO_oo hg_c2).contDiffAt
        (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)
    have hsl := (hasDerivAt_slice_second hdy_diff).deriv
    rw [Prod.mk.eta] at hsl; linarith [hy_test.2]
  have hLap_g_le : conformalLaplacian μ g pₘ ≤ 0 := by
    unfold conformalLaplacian
    have : μ⁻¹ ^ 2 * dxConformal (dxConformal g) pₘ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hdxx_le
    linarith
  have hs_ne : s ≠ 0 := by
    dsimp only [s]; split_ifs <;> norm_num
  have hqc_pm : ContDiffAt ℝ 2 q pₘ := hq_c2.contDiffAt (hO_oo.mem_nhds hpₘ_oo)
  have hqd_pm : DifferentiableAt ℝ q pₘ := hqc_pm.differentiableAt (by decide)
  have hdxq0 : dxConformal q pₘ = 0 := by
    have : dxConformal g pₘ = s * dxConformal q pₘ := by
      dsimp only [g]; unfold dxConformal
      rw [directional_mul_real (directions 0) (differentiableAt_const s) hqd_pm, directional_const]
      ring
    rw [hdxg0] at this; exact (mul_eq_zero.mp this.symm).resolve_left hs_ne
  have hdyq0 : dyConformal q pₘ = 0 := by
    have : dyConformal g pₘ = s * dyConformal q pₘ := by
      dsimp only [g]; unfold dyConformal
      rw [directional_mul_real (directions 1) (differentiableAt_const s) hqd_pm, directional_const]
      ring
    rw [hdyg0] at this; exact (mul_eq_zero.mp this.symm).resolve_left hs_ne
  have hLap_g_eq : conformalLaplacian μ g pₘ = s * conformalLaplacian μ q pₘ := by
    have hdx_ev : dxConformal g =ᶠ[𝓝 pₘ] fun r => s * dxConformal q r := by
      filter_upwards [hO_oo.mem_nhds hpₘ_oo] with r hr
      dsimp only [g]; unfold dxConformal
      rw [directional_mul_real (directions 0) (differentiableAt_const s)
        ((hq_c2.contDiffAt (hO_oo.mem_nhds hr)).differentiableAt (by decide)), directional_const]
      ring
    have hdy_ev : dyConformal g =ᶠ[𝓝 pₘ] fun r => s * dyConformal q r := by
      filter_upwards [hO_oo.mem_nhds hpₘ_oo] with r hr
      dsimp only [g]; unfold dyConformal
      rw [directional_mul_real (directions 1) (differentiableAt_const s)
        ((hq_c2.contDiffAt (hO_oo.mem_nhds hr)).differentiableAt (by decide)), directional_const]
      ring
    have hdxq_d : DifferentiableAt ℝ (dxConformal q) pₘ :=
      (dir_contDiffAt_am (k := 1) (directions 0) hqc_pm).differentiableAt (by decide)
    have hdyq_d : DifferentiableAt ℝ (dyConformal q) pₘ :=
      (dir_contDiffAt_am (k := 1) (directions 1) hqc_pm).differentiableAt (by decide)
    unfold conformalLaplacian
    change μ⁻¹ ^ 2 * directional (directions 0) (dxConformal g) pₘ +
        directional (directions 1) (dyConformal g) pₘ =
      s * (μ⁻¹ ^ 2 * directional (directions 0) (dxConformal q) pₘ +
        directional (directions 1) (dyConformal q) pₘ)
    rw [directional_congr (directions 0) hdx_ev,
      directional_congr (directions 1) hdy_ev,
      directional_mul_real (directions 0) (differentiableAt_const s) hdxq_d,
      directional_mul_real (directions 1) (differentiableAt_const s) hdyq_d,
      directional_const, directional_const]
    ring
  have hdiv_pm := conformalDiv_expand_am μ
    ((hw_c1.contDiffAt (hO_oo.mem_nhds hpₘ_oo)).differentiableAt (by decide)) hqc_pm
  have hdot0 : conformalDot μ w q pₘ = 0 := by
    unfold conformalDot; rw [hdxq0, hdyq0]; ring
  rw [hPDE pₘ hpₘ_oo, hdot0, add_zero] at hdiv_pm
  have hs_div : s * (w pₘ * q pₘ * (2 * jSq pₘ + 4 * Λ * Real.exp (2 * a pₘ))) =
      w pₘ * conformalLaplacian μ g pₘ := by
    rw [hLap_g_eq]; linear_combination s * hdiv_pm
  have hLHS_pos : 0 < s * (w pₘ * q pₘ * (2 * jSq pₘ + 4 * Λ * Real.exp (2 * a pₘ))) := by
    have hrew : s * (w pₘ * q pₘ * (2 * jSq pₘ + 4 * Λ * Real.exp (2 * a pₘ))) =
        w pₘ * g pₘ * (2 * jSq pₘ + 4 * Λ * Real.exp (2 * a pₘ)) := by
      dsimp only [g]; ring
    rw [hrew, hg_pm]
    have hwp := hw_pos pₘ hpₘ_oo
    have hjp := hj_nn pₘ hpₘ_oo
    have hexp : 0 < Real.exp (2 * a pₘ) := Real.exp_pos _
    positivity
  have hRHS_le : w pₘ * conformalLaplacian μ g pₘ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw_pos pₘ hpₘ_oo).le hLap_g_le
  linarith

/-! ### 3. Monotonicity-Free Duhamel Geodesic Variation-of-Constants and Theorem 16 Gap Closure -/

private theorem nonneg_of_deriv_nonneg_zero {F F' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h0 : F 0 = 0) (hd : ∀ s ∈ uIcc 0 t, HasDerivAt F (F' s) s)
    (hc : ContinuousOn F' (uIcc 0 t)) (hnn : ∀ s ∈ Icc 0 t, 0 ≤ F' s) :
    0 ≤ F t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, F' s := intervalIntegral.integral_nonneg ht hnn
  linarith

private theorem hasDerivAt_eq_am {f g : ℝ → ℝ} {f' g' t : ℝ}
    (h : HasDerivAt f f' t) (hf : ∀ r, g r = f r) (hd : g' = f') :
    HasDerivAt g g' t := by
  have hfn : g = f := funext hf
  subst hfn hd; exact h

/-- Self-contained Taylor FTC bounds on `sin`, `cos`, and `π`:
1. For all `0 ≤ t`, `sin t ≤ t` and `1 - t² / 2 ≤ cos t`;
2. `8 ≤ π²` and `π < 63 / 20` (`= 3.15`). -/
theorem taylor_trig_and_pi_bounds :
    (∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t ∧ 1 - t ^ 2 / 2 ≤ Real.cos t) ∧
    8 ≤ Real.pi ^ 2 ∧ Real.pi < 63 / 20 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by simp : (0 : ℝ) - Real.sin 0 = 0)
      (F := fun s => s - Real.sin s) (F' := fun s => 1 - Real.cos s)
      (fun s _ => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
      (continuous_const.sub Real.continuous_cos).continuousOn
      (fun s _ => sub_nonneg.mpr (Real.cos_le_one s))
    linarith
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by norm_num [Real.cos_zero])
      (F := fun s => Real.cos s - (1 - s ^ 2 / 2)) (F' := fun s => s - Real.sin s)
      (fun s _ => by
        have hp : HasDerivAt (fun r => 1 - r ^ 2 / 2) (-s) s :=
          hasDerivAt_eq_am ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))
            (fun r => by simp) (by norm_num)
        exact hasDerivAt_eq_am ((Real.hasDerivAt_cos s).sub hp)
          (fun r => by simp) (by ring))
      (continuous_id.sub Real.continuous_sin).continuousOn
      (fun s hs => sub_nonneg.mpr (h1 s hs.1))
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by norm_num [Real.sin_zero])
      (F := fun s => Real.sin s - (s - s ^ 3 / 6)) (F' := fun s => Real.cos s - (1 - s ^ 2 / 2))
      (fun s _ => by
        have hp : HasDerivAt (fun r => r - r ^ 3 / 6) (1 - s ^ 2 / 2) s :=
          hasDerivAt_eq_am ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))
            (fun r => by simp) (by norm_num; ring)
        exact (Real.hasDerivAt_sin s).sub hp)
      (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      (fun s hs => sub_nonneg.mpr (h2 s hs.1))
    linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by norm_num [Real.cos_zero])
      (F := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (F' := fun s => Real.sin s - (s - s ^ 3 / 6))
      (fun s _ => by
        have hp : HasDerivAt (fun r => 1 - r ^ 2 / 2 + r ^ 4 / 24) (-(s - s ^ 3 / 6)) s :=
          hasDerivAt_eq_am
            (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 4 s).div_const 24))
            (fun r => by simp) (by norm_num; ring)
        exact hasDerivAt_eq_am (hp.sub (Real.hasDerivAt_cos s))
          (fun r => by simp) (by ring))
      (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
      (fun s hs => sub_nonneg.mpr (h3 s hs.1))
    linarith
  have h5 : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by norm_num [Real.sin_zero])
      (F := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (F' := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
      (fun s _ => by
        have hp : HasDerivAt (fun r => r - r ^ 3 / 6 + r ^ 5 / 120)
            (1 - s ^ 2 / 2 + s ^ 4 / 24) s :=
          hasDerivAt_eq_am
            (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
              ((hasDerivAt_pow 5 s).div_const 120))
            (fun r => by simp) (by norm_num; ring)
        exact hp.sub (Real.hasDerivAt_sin s))
      (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
        ((continuous_pow 4).div_const 24)).sub Real.continuous_cos).continuousOn
      (fun s hs => sub_nonneg.mpr (h4 s hs.1))
    linarith
  have h6 : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by norm_num [Real.cos_zero])
      (F := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (F' := fun s => (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
      (fun s _ => by
        have hp : HasDerivAt (fun r => 1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720)
            (-(s - s ^ 3 / 6 + s ^ 5 / 120)) s :=
          hasDerivAt_eq_am
            ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720))
            (fun r => by simp) (by norm_num; ring)
        exact hasDerivAt_eq_am ((Real.hasDerivAt_cos s).sub hp)
          (fun r => by simp) (by ring))
      (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
      (fun s hs => sub_nonneg.mpr (h5 s hs.1))
    linarith
  have h7 : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by norm_num [Real.sin_zero])
      (F := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
      (F' := fun s => Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
      (fun s _ => by
        have hp : HasDerivAt (fun r => r - r ^ 3 / 6 + r ^ 5 / 120 - r ^ 7 / 5040)
            (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) s :=
          hasDerivAt_eq_am
            ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
              ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040))
            (fun r => by simp) (by norm_num; ring)
        exact (Real.hasDerivAt_sin s).sub hp)
      (Real.continuous_cos.sub
        (((continuous_const.sub ((continuous_pow 2).div_const 2)).add
          ((continuous_pow 4).div_const 24)).sub ((continuous_pow 6).div_const 720))).continuousOn
      (fun s hs => sub_nonneg.mpr (h6 s hs.1))
    linarith
  have h8 : ∀ t : ℝ, 0 ≤ t →
      Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
    intro t ht
    have h := nonneg_of_deriv_nonneg_zero ht (by norm_num [Real.cos_zero])
      (F := fun s => (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 + s ^ 8 / 40320) - Real.cos s)
      (F' := fun s => Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040))
      (fun s _ => by
        have hp : HasDerivAt
            (fun r => 1 - r ^ 2 / 2 + r ^ 4 / 24 - r ^ 6 / 720 + r ^ 8 / 40320)
            (-(s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)) s :=
          hasDerivAt_eq_am
            (((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720)).add
              ((hasDerivAt_pow 8 s).div_const 40320))
            (fun r => by simp) (by norm_num; ring)
        exact hasDerivAt_eq_am (hp.sub (Real.hasDerivAt_cos s))
          (fun r => by simp) (by ring))
      (Real.continuous_sin.sub
        (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
          ((continuous_pow 5).div_const 120)).sub ((continuous_pow 7).div_const 5040))).continuousOn
      (fun s hs => sub_nonneg.mpr (h7 s hs.1))
    linarith
  have hpi_sq : 8 ≤ Real.pi ^ 2 := by
    have hc := h2 (Real.pi / 2) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_two] at hc
    linarith
  have hpi_lt : Real.pi < 63 / 20 := by
    by_contra hge
    push Not at hge
    have hcos_nn : 0 ≤ Real.cos (63 / 40) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [Real.pi_pos]) (by linarith)
    have hcos_ub := h8 (63 / 40) (by norm_num)
    have hneg_val :
        (1 : ℝ) - (63 / 40) ^ 2 / 2 + (63 / 40) ^ 4 / 24 -
          (63 / 40) ^ 6 / 720 + (63 / 40) ^ 8 / 40320 < 0 := by norm_num
    linarith
  exact ⟨fun t ht => ⟨h1 t ht, h2 t ht⟩, hpi_sq, hpi_lt⟩

/-- **Monotonicity-Free Duhamel Geodesic Variation-of-Constants Inequality (Theorem 16(a) Step 4)**:
Along any geodesic `[0, ℓ]` (`0 < ℓ`, `0 < ω`, `(ω ℓ)² ≤ 2`) where `σ(0) = σ'(0) = 0` and
`σ''(t) + ω² σ(t) ≥ 0` on `[0, ℓ]`, both `σ(s) ≥ 0` on `[0, ℓ]` and
`(1 - (ω ℓ)² / 2) σ(ℓ) ≤ ℓ σ'(ℓ)` hold—with **zero monotonicity assumption** on `σ`. -/
theorem duhamel_geodesic_variation_of_constants
    {ω₀ ℓ : ℝ} (hω : 0 < ω₀) (hℓ : 0 < ℓ) (hωℓ : (ω₀ * ℓ) ^ 2 ≤ 2)
    {σ σ' σ'' : ℝ → ℝ}
    (hσ0 : σ 0 = 0) (hσ'0 : σ' 0 = 0)
    (hσ1 : ∀ t ∈ Icc 0 ℓ, HasDerivAt σ (σ' t) t)
    (hσ2 : ∀ t ∈ Icc 0 ℓ, HasDerivAt σ' (σ'' t) t)
    (hσ''_c : ContinuousOn σ'' (Icc 0 ℓ))
    (hODE : ∀ t ∈ Icc 0 ℓ, 0 ≤ σ'' t + ω₀ ^ 2 * σ t) :
    (∀ s ∈ Icc 0 ℓ, 0 ≤ σ s) ∧
    (1 - (ω₀ * ℓ) ^ 2 / 2) * σ ℓ ≤ ℓ * σ' ℓ := by
  have hpi_bounds := taylor_trig_and_pi_bounds
  have hωℓ_lt_pi : ω₀ * ℓ < Real.pi := by
    have h8 : 8 ≤ Real.pi ^ 2 := hpi_bounds.2.1
    have hlt_sq : (ω₀ * ℓ) ^ 2 < Real.pi ^ 2 := by linarith
    nlinarith [Real.pi_pos, mul_pos hω hℓ]
  have hσ_cont : ContinuousOn σ (Icc 0 ℓ) :=
    fun t ht => (hσ1 t ht).continuousAt.continuousWithinAt
  -- Part 1: Wronskian W₁(t) = ω₀ cos(ω₀(s - t)) σ(t) + sin(ω₀(s - t)) σ'(t) proves σ(s) ≥ 0 on [0, ℓ]:
  have hσ_nn : ∀ s ∈ Icc 0 ℓ, 0 ≤ σ s := by
    intro s hs
    let W₁ : ℝ → ℝ := fun t =>
      ω₀ * Real.cos (ω₀ * (s - t)) * σ t + Real.sin (ω₀ * (s - t)) * σ' t
    let W₁' : ℝ → ℝ := fun t => Real.sin (ω₀ * (s - t)) * (σ'' t + ω₀ ^ 2 * σ t)
    have hsub : Icc 0 s ⊆ Icc 0 ℓ := fun t ht => ⟨ht.1, ht.2.trans hs.2⟩
    have hd1 : ∀ t ∈ uIcc 0 s, HasDerivAt W₁ (W₁' t) t := by
      intro t ht; rw [uIcc_of_le hs.1] at ht
      have htℓ := hsub ht
      have harg : HasDerivAt (fun r => ω₀ * (s - r)) (-ω₀) t :=
        hasDerivAt_eq_am (((hasDerivAt_const t s).sub (hasDerivAt_id t)).const_mul ω₀)
          (fun r => by simp) (by ring)
      have hd_cos := ((Real.hasDerivAt_cos (ω₀ * (s - t))).comp t harg).const_mul ω₀
      have hd_sin := (Real.hasDerivAt_sin (ω₀ * (s - t))).comp t harg
      have hd_sum := (hd_cos.mul (hσ1 t htℓ)).add (hd_sin.mul (hσ2 t htℓ))
      exact hasDerivAt_eq_am hd_sum (fun r => by dsimp only [W₁]; simp) (by dsimp only [W₁']; simp; ring)
    have hc1 : ContinuousOn W₁' (uIcc 0 s) := by
      rw [uIcc_of_le hs.1]
      exact (Real.continuous_sin.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
        ((hσ''_c.mono hsub).add (continuousOn_const.mul (hσ_cont.mono hsub)))
    have hnn1 : ∀ t ∈ Icc 0 s, 0 ≤ W₁' t := by
      intro t ht
      dsimp only [W₁']
      have harg_nn : 0 ≤ ω₀ * (s - t) := mul_nonneg hω.le (sub_nonneg.mpr ht.2)
      have harg_le : ω₀ * (s - t) ≤ Real.pi := by
        have : ω₀ * (s - t) ≤ ω₀ * ℓ := mul_le_mul_of_nonneg_left (by linarith [ht.1, hs.2]) hω.le
        linarith
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le) (hODE t (hsub ht))
    have hW1_0 : W₁ 0 = 0 := by dsimp only [W₁]; rw [hσ0, hσ'0]; ring
    have hW1_s : W₁ s = ω₀ * σ s := by
      dsimp only [W₁]; simp
    have hge := nonneg_of_deriv_nonneg_zero hs.1 hW1_0 hd1 hc1 hnn1
    rw [hW1_s] at hge
    exact nonneg_of_mul_nonneg_right hge hω
  refine ⟨hσ_nn, ?_⟩
  -- Part 2: Wronskian W₂(t) = sin(ω₀ t) σ'(t) - ω₀ cos(ω₀ t) σ(t) proves (1 - (ω₀ ℓ)² / 2) σ(ℓ) ≤ ℓ σ'(ℓ):
  let W₂ : ℝ → ℝ := fun t => Real.sin (ω₀ * t) * σ' t - ω₀ * Real.cos (ω₀ * t) * σ t
  let W₂' : ℝ → ℝ := fun t => Real.sin (ω₀ * t) * (σ'' t + ω₀ ^ 2 * σ t)
  have hd2 : ∀ t ∈ uIcc 0 ℓ, HasDerivAt W₂ (W₂' t) t := by
    intro t ht; rw [uIcc_of_le hℓ.le] at ht
    have harg : HasDerivAt (fun r => ω₀ * r) ω₀ t :=
      hasDerivAt_eq_am ((hasDerivAt_id t).const_mul ω₀) (fun r => by simp) (by ring)
    have hd_sin := (Real.hasDerivAt_sin (ω₀ * t)).comp t harg
    have hd_cos := ((Real.hasDerivAt_cos (ω₀ * t)).comp t harg).const_mul ω₀
    have hd_sub := (hd_sin.mul (hσ2 t ht)).sub (hd_cos.mul (hσ1 t ht))
    exact hasDerivAt_eq_am hd_sub (fun r => by dsimp only [W₂]; simp) (by dsimp only [W₂']; simp; ring)
  have hc2 : ContinuousOn W₂' (uIcc 0 ℓ) := by
    rw [uIcc_of_le hℓ.le]
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hσ''_c.add (continuousOn_const.mul hσ_cont))
  have hnn2 : ∀ t ∈ Icc 0 ℓ, 0 ≤ W₂' t := by
    intro t ht; dsimp only [W₂']
    have harg_nn : 0 ≤ ω₀ * t := mul_nonneg hω.le ht.1
    have harg_le : ω₀ * t ≤ Real.pi := by
      have : ω₀ * t ≤ ω₀ * ℓ := mul_le_mul_of_nonneg_left ht.2 hω.le
      linarith
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le) (hODE t ht)
  have hW2_0 : W₂ 0 = 0 := by dsimp only [W₂]; rw [hσ0]; simp
  have hW2_ℓ := nonneg_of_deriv_nonneg_zero hℓ.le hW2_0 hd2 hc2 hnn2
  dsimp only [W₂] at hW2_ℓ
  set z := ω₀ * ℓ
  have hz_pos : 0 < z := mul_pos hω hℓ
  have hsin_pos : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz_pos hωℓ_lt_pi
  have htrig := hpi_bounds.1 z hz_pos.le
  have h1mz_nn : 0 ≤ 1 - z ^ 2 / 2 := by linarith
  have htrig_cot : (1 - z ^ 2 / 2) * Real.sin z ≤ z * Real.cos z := by
    calc
      (1 - z ^ 2 / 2) * Real.sin z ≤ (1 - z ^ 2 / 2) * z :=
        mul_le_mul_of_nonneg_left htrig.1 h1mz_nn
      _ = z * (1 - z ^ 2 / 2) := mul_comm _ _
      _ ≤ z * Real.cos z := mul_le_mul_of_nonneg_left htrig.2 hz_pos.le
  have hσℓ_nn : 0 ≤ σ ℓ := hσ_nn ℓ ⟨hℓ.le, le_rfl⟩
  have hmul_ℓ : z * Real.cos z * σ ℓ ≤ Real.sin z * (ℓ * σ' ℓ) := by
    dsimp only [z]; nlinarith
  have hchain : Real.sin z * ((1 - z ^ 2 / 2) * σ ℓ) ≤ Real.sin z * (ℓ * σ' ℓ) := by
    calc
      Real.sin z * ((1 - z ^ 2 / 2) * σ ℓ) = ((1 - z ^ 2 / 2) * Real.sin z) * σ ℓ := by ring
      _ ≤ (z * Real.cos z) * σ ℓ := mul_le_mul_of_nonneg_right htrig_cot hσℓ_nn
      _ ≤ Real.sin z * (ℓ * σ' ℓ) := hmul_ℓ
  exact le_of_mul_le_mul_left hchain hsin_pos

/-- **Theorem 16(a) Quantitative Gap Closure & `E = 0`-Free Frame-Defect Coercivity**:
For `0 < Λ`, `0 ≤ θ ≤ 1 / 100` (`|j|_{h₂}² ≤ 4 θ Λ ≤ Λ / 25`), and `0 ≤ u ≤ 21 / 1000`:
1. `x = (123 / 20) π² θ / (1 - 2 θ) ≤ 623 / 1000` (`2 x < 2`) and
   `N_* = π / ((1 - x) √(1 - 2 θ)) < 845 / 100`, giving `4 θ (1 + N_*) < 2 / 5`;
2. By AM-GM, every `σ_val ≥ 0` and `grad_norm ≥ 0` satisfying the Duhamel diameter inequality
   `(1 - x) σ_val ≤ (π √3 / √(Λ (1 - 2 θ))) grad_norm` satisfies
   `Λ σ_val / (Λ + (3 / 4) grad_norm²) ≤ N_*`;
3. `3 (u + 2 θ + (41 / 10) θ N_*) < 127 / 100` and `3 θ < 121 / 400`, so Theorem 11's
   `E = 0`-free Hermitian matrix `K(0)` is strictly positive definite with explicit margin
   `(13 / 50) n² > 0` whenever `‖j_z‖² ≤ θ Λ e^{2a}` and
   `e^{2a} Re E ≥ -(u + 2 θ + (41 / 10) θ N_*) Λ e^{2a}`. -/
theorem theorem16a_gap_closure_and_coercivity
    {Λ θ u : ℝ} (hΛ : 0 < Λ)
    (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ 1 / 100)
    (_hu_nn : 0 ≤ u) (hu_le : u ≤ 21 / 1000) :
    let x := (123 / 20) * Real.pi ^ 2 * θ / (1 - 2 * θ)
    let Nstar := Real.pi / ((1 - x) * Real.sqrt (1 - 2 * θ))
    2 * x < 2 ∧ 0 < 1 - x ∧ Nstar < 845 / 100 ∧
    4 * θ * (1 + Nstar) < 2 / 5 ∧
    3 * (u + 2 * θ + (41 / 10) * θ * Nstar) < 127 / 100 ∧
    3 * θ < 121 / 400 ∧
    (∀ σ_val grad_norm : ℝ, 0 ≤ σ_val → 0 ≤ grad_norm →
      (1 - x) * σ_val ≤
        (Real.pi * Real.sqrt 3 / Real.sqrt (Λ * (1 - 2 * θ))) * grad_norm →
      Λ * σ_val / (Λ + (3 / 4) * grad_norm ^ 2) ≤ Nstar) ∧
    (∀ (e2a : ℝ) (L Sz jz : ℂ),
      0 < e2a →
      let n2 := Complex.normSq L + (Λ / 3) * e2a
      Complex.normSq jz ≤ θ * Λ * e2a →
      Complex.normSq Sz ≤ n2 + Complex.normSq jz +
        (u + 2 * θ + (41 / 10) * θ * Nstar) * Λ * e2a →
      0 < frameDefectHermitianK11 n2 Sz jz 0 ∧
      0 < frameDefectHermitianK22 n2 Sz jz 0 ∧
      Complex.normSq (frameDefectHermitianK12 L Sz jz 0 0) <
        frameDefectHermitianK11 n2 Sz jz 0 * frameDefectHermitianK22 n2 Sz jz 0) := by
  dsimp only
  set x := (123 / 20) * Real.pi ^ 2 * θ / (1 - 2 * θ)
  set Nstar := Real.pi / ((1 - x) * Real.sqrt (1 - 2 * θ))
  have hpi := taylor_trig_and_pi_bounds
  have hpi_lt : Real.pi < 63 / 20 := hpi.2.2
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_lt : Real.pi ^ 2 < (63 / 20) ^ 2 := by nlinarith
  have h1m2θ_ge : (98 / 100 : ℝ) ≤ 1 - 2 * θ := by linarith
  have h1m2θ_pos : 0 < 1 - 2 * θ := by linarith
  have hx_le : x ≤ 623 / 1000 := by
    dsimp only [x]
    rw [div_le_iff₀ h1m2θ_pos]
    have hnum : (123 / 20) * Real.pi ^ 2 * θ ≤ (123 / 20) * (63 / 20) ^ 2 * (1 / 100) := by
      have h1 : (123 / 20) * Real.pi ^ 2 ≤ (123 / 20) * (63 / 20) ^ 2 := by linarith
      have h2 : (123 / 20) * Real.pi ^ 2 * θ ≤ (123 / 20) * Real.pi ^ 2 * (1 / 100) :=
        mul_le_mul_of_nonneg_left hθ_le (by positivity)
      nlinarith
    linarith
  have h1mx_ge : (377 / 1000 : ℝ) ≤ 1 - x := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have hsqrt_ge : (989 / 1000 : ℝ) ≤ Real.sqrt (1 - 2 * θ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 989 / 1000)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hden_ge : (377 / 1000) * (989 / 1000) ≤ (1 - x) * Real.sqrt (1 - 2 * θ) :=
    mul_le_mul h1mx_ge hsqrt_ge (by norm_num) h1mx_pos.le
  have hden_pos : 0 < (1 - x) * Real.sqrt (1 - 2 * θ) := by linarith
  have hNstar_lt : Nstar < 845 / 100 := by
    dsimp only [Nstar]
    rw [div_lt_iff₀ hden_pos]
    nlinarith
  have hNstar_nn : 0 ≤ Nstar := by dsimp only [Nstar]; positivity
  have hgap1 : 4 * θ * (1 + Nstar) < 2 / 5 := by
    have : 4 * θ * (1 + Nstar) ≤ 4 * (1 / 100) * (1 + 845 / 100) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    linarith
  have hgap2 : 3 * (u + 2 * θ + (41 / 10) * θ * Nstar) < 127 / 100 := by
    have hθN : θ * Nstar ≤ (1 / 100) * (845 / 100) :=
      mul_le_mul hθ_le hNstar_lt.le hNstar_nn (by norm_num)
    linarith
  have hgap3 : 3 * θ < 121 / 400 := by linarith
  refine ⟨by linarith, h1mx_pos, hNstar_lt, hgap1, hgap2, hgap3, ?_, ?_⟩
  · -- AM-GM proof of Λ σ / (Λ + (3/4) g²) ≤ N_*:
    intro σ_val grad_norm _hσ_nn hg_nn hgeo
    have hsqrtΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
    have hsqrt_1m : 0 < Real.sqrt (1 - 2 * θ) := Real.sqrt_pos.mpr h1m2θ_pos
    have hsqrt_prod : Real.sqrt (Λ * (1 - 2 * θ)) = Real.sqrt Λ * Real.sqrt (1 - 2 * θ) :=
      Real.sqrt_mul hΛ.le (1 - 2 * θ)
    rw [hsqrt_prod] at hgeo
    have hgeo' :
        (1 - x) * Real.sqrt (1 - 2 * θ) * (Real.sqrt Λ * σ_val) ≤
          Real.pi * (Real.sqrt 3 * grad_norm) := by
      have hpos_d : 0 < Real.sqrt Λ * Real.sqrt (1 - 2 * θ) := mul_pos hsqrtΛ hsqrt_1m
      have hrw : (Real.pi * Real.sqrt 3 / (Real.sqrt Λ * Real.sqrt (1 - 2 * θ))) * grad_norm =
          (Real.pi * Real.sqrt 3 * grad_norm) / (Real.sqrt Λ * Real.sqrt (1 - 2 * θ)) :=
        div_mul_eq_mul_div _ _ _
      rw [hrw, le_div_iff₀ hpos_d] at hgeo
      linarith
    have hgeo'' :
        (1 - x) * Real.sqrt (1 - 2 * θ) * (Λ * σ_val) ≤
          Real.pi * (Real.sqrt 3 * Real.sqrt Λ * grad_norm) := by
      have hm := mul_le_mul_of_nonneg_left hgeo' hsqrtΛ.le
      have hsqΛ : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ.le
      calc
        (1 - x) * Real.sqrt (1 - 2 * θ) * (Λ * σ_val) =
            (1 - x) * Real.sqrt (1 - 2 * θ) * ((Real.sqrt Λ * Real.sqrt Λ) * σ_val) := by
          rw [hsqΛ]
        _ = Real.sqrt Λ * ((1 - x) * Real.sqrt (1 - 2 * θ) * (Real.sqrt Λ * σ_val)) := by
          ring
        _ ≤ Real.sqrt Λ * (Real.pi * (Real.sqrt 3 * grad_norm)) := hm
        _ = Real.pi * (Real.sqrt 3 * Real.sqrt Λ * grad_norm) := by ring
    have hamgm : Real.sqrt 3 * Real.sqrt Λ * grad_norm ≤ Λ + (3 / 4) * grad_norm ^ 2 := by
      have hsq_nn : 0 ≤ (Real.sqrt Λ - (Real.sqrt 3 / 2) * grad_norm) ^ 2 := sq_nonneg _
      have hsΛ : (Real.sqrt Λ) ^ 2 = Λ := Real.sq_sqrt hΛ.le
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hden_g_pos : 0 < Λ + (3 / 4) * grad_norm ^ 2 := by positivity
    dsimp only [Nstar]
    rw [div_le_div_iff₀ hden_g_pos hden_pos]
    nlinarith [hpi_pos, hg_nn]
  · -- Feed directly into Theorem 11's E = 0-free frame-defect coercivity:
    intro e2a L Sz jz he2a hjz_b hSz_b
    set n2 := Complex.normSq L + (Λ / 3) * e2a
    have hL_nn : 0 ≤ Complex.normSq L := Complex.normSq_nonneg L
    have hΛe_le : Λ * e2a ≤ 3 * n2 := by dsimp only [n2]; linarith
    have hn2_pos : 0 < n2 := by dsimp only [n2]; positivity
    have hL_le : Complex.normSq L ≤ n2 := by dsimp only [n2]; linarith [mul_pos hΛ he2a]
    have hjz_n2 : Complex.normSq jz ≤ (121 / 400) * n2 := by
      have h1 : θ * (Λ * e2a) ≤ θ * (3 * n2) := mul_le_mul_of_nonneg_left hΛe_le hθ_nn
      nlinarith
    have hSz_n2 : Complex.normSq Sz ≤ (227 / 100) * n2 + Complex.normSq jz := by
      have hc_nn : 0 ≤ u + 2 * θ + (41 / 10) * θ * Nstar := by
        have : 0 ≤ θ * Nstar := mul_nonneg hθ_nn hNstar_nn
        linarith
      have h1 : (u + 2 * θ + (41 / 10) * θ * Nstar) * (Λ * e2a) ≤
          (u + 2 * θ + (41 / 10) * θ * Nstar) * (3 * n2) :=
        mul_le_mul_of_nonneg_left hΛe_le hc_nn
      nlinarith
    rcases theorem11_negative_reE_barrier_coercive hn2_pos hL_le hSz_n2 hjz_n2 with
      ⟨hK11, hK22, hDet, _⟩
    exact ⟨hK11, hK22, hDet⟩

/-- **Theorem 16(b) Non-Perturbative Slow-Rotation Threshold Scaling**:
For `0 < Λ`, `0 < Ab`, `0 < Ac`, and `|J| ≤ slowRotationThresholdJ0 Λ Ab Ac`
(`= 10⁻²³ Λ³ min(Ab, Ac)⁴`), Theorem 15's constant `K = (13 / 10) * 10 ^ 22` satisfies
`K |J| / (Λ² √Λ min(Ab, Ac)⁴) ≤ (13 / 100) √Λ` and
`(K |J| / (Λ² √Λ min(Ab, Ac)⁴))² ≤ 4 * (1 / 100) * Λ` (`= Λ / 25`, i.e., `θ ≤ 1 / 100`). -/
theorem theorem16b_slow_rotation_threshold_scaling
    {Λ Ab Ac J : ℝ} (hΛ : 0 < Λ) (hAb : 0 < Ab) (hAc : 0 < Ac)
    (hJ : |J| ≤ slowRotationThresholdJ0 Λ Ab Ac) :
    let K : ℝ := (13 / 10) * (10 : ℝ) ^ 22
    let j_sup := K * |J| / (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4)
    j_sup ≤ (13 / 100) * Real.sqrt Λ ∧ j_sup ^ 2 ≤ 4 * (1 / 100) * Λ := by
  dsimp only
  have hm_pos : 0 < min Ab Ac := lt_min hAb hAc
  have hsqrtΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have hden_pos : 0 < Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4 := by positivity
  have hnn : 0 ≤ (13 / 10 : ℝ) * (10 : ℝ) ^ 22 * |J| / (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4) := by
    have : 0 ≤ |J| := abs_nonneg J
    positivity
  have h1 : (13 / 10 : ℝ) * (10 : ℝ) ^ 22 * |J| / (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4) ≤
      (13 / 100) * Real.sqrt Λ := by
    rw [div_le_iff₀ hden_pos]
    have hm : (13 / 10 : ℝ) * (10 : ℝ) ^ 22 * |J| ≤
        (13 / 10 : ℝ) * (10 : ℝ) ^ 22 * slowRotationThresholdJ0 Λ Ab Ac :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    unfold slowRotationThresholdJ0 at hm
    have hsqΛ : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ.le
    have hId : (13 / 10 : ℝ) * (10 : ℝ) ^ 22 *
        (((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 * (min Ab Ac) ^ 4) =
        (13 / 100) * Real.sqrt Λ * (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4) := by
      calc
        (13 / 10 : ℝ) * (10 : ℝ) ^ 22 * (((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 * (min Ab Ac) ^ 4) =
            (13 / 100) * Λ * Λ ^ 2 * (min Ab Ac) ^ 4 := by norm_num; ring
        _ = (13 / 100) * (Real.sqrt Λ * Real.sqrt Λ) * Λ ^ 2 * (min Ab Ac) ^ 4 := by rw [hsqΛ]
        _ = (13 / 100) * Real.sqrt Λ * (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4) := by ring
    linarith
  refine ⟨h1, ?_⟩
  have hsq : ((13 / 10 : ℝ) * (10 : ℝ) ^ 22 * |J| /
      (Λ ^ 2 * Real.sqrt Λ * (min Ab Ac) ^ 4)) ^ 2 ≤
      ((13 / 100) * Real.sqrt Λ) ^ 2 := by nlinarith
  have hrw : ((13 / 100) * Real.sqrt Λ) ^ 2 = (169 / 10000) * Λ := by
    rw [mul_pow, Real.sq_sqrt hΛ.le]; norm_num
  rw [hrw] at hsq
  linarith

/-! ### 4. Universal All-Spin Cosmological Komar Angular-Momentum Bound from Theorem 14 -/

/-- **Universal All-Spin Axis-Regular Twist & Cosmological Komar Angular-Momentum Bound**:
Canceling `d(p)` between Theorem 14(i) (`|j|_{ĥ} ≤ √48 / d`) and Theorem 14(iii) (`V² ≤ C₃ d`)
bounds `|dY|_{ĥ} = V² |j|_{ĥ} ≤ 4 √3 C₃` uniformly right up to the polar axes, and integrating
along any curve of `ĥ`-length `L_axis ≤ π C₃ / (c₁ Λ)` (Theorem 14(iv)) yields the universal
all-`J` cosmological angular-momentum bound `|J| ≤ (√3 π C₃² / (2 c₁)) Λ⁻¹`! -/
theorem all_spin_universal_komar_angular_momentum_bound
    {Λ c₁ C₃ : ℝ} (hΛ : 0 < Λ) (hc₁ : 0 < c₁) (hC₃ : 0 < C₃) :
    (∀ d V j_hat : ℝ, 0 < d → 0 ≤ j_hat →
      j_hat ≤ Real.sqrt 48 / d → V ^ 2 ≤ C₃ * d →
      V ^ 2 * j_hat ≤ 4 * Real.sqrt 3 * C₃) ∧
    (∀ Y₁ Y₂ L_axis : ℝ, 0 ≤ L_axis →
      |Y₂ - Y₁| ≤ L_axis * (4 * Real.sqrt 3 * C₃) →
      L_axis ≤ Real.pi * C₃ / (c₁ * Λ) →
      |komarAngularMomentumFromAxisTwist Y₁ Y₂| ≤
        (Real.sqrt 3 * Real.pi * C₃ ^ 2 / (2 * c₁)) / Λ) := by
  have hs48 : Real.sqrt 48 = 4 * Real.sqrt 3 := by
    have h48 : (48 : ℝ) = 4 ^ 2 * 3 := by norm_num
    rw [h48, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · intro d V j_hat hd hj_nn hj_ub hV_ub
    rw [hs48] at hj_ub
    have h1 : V ^ 2 * j_hat ≤ (C₃ * d) * j_hat := mul_le_mul_of_nonneg_right hV_ub hj_nn
    have h2 : (C₃ * d) * j_hat ≤ (C₃ * d) * (4 * Real.sqrt 3 / d) :=
      mul_le_mul_of_nonneg_left hj_ub (by positivity)
    have h3 : (C₃ * d) * (4 * Real.sqrt 3 / d) = 4 * Real.sqrt 3 * C₃ := by
      field_simp [hd.ne']
    linarith
  · intro Y₁ Y₂ L_axis _hL_nn hY_diff hL_ub
    unfold komarAngularMomentumFromAxisTwist
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hc3_pos : 0 < 4 * Real.sqrt 3 * C₃ := by positivity
    have hstep : |Y₂ - Y₁| ≤ (Real.pi * C₃ / (c₁ * Λ)) * (4 * Real.sqrt 3 * C₃) :=
      hY_diff.trans (mul_le_mul_of_nonneg_right hL_ub hc3_pos.le)
    have hrw : (1 / 8 : ℝ) * ((Real.pi * C₃ / (c₁ * Λ)) * (4 * Real.sqrt 3 * C₃)) =
        (Real.sqrt 3 * Real.pi * C₃ ^ 2 / (2 * c₁)) / Λ := by
      field_simp [hc₁.ne', hΛ.ne']; norm_num
    linarith

end TruthMines.Results.KerrDeSitterUniqueness
end
