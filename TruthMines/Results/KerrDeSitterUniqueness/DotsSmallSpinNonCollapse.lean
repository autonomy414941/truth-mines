/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.BridgeInterface
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonIndexAndConstraintPropagation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `D3` — Unconditional Modulus-Independent Small-Spin Non-Collapse (`Gap 1`, Theorems 1–3)

Machine-verifies in Lean 4 the modulus-independent small-spin area floor closing Gap 1 of the
all-spin dual-Routhian Kerr–de Sitter / Kerr–Nariai uniqueness proof:

1. **Harmonicity of `(1 / 2) ln |∇_μ v|²` (`conformalLaplacian_half_log_gradSq_of_harmonic`)**:
   For any `C³` `μ`-harmonic function `v` (`Δ_μ v = 0`) on an open set `S` with `|∇_μ v(p)|² > 0`,
   `(1 / 2) ln |∇_μ v|²` has vanishing `μ`-conformal Laplacian at `p`.
2. **Theorem 1 — Conformally Reparametrized Nariai Subsolution (`reparametrized_nariai_routhian_subsolution_identity`)**:
   For any `C³` `μ`-harmonic `v` with `sin(v p) > 0` and `|∇_μ v(p)|² > 0`, the comparison triple
   `u_hat = ln(C_* / Λ) + 2 ln(sin v)`, `k_hat = ln((C_* / Λ) sin v) + (1 / 2) ln |∇_μ v|²`,
   `Y_hat = -2 J cos v (3 - cos² v)` satisfies the exact identity
   `routhianConstraintC μ Λ k_hat u_hat Y_hat p = (-1 + C_* + (9 Λ² J² / C_*²) sin²(v p)) |∇_μ v(p)|² ≤ 0`
   whenever `C_* + 9 Λ² J² / C_*² ≤ 1` (in particular for `C_* = 1 - 16 Λ² J² ≥ 21 / 25` on
   `Λ |J| ≤ 1 / 10`), with exact polar-axis twist values `Y_hat|_{v=0} = -4 J`, `Y_hat|_{v=π} = +4 J`.
3. **Theorem 1(b) — Pointwise Horizon-Density Cancellation & `μ`-Free Log-Area Inequality
   (`horizon_cumulative_flux_density_cancellation_and_log_area_bound`)**:
   When cumulative-flux boundary values satisfy `sin(v_i y) v_i'(y) = (4 π / A_i) e^{k_i(y)}`, the
   unknown horizon density cancels pointwise in `k_hat_i - k_i`, yielding
   `0 ≤ m_b ln(Λ A_b / (4 π C_*)) + m_c ln(Λ A_c / (4 π C_*))` independently of `μ`.
4. **Theorem 3 — Modulus-Independent Small-Spin Area Floor & Uniform Slow-Rotation Window
   (`small_spin_modulus_independent_area_floor_and_slow_rotation_entry`)**:
   Combining the log-area bound with the universal `12 π` ceiling (`Theorem 37(b)`) proves
   `4 π C_* (C_* / 3)^{e^{2 S₀}} ≤ Λ min(A_b, A_c)` whenever `|σ| ≤ S₀`, and produces an explicit
   positive `μ`-independent spin threshold `smallSpinSlowRotationWindow Λ S₀ > 0` entering
   `slowRotationThresholdJ0 Λ A_b A_c`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

/-! ### 1. Conformally Reparametrized Nariai Comparison Fields & `ln |∇_μ v|` Harmonicity -/

/-- Conformally reparametrized Nariai axial log-norm `û = ln(C_* / Λ) + 2 ln(sin v)`. -/
def nariaiComparisonU (Λ C_star : ℝ) (v : OrbitPlane → ℝ) (q : OrbitPlane) : ℝ :=
  Real.log (C_star / Λ) + 2 * Real.log (Real.sin (v q))

/-- Conformally reparametrized Nariai conformal factor
`k̂ = ln((C_* / Λ) sin v) + (1 / 2) ln |∇_μ v|²`. -/
def nariaiComparisonK (μ Λ C_star : ℝ) (v : OrbitPlane → ℝ) (q : OrbitPlane) : ℝ :=
  Real.log ((C_star / Λ) * Real.sin (v q)) + (1 / 2 : ℝ) * Real.log (conformalDot μ v v q)

/-- Conformally reparametrized Nariai twist potential `Ŷ = -2 J cos v (3 - cos² v)`. -/
def nariaiComparisonY (J : ℝ) (v : OrbitPlane → ℝ) (q : OrbitPlane) : ℝ :=
  -2 * J * Real.cos (v q) * (3 - (Real.cos (v q)) ^ 2)

/-- Explicit positive `μ`-independent small-spin window entering Theorem 16(b)'s slow-rotation
threshold `slowRotationThresholdJ0 Λ A_b A_c` uniformly for all `|fluxLogRatioSigma m_b m_c| ≤ S₀`. -/
def smallSpinSlowRotationWindow (Λ S₀ : ℝ) : ℝ :=
  min (1 / (10 * Λ))
    ((((10 : ℝ) ^ 23)⁻¹ / Λ) *
      (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4)

private theorem dir_contDiffAt_d3 {k : ℕ} {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (u : OrbitPlane) (hf : ContDiffAt ℝ (k + 1 : ℕ) f p) :
    ContDiffAt ℝ k (directional u f) p := by
  have h1 : ContDiffAt ℝ k (fderiv ℝ f) p := hf.fderiv_right (m := k) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ u).contDiff.contDiffAt.comp p h1

private theorem dir_comm2_d3 {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (u w : OrbitPlane) :
    directional u (directional w f) p = directional w (directional u f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [hd u w, hd w u, hsym.eq u w]

private theorem directional_add_fn (u : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    directional u (fun q => f q + g q) p = directional u f p + directional u g p :=
  directional_add_real u hf hg

private theorem directional_mul_fn (u : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    directional u (fun q => f q * g q) p = directional u f p * g p + f p * directional u g p :=
  directional_mul_real u hf hg

private theorem directional_log_d3 (u : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hne : f p ≠ 0) :
    directional u (fun q => Real.log (f q)) p = directional u f p / f p := by
  have h1 : HasFDerivAt (fun q => Real.log (f q)) ((f p)⁻¹ • fderiv ℝ f p) p :=
    hf.hasFDerivAt.log hne
  unfold directional
  rw [h1.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem directional_sin_d3 (u : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional u (fun q => Real.sin (f q)) p = Real.cos (f p) * directional u f p := by
  have h1 : HasFDerivAt (fun q => Real.sin (f q)) (Real.cos (f p) • fderiv ℝ f p) p :=
    hf.hasFDerivAt.sin
  unfold directional
  rw [h1.fderiv]
  simp only [smul_apply, smul_eq_mul]

private theorem directional_cos_d3 (u : OrbitPlane) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional u (fun q => Real.cos (f q)) p = -Real.sin (f p) * directional u f p := by
  have h1 : HasFDerivAt (fun q => Real.cos (f q)) ((-Real.sin (f p)) • fderiv ℝ f p) p :=
    hf.hasFDerivAt.cos
  unfold directional
  rw [h1.fderiv]
  simp only [smul_apply, smul_eq_mul]

private theorem directional_div_d3 (u : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    directional u (fun q => f q / g q) p =
      (directional u f p * g p - f p * directional u g p) / (g p) ^ 2 := by
  have hinv : HasFDerivAt (fun q => (g q)⁻¹) ((-((g p) ^ 2)⁻¹) • fderiv ℝ g p) p := by
    have h0 := (hasDerivAt_inv hg0).comp_hasFDerivAt p hg.hasFDerivAt
    change HasFDerivAt (fun q => (g q)⁻¹) _ p at h0
    convert h0 using 1
  have hprod := hf.hasFDerivAt.mul hinv
  have hfun : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [hfun]
  unfold directional
  change fderiv ℝ (f * fun q => (g q)⁻¹) p u = _
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp [hg0]
  ring

private theorem directional_cmul_d3 (u : OrbitPlane) (c : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional u (fun q => c * f q) p = c * directional u f p := by
  rw [directional_mul_real u (differentiableAt_const c) hf, directional_const, zero_mul, zero_add]

/-- **Harmonicity of `(1 / 2) ln |∇_μ v|²` for `μ`-Harmonic Functions**:
If `v` is `C³` on an open set `S` (`μ ≠ 0`), solves `conformalLaplacian μ v q = 0` on `S`, and has
nonvanishing gradient `0 < conformalDot μ v v p` at `p ∈ S`, then
`conformalLaplacian μ (fun q => (1 / 2) * Real.log (conformalDot μ v v q)) p = 0`. -/
public theorem conformalLaplacian_half_log_gradSq_of_harmonic
    {μ : ℝ} (_hμ : μ ≠ 0) {S : Set OrbitPlane} (hO : IsOpen S)
    {v : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ S)
    (hv3 : ContDiffOn ℝ 3 v S)
    (hharm : ∀ q ∈ S, conformalLaplacian μ v q = 0)
    (hgrad_pos : 0 < conformalDot μ v v p) :
    conformalLaplacian μ (fun q => (1 / 2 : ℝ) * Real.log (conformalDot μ v v q)) p = 0 := by
  let f : OrbitPlane → ℝ := fun q => μ⁻¹ * dxConformal v q
  let g : OrbitPlane → ℝ := fun q => dyConformal v q
  have hnh : S ∈ 𝓝 p := hO.mem_nhds hp
  have hv_c3 : ContDiffAt ℝ 3 v p := hv3.contDiffAt hnh
  have hf_c2 : ContDiffAt ℝ 2 f p :=
    contDiffAt_const.mul (dir_contDiffAt_d3 (k := 2) (directions 0) hv_c3)
  have hg_c2 : ContDiffAt ℝ 2 g p :=
    dir_contDiffAt_d3 (k := 2) (directions 1) hv_c3
  have hdot_eq : ∀ q, conformalDot μ v v q = (f q) ^ 2 + (g q) ^ 2 := by
    intro q; unfold conformalDot f g; ring
  have hfg_pos : 0 < (f p) ^ 2 + (g p) ^ 2 := by rw [← hdot_eq p]; exact hgrad_pos
  have hfg_ne : (f p) ^ 2 + (g p) ^ 2 ≠ 0 := hfg_pos.ne'
  -- First-order anti-Cauchy-Riemann equations on a neighborhood of `p`:
  have hcr1_ev : ∀ᶠ q in 𝓝 p, dyConformal g q = -(μ⁻¹ * dxConformal f q) := by
    filter_upwards [hnh, hv_c3.eventually (by norm_num)] with q hqS hvq3
    have hl := hharm q hqS
    unfold conformalLaplacian at hl
    have hxd : DifferentiableAt ℝ (dxConformal v) q :=
      (dir_contDiffAt_d3 (k := 1) (directions 0) (hvq3.of_le (by norm_num))).differentiableAt (by decide)
    have hf_dx : dxConformal f q = μ⁻¹ * dxConformal (dxConformal v) q := by
      unfold f dxConformal
      exact directional_cmul_d3 (directions 0) μ⁻¹ hxd
    unfold g
    rw [hf_dx]
    linarith
  have hcr2_ev : ∀ᶠ q in 𝓝 p, dyConformal f q = μ⁻¹ * dxConformal g q := by
    filter_upwards [hv_c3.eventually (by norm_num)] with q hvq3
    have hvq2 : ContDiffAt ℝ 2 v q := hvq3.of_le (by norm_num)
    have hyd : DifferentiableAt ℝ (directional (directions 0) v) q :=
      (dir_contDiffAt_d3 (k := 1) (directions 0) hvq2).differentiableAt (by decide)
    change directional (directions 1) (fun r => μ⁻¹ * directional (directions 0) v r) q =
      μ⁻¹ * directional (directions 0) (directional (directions 1) v) q
    rw [directional_cmul_d3 (directions 1) μ⁻¹ hyd, dir_comm2_d3 hvq2 (directions 1) (directions 0)]
  have hcr1 : dyConformal g p = -(μ⁻¹ * dxConformal f p) := hcr1_ev.self_of_nhds
  have hcr2 : dyConformal f p = μ⁻¹ * dxConformal g p := hcr2_ev.self_of_nhds
  -- Second-order harmonicity of `f` and `g` at `p`:
  have hf_d : DifferentiableAt ℝ f p := hf_c2.differentiableAt (by decide)
  have hg_d : DifferentiableAt ℝ g p := hg_c2.differentiableAt (by decide)
  have hfx_d : DifferentiableAt ℝ (dxConformal f) p :=
    (dir_contDiffAt_d3 (k := 1) (directions 0) hf_c2).differentiableAt (by decide)
  have hfy_d : DifferentiableAt ℝ (dyConformal f) p :=
    (dir_contDiffAt_d3 (k := 1) (directions 1) hf_c2).differentiableAt (by decide)
  have hgx_d : DifferentiableAt ℝ (dxConformal g) p :=
    (dir_contDiffAt_d3 (k := 1) (directions 0) hg_c2).differentiableAt (by decide)
  have hgy_d : DifferentiableAt ℝ (dyConformal g) p :=
    (dir_contDiffAt_d3 (k := 1) (directions 1) hg_c2).differentiableAt (by decide)
  have hlap_f : dyConformal (dyConformal f) p = -(μ⁻¹ ^ 2 * dxConformal (dxConformal f) p) := by
    have h1 : dyConformal (dyConformal f) p = dyConformal (fun q => μ⁻¹ * dxConformal g q) p := by
      unfold dyConformal; exact directional_congr (directions 1) hcr2_ev
    have h2 : dyConformal (fun q => μ⁻¹ * dxConformal g q) p = μ⁻¹ * dyConformal (dxConformal g) p := by
      unfold dyConformal; exact directional_cmul_d3 (directions 1) μ⁻¹ hgx_d
    have h3 : dyConformal (dxConformal g) p = dxConformal (dyConformal g) p :=
      dir_comm2_d3 hg_c2 (directions 1) (directions 0)
    have h4 : dxConformal (dyConformal g) p = dxConformal (fun q => -(μ⁻¹ * dxConformal f q)) p := by
      unfold dxConformal; exact directional_congr (directions 0) hcr1_ev
    have h5 : dxConformal (fun q => -(μ⁻¹ * dxConformal f q)) p = -(μ⁻¹ * dxConformal (dxConformal f) p) := by
      have hfn : (fun q => -(μ⁻¹ * dxConformal f q)) = fun q => (-μ⁻¹) * dxConformal f q :=
        funext fun _ => by ring
      rw [hfn]
      change directional (directions 0) (fun q => (-μ⁻¹) * dxConformal f q) p =
        -(μ⁻¹ * directional (directions 0) (dxConformal f) p)
      rw [directional_cmul_d3 (directions 0) (-μ⁻¹) hfx_d]; ring
    rw [h1, h2, h3, h4, h5]; ring
  have hlap_g : dyConformal (dyConformal g) p = -(μ⁻¹ ^ 2 * dxConformal (dxConformal g) p) := by
    have h1 : dyConformal (dyConformal g) p = dyConformal (fun q => -(μ⁻¹ * dxConformal f q)) p := by
      unfold dyConformal; exact directional_congr (directions 1) hcr1_ev
    have h2 : dyConformal (fun q => -(μ⁻¹ * dxConformal f q)) p = -(μ⁻¹ * dyConformal (dxConformal f) p) := by
      have hfn : (fun q => -(μ⁻¹ * dxConformal f q)) = fun q => (-μ⁻¹) * dxConformal f q :=
        funext fun _ => by ring
      rw [hfn]
      change directional (directions 1) (fun q => (-μ⁻¹) * dxConformal f q) p =
        -(μ⁻¹ * directional (directions 1) (dxConformal f) p)
      rw [directional_cmul_d3 (directions 1) (-μ⁻¹) hfx_d]; ring
    have h3 : dyConformal (dxConformal f) p = dxConformal (dyConformal f) p :=
      dir_comm2_d3 hf_c2 (directions 1) (directions 0)
    have h4 : dxConformal (dyConformal f) p = dxConformal (fun q => μ⁻¹ * dxConformal g q) p := by
      unfold dxConformal; exact directional_congr (directions 0) hcr2_ev
    have h5 : dxConformal (fun q => μ⁻¹ * dxConformal g q) p = μ⁻¹ * dxConformal (dxConformal g) p := by
      unfold dxConformal; exact directional_cmul_d3 (directions 0) μ⁻¹ hgx_d
    rw [h1, h2, h3, h4, h5]; ring
  -- Evaluate first and second derivatives of `L = (1/2) ln(f^2 + g^2)`:
  let Dsq : OrbitPlane → ℝ := fun q => (f q) ^ 2 + (g q) ^ 2
  have hDsq_cont : ContinuousAt Dsq p :=
    ((hf_c2.continuousAt.pow 2).add (hg_c2.continuousAt.pow 2))
  have hDsq_pos_ev : ∀ᶠ q in 𝓝 p, 0 < Dsq q := hDsq_cont.eventually (lt_mem_nhds hfg_pos)
  let L : OrbitPlane → ℝ := fun q => (1 / 2 : ℝ) * Real.log (Dsq q)
  have hLx_ev : ∀ᶠ q in 𝓝 p, dxConformal L q = (f q * dxConformal f q + g q * dxConformal g q) / Dsq q := by
    filter_upwards [hDsq_pos_ev, hf_c2.eventually (by norm_num), hg_c2.eventually (by norm_num)]
      with q hpos hfq hgq
    have hfq_d : DifferentiableAt ℝ f q := hfq.differentiableAt (by decide)
    have hgq_d : DifferentiableAt ℝ g q := hgq.differentiableAt (by decide)
    have hD_d : DifferentiableAt ℝ Dsq q := (hfq_d.pow 2).add (hgq_d.pow 2)
    change directional (directions 0) (fun r => (1 / 2 : ℝ) * Real.log (Dsq r)) q = _
    rw [directional_cmul_d3 (directions 0) (1 / 2) (hD_d.log hpos.ne'),
        directional_log_d3 (directions 0) hD_d hpos.ne']
    have hnum : directional (directions 0) Dsq q =
        2 * f q * dxConformal f q + 2 * g q * dxConformal g q := by
      have hsq : Dsq = fun r => f r * f r + g r * g r := funext fun r => by simp [Dsq, sq]
      rw [hsq, directional_add_fn (directions 0) (hfq_d.fun_mul hfq_d) (hgq_d.fun_mul hgq_d),
          directional_mul_fn (directions 0) hfq_d hfq_d,
          directional_mul_fn (directions 0) hgq_d hgq_d]
      unfold dxConformal; ring
    rw [hnum]
    field_simp [hpos.ne']
  have hLy_ev : ∀ᶠ q in 𝓝 p, dyConformal L q = (f q * dyConformal f q + g q * dyConformal g q) / Dsq q := by
    filter_upwards [hDsq_pos_ev, hf_c2.eventually (by norm_num), hg_c2.eventually (by norm_num)]
      with q hpos hfq hgq
    have hfq_d : DifferentiableAt ℝ f q := hfq.differentiableAt (by decide)
    have hgq_d : DifferentiableAt ℝ g q := hgq.differentiableAt (by decide)
    have hD_d : DifferentiableAt ℝ Dsq q := (hfq_d.pow 2).fun_add (hgq_d.pow 2)
    change directional (directions 1) (fun r => (1 / 2 : ℝ) * Real.log (Dsq r)) q = _
    rw [directional_cmul_d3 (directions 1) (1 / 2) (hD_d.log hpos.ne'),
        directional_log_d3 (directions 1) hD_d hpos.ne']
    have hnum : directional (directions 1) Dsq q =
        2 * f q * dyConformal f q + 2 * g q * dyConformal g q := by
      have hsq : Dsq = fun r => f r * f r + g r * g r := funext fun r => by simp [Dsq, sq]
      rw [hsq, directional_add_fn (directions 1) (hfq_d.fun_mul hfq_d) (hgq_d.fun_mul hgq_d),
          directional_mul_fn (directions 1) hfq_d hfq_d,
          directional_mul_fn (directions 1) hgq_d hgq_d]
      unfold dyConformal; ring
    rw [hnum]
    field_simp [hpos.ne']
  have hD_dp : DifferentiableAt ℝ Dsq p := (hf_d.pow 2).fun_add (hg_d.pow 2)
  have hD_dx : directional (directions 0) Dsq p =
      2 * f p * dxConformal f p + 2 * g p * dxConformal g p := by
    have hsq : Dsq = fun r => f r * f r + g r * g r := funext fun r => by simp [Dsq, sq]
    rw [hsq, directional_add_fn (directions 0) (hf_d.fun_mul hf_d) (hg_d.fun_mul hg_d),
        directional_mul_fn (directions 0) hf_d hf_d,
        directional_mul_fn (directions 0) hg_d hg_d]
    unfold dxConformal; ring
  have hD_dy : directional (directions 1) Dsq p =
      2 * f p * dyConformal f p + 2 * g p * dyConformal g p := by
    have hsq : Dsq = fun r => f r * f r + g r * g r := funext fun r => by simp [Dsq, sq]
    rw [hsq, directional_add_fn (directions 1) (hf_d.fun_mul hf_d) (hg_d.fun_mul hg_d),
        directional_mul_fn (directions 1) hf_d hf_d,
        directional_mul_fn (directions 1) hg_d hg_d]
    unfold dyConformal; ring
  have hLxx : dxConformal (dxConformal L) p =
      (((dxConformal f p) ^ 2 + f p * dxConformal (dxConformal f) p +
          (dxConformal g p) ^ 2 + g p * dxConformal (dxConformal g) p) * Dsq p -
        (f p * dxConformal f p + g p * dxConformal g p) *
          (2 * f p * dxConformal f p + 2 * g p * dxConformal g p)) / (Dsq p) ^ 2 := by
    change directional (directions 0) (dxConformal L) p = _
    rw [directional_congr (directions 0) hLx_ev,
        directional_div_d3 (directions 0) ((hf_d.fun_mul hfx_d).fun_add (hg_d.fun_mul hgx_d)) hD_dp hfg_ne,
        directional_add_fn (directions 0) (hf_d.fun_mul hfx_d) (hg_d.fun_mul hgx_d),
        directional_mul_fn (directions 0) hf_d hfx_d,
        directional_mul_fn (directions 0) hg_d hgx_d,
        hD_dx]
    unfold dxConformal; ring
  have hLyy : dyConformal (dyConformal L) p =
      (((dyConformal f p) ^ 2 + f p * dyConformal (dyConformal f) p +
          (dyConformal g p) ^ 2 + g p * dyConformal (dyConformal g) p) * Dsq p -
        (f p * dyConformal f p + g p * dyConformal g p) *
          (2 * f p * dyConformal f p + 2 * g p * dyConformal g p)) / (Dsq p) ^ 2 := by
    change directional (directions 1) (dyConformal L) p = _
    rw [directional_congr (directions 1) hLy_ev,
        directional_div_d3 (directions 1) ((hf_d.fun_mul hfy_d).fun_add (hg_d.fun_mul hgy_d)) hD_dp hfg_ne,
        directional_add_fn (directions 1) (hf_d.fun_mul hfy_d) (hg_d.fun_mul hgy_d),
        directional_mul_fn (directions 1) hf_d hfy_d,
        directional_mul_fn (directions 1) hg_d hgy_d,
        hD_dy]
    unfold dyConformal; ring
  have hLeq : (fun q => (1 / 2 : ℝ) * Real.log (conformalDot μ v v q)) = L := by
    funext q; simp only [L, Dsq, hdot_eq]
  rw [hLeq]
  unfold conformalLaplacian
  rw [hLxx, hLyy, hlap_f, hlap_g, hcr1, hcr2]
  dsimp only [Dsq]
  field_simp [hfg_ne]
  ring

/-! ### 2. Theorem 1 — Exact Reparametrized Nariai Routhian Subsolution & Axis Matching -/

/-- **Theorem 1(a) — Conformally Reparametrized Nariai Routhian Subsolution Identity**:
For any `C³` `μ`-harmonic function `v` on an open set `S` (`μ ≠ 0`, `0 < Λ`, `0 < C_star`) with
`0 < Real.sin (v p)` and `0 < conformalDot μ v v p` at `p ∈ S`:
1. `routhianConstraintC μ Λ (nariaiComparisonK μ Λ C_star v) (nariaiComparisonU Λ C_star v) (nariaiComparisonY J v) p = (-1 + C_star + (9 * Λ ^ 2 * J ^ 2 / C_star ^ 2) * (Real.sin (v p)) ^ 2) * conformalDot μ v v p`;
2. Whenever `C_star + 9 * Λ ^ 2 * J ^ 2 / C_star ^ 2 ≤ 1` (in particular for
   `C_star = 1 - 16 * Λ ^ 2 * J ^ 2 ≥ 21 / 25` on `Λ * |J| ≤ 1 / 10`),
   `routhianConstraintC μ Λ k_hat u_hat Y_hat p ≤ 0`; and
3. At polar-axis values `v = 0` and `v = π`, `nariaiComparisonY J v` takes the exact Komar
   endpoints `-4 * J` and `+4 * J`. -/
public theorem reparametrized_nariai_routhian_subsolution_identity
    {μ Λ C_star : ℝ} (hμ : μ ≠ 0) (hΛ : 0 < Λ) (hC : 0 < C_star) (J : ℝ)
    {S : Set OrbitPlane} (hO : IsOpen S)
    {v : OrbitPlane → ℝ} {p : OrbitPlane} (hp : p ∈ S)
    (hv3 : ContDiffOn ℝ 3 v S)
    (hharm : ∀ q ∈ S, conformalLaplacian μ v q = 0)
    (hsin_pos : 0 < Real.sin (v p))
    (hgrad_pos : 0 < conformalDot μ v v p) :
    routhianConstraintC μ Λ
        (nariaiComparisonK μ Λ C_star v)
        (nariaiComparisonU Λ C_star v)
        (nariaiComparisonY J v) p =
      (-1 + C_star + (9 * Λ ^ 2 * J ^ 2 / C_star ^ 2) * (Real.sin (v p)) ^ 2) *
        conformalDot μ v v p ∧
    (C_star + 9 * Λ ^ 2 * J ^ 2 / C_star ^ 2 ≤ 1 →
      routhianConstraintC μ Λ
        (nariaiComparisonK μ Λ C_star v)
        (nariaiComparisonU Λ C_star v)
        (nariaiComparisonY J v) p ≤ 0) ∧
    (-2 * J * Real.cos (0 : ℝ) * (3 - (Real.cos (0 : ℝ)) ^ 2) = -4 * J ∧
     -2 * J * Real.cos Real.pi * (3 - (Real.cos Real.pi) ^ 2) = 4 * J) := by
  have hnh : S ∈ 𝓝 p := hO.mem_nhds hp
  have hv_c3 : ContDiffAt ℝ 3 v p := hv3.contDiffAt hnh
  have hv_c2 : ContDiffAt ℝ 2 v p := hv_c3.of_le (by norm_num)
  have hv_d : DifferentiableAt ℝ v p := hv_c2.differentiableAt (by decide)
  have hCL_pos : 0 < C_star / Λ := div_pos hC hΛ
  have hCL_ne : C_star / Λ ≠ 0 := hCL_pos.ne'
  have hsin_ne : Real.sin (v p) ≠ 0 := hsin_pos.ne'
  -- Neighborhood positivity of `sin(v q)` and `conformalDot μ v v q`:
  have hsin_ev : ∀ᶠ q in 𝓝 p, 0 < Real.sin (v q) :=
    (Real.continuous_sin.continuousAt.comp hv_c2.continuousAt).eventually (lt_mem_nhds hsin_pos)
  have hdot_cont : ContinuousAt (conformalDot μ v v) p := by
    unfold conformalDot dxConformal dyConformal
    have h1 := (dir_contDiffAt_d3 (k := 1) (directions 0) hv_c2).continuousAt
    have h2 := (dir_contDiffAt_d3 (k := 1) (directions 1) hv_c2).continuousAt
    exact (continuousAt_const.mul (h1.mul h1)).add (h2.mul h2)
  have hdot_ev : ∀ᶠ q in 𝓝 p, 0 < conformalDot μ v v q :=
    hdot_cont.eventually (lt_mem_nhds hgrad_pos)
  -- First derivatives of `u_hat`:
  have hux : dxConformal (nariaiComparisonU Λ C_star v) p =
      2 * (Real.cos (v p) / Real.sin (v p)) * dxConformal v p := by
    have hsd : DifferentiableAt ℝ (fun q => Real.sin (v q)) p :=
      Real.differentiable_sin.differentiableAt.comp p hv_d
    change directional (directions 0)
      (fun q => Real.log (C_star / Λ) + 2 * Real.log (Real.sin (v q))) p = _
    rw [directional_add_fn (directions 0) (differentiableAt_const _)
          ((differentiableAt_const 2).fun_mul (hsd.log hsin_ne)),
        directional_const, zero_add,
        directional_cmul_d3 (directions 0) 2 (hsd.log hsin_ne),
        directional_log_d3 (directions 0) hsd hsin_ne,
        directional_sin_d3 (directions 0) hv_d]
    unfold dxConformal; ring
  have huy : dyConformal (nariaiComparisonU Λ C_star v) p =
      2 * (Real.cos (v p) / Real.sin (v p)) * dyConformal v p := by
    have hsd : DifferentiableAt ℝ (fun q => Real.sin (v q)) p :=
      Real.differentiable_sin.differentiableAt.comp p hv_d
    change directional (directions 1)
      (fun q => Real.log (C_star / Λ) + 2 * Real.log (Real.sin (v q))) p = _
    rw [directional_add_fn (directions 1) (differentiableAt_const _)
          ((differentiableAt_const 2).fun_mul (hsd.log hsin_ne)),
        directional_const, zero_add,
        directional_cmul_d3 (directions 1) 2 (hsd.log hsin_ne),
        directional_log_d3 (directions 1) hsd hsin_ne,
        directional_sin_d3 (directions 1) hv_d]
    unfold dyConformal; ring
  -- First derivatives of `Y_hat`:
  have hYx : dxConformal (nariaiComparisonY J v) p =
      6 * J * (Real.sin (v p)) ^ 3 * dxConformal v p := by
    have hcd : DifferentiableAt ℝ (fun q => Real.cos (v q)) p :=
      Real.differentiable_cos.differentiableAt.comp p hv_d
    have hfn : nariaiComparisonY J v =
        fun q => (-6 * J) * Real.cos (v q) +
          (2 * J) * (Real.cos (v q) * (Real.cos (v q) * Real.cos (v q))) := by
      funext q; unfold nariaiComparisonY; ring
    change directional (directions 0) (nariaiComparisonY J v) p = _
    rw [hfn,
        directional_add_fn (directions 0) ((differentiableAt_const _).fun_mul hcd)
          ((differentiableAt_const _).fun_mul (hcd.fun_mul (hcd.fun_mul hcd))),
        directional_cmul_d3 (directions 0) (-6 * J) hcd,
        directional_cmul_d3 (directions 0) (2 * J) (hcd.fun_mul (hcd.fun_mul hcd)),
        directional_mul_fn (directions 0) hcd (hcd.fun_mul hcd),
        directional_mul_fn (directions 0) hcd hcd,
        directional_cos_d3 (directions 0) hv_d]
    have hcs : (Real.cos (v p)) ^ 2 = 1 - (Real.sin (v p)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (v p)]
    unfold dxConformal
    linear_combination (-6 * J * Real.sin (v p) * directional (directions 0) v p) * hcs
  have hYy : dyConformal (nariaiComparisonY J v) p =
      6 * J * (Real.sin (v p)) ^ 3 * dyConformal v p := by
    have hcd : DifferentiableAt ℝ (fun q => Real.cos (v q)) p :=
      Real.differentiable_cos.differentiableAt.comp p hv_d
    have hfn : nariaiComparisonY J v =
        fun q => (-6 * J) * Real.cos (v q) +
          (2 * J) * (Real.cos (v q) * (Real.cos (v q) * Real.cos (v q))) := by
      funext q; unfold nariaiComparisonY; ring
    change directional (directions 1) (nariaiComparisonY J v) p = _
    rw [hfn,
        directional_add_fn (directions 1) ((differentiableAt_const _).fun_mul hcd)
          ((differentiableAt_const _).fun_mul (hcd.fun_mul (hcd.fun_mul hcd))),
        directional_cmul_d3 (directions 1) (-6 * J) hcd,
        directional_cmul_d3 (directions 1) (2 * J) (hcd.fun_mul (hcd.fun_mul hcd)),
        directional_mul_fn (directions 1) hcd (hcd.fun_mul hcd),
        directional_mul_fn (directions 1) hcd hcd,
        directional_cos_d3 (directions 1) hv_d]
    have hcs : (Real.cos (v p)) ^ 2 = 1 - (Real.sin (v p)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (v p)]
    unfold dyConformal
    linear_combination (-6 * J * Real.sin (v p) * directional (directions 1) v p) * hcs
  -- Conformal Laplacian of `k_hat = ln(C_star / Λ) + ln(sin v) + (1/2) ln|∇_μ v|²`:
  let Lgrad : OrbitPlane → ℝ := fun q => (1 / 2 : ℝ) * Real.log (conformalDot μ v v q)
  have hLgrad_lap : conformalLaplacian μ Lgrad p = 0 :=
    conformalLaplacian_half_log_gradSq_of_harmonic hμ hO hp hv3 hharm hgrad_pos
  -- Compute `conformalLaplacian μ (fun q => Real.log (Real.sin (v q))) p`:
  let Lsin : OrbitPlane → ℝ := fun q => Real.log (Real.sin (v q))
  have hLsin_x_ev : ∀ᶠ q in 𝓝 p,
      dxConformal Lsin q = (Real.cos (v q) * dxConformal v q) / Real.sin (v q) := by
    filter_upwards [hsin_ev, hv_c2.eventually (by norm_num)] with q hsq hvq
    have hvq_d : DifferentiableAt ℝ v q := hvq.differentiableAt (by decide)
    have hsd : DifferentiableAt ℝ (fun r => Real.sin (v r)) q :=
      Real.differentiable_sin.differentiableAt.comp q hvq_d
    change directional (directions 0) (fun r => Real.log (Real.sin (v r))) q = _
    rw [directional_log_d3 (directions 0) hsd hsq.ne', directional_sin_d3 (directions 0) hvq_d]
    rfl
  have hLsin_y_ev : ∀ᶠ q in 𝓝 p,
      dyConformal Lsin q = (Real.cos (v q) * dyConformal v q) / Real.sin (v q) := by
    filter_upwards [hsin_ev, hv_c2.eventually (by norm_num)] with q hsq hvq
    have hvq_d : DifferentiableAt ℝ v q := hvq.differentiableAt (by decide)
    have hsd : DifferentiableAt ℝ (fun r => Real.sin (v r)) q :=
      Real.differentiable_sin.differentiableAt.comp q hvq_d
    change directional (directions 1) (fun r => Real.log (Real.sin (v r))) q = _
    rw [directional_log_d3 (directions 1) hsd hsq.ne', directional_sin_d3 (directions 1) hvq_d]
    rfl
  have hvx_d : DifferentiableAt ℝ (dxConformal v) p :=
    (dir_contDiffAt_d3 (k := 1) (directions 0) hv_c2).differentiableAt (by decide)
  have hvy_d : DifferentiableAt ℝ (dyConformal v) p :=
    (dir_contDiffAt_d3 (k := 1) (directions 1) hv_c2).differentiableAt (by decide)
  have hcd_p : DifferentiableAt ℝ (fun q => Real.cos (v q)) p :=
    Real.differentiable_cos.differentiableAt.comp p hv_d
  have hsd_p : DifferentiableAt ℝ (fun q => Real.sin (v q)) p :=
    Real.differentiable_sin.differentiableAt.comp p hv_d
  have hLsin_xx : dxConformal (dxConformal Lsin) p =
      (((-Real.sin (v p) * dxConformal v p) * dxConformal v p +
          Real.cos (v p) * dxConformal (dxConformal v) p) * Real.sin (v p) -
        (Real.cos (v p) * dxConformal v p) * (Real.cos (v p) * dxConformal v p)) /
        (Real.sin (v p)) ^ 2 := by
    change directional (directions 0) (dxConformal Lsin) p = _
    rw [directional_congr (directions 0) hLsin_x_ev,
        directional_div_d3 (directions 0) (hcd_p.fun_mul hvx_d) hsd_p hsin_ne,
        directional_mul_fn (directions 0) hcd_p hvx_d,
        directional_cos_d3 (directions 0) hv_d,
        directional_sin_d3 (directions 0) hv_d]
    rfl
  have hLsin_yy : dyConformal (dyConformal Lsin) p =
      (((-Real.sin (v p) * dyConformal v p) * dyConformal v p +
          Real.cos (v p) * dyConformal (dyConformal v) p) * Real.sin (v p) -
        (Real.cos (v p) * dyConformal v p) * (Real.cos (v p) * dyConformal v p)) /
        (Real.sin (v p)) ^ 2 := by
    change directional (directions 1) (dyConformal Lsin) p = _
    rw [directional_congr (directions 1) hLsin_y_ev,
        directional_div_d3 (directions 1) (hcd_p.fun_mul hvy_d) hsd_p hsin_ne,
        directional_mul_fn (directions 1) hcd_p hvy_d,
        directional_cos_d3 (directions 1) hv_d,
        directional_sin_d3 (directions 1) hv_d]
    rfl
  -- Differentiability of `Lgrad` up to second order at `p` to split `conformalLaplacian`:
  have hdot_c2 : ContDiffAt ℝ 2 (conformalDot μ v v) p := by
    unfold conformalDot dxConformal dyConformal
    have h1 := dir_contDiffAt_d3 (k := 2) (directions 0) hv_c3
    have h2 := dir_contDiffAt_d3 (k := 2) (directions 1) hv_c3
    exact (contDiffAt_const.mul (h1.mul h1)).add (h2.mul h2)
  have hLgrad_c2 : ContDiffAt ℝ 2 Lgrad p :=
    contDiffAt_const.mul (hdot_c2.log hgrad_pos.ne')
  have hLsin_c2 : ContDiffAt ℝ 2 Lsin p :=
    (Real.contDiff_sin.contDiffAt.comp p hv_c2).log hsin_ne
  have hk_ev' : ∀ᶠ q in 𝓝 p,
      nariaiComparisonK μ Λ C_star v q =
        Real.log (C_star / Λ) + Lsin q + Lgrad q := by
    filter_upwards [hsin_ev] with q hsq
    unfold nariaiComparisonK Lgrad Lsin
    rw [Real.log_mul hCL_ne hsq.ne']
  have hk_lap : conformalLaplacian μ (nariaiComparisonK μ Λ C_star v) p =
      -(conformalDot μ v v p / (Real.sin (v p)) ^ 2) := by
    have hkx_ev : ∀ᶠ q in 𝓝 p,
        dxConformal (nariaiComparisonK μ Λ C_star v) q =
          dxConformal Lsin q + dxConformal Lgrad q := by
      filter_upwards [hk_ev'.eventually_nhds, hLsin_c2.eventually (by norm_num),
        hLgrad_c2.eventually (by norm_num)] with q hkq hsc hgc
      have hsd_q : DifferentiableAt ℝ Lsin q := hsc.differentiableAt (by decide)
      have hgd_q : DifferentiableAt ℝ Lgrad q := hgc.differentiableAt (by decide)
      change directional (directions 0) (nariaiComparisonK μ Λ C_star v) q = _
      rw [directional_congr (directions 0) hkq,
          directional_add_fn (directions 0) ((differentiableAt_const _).fun_add hsd_q) hgd_q,
          directional_add_fn (directions 0) (differentiableAt_const _) hsd_q,
          directional_const, zero_add]
      rfl
    have hky_ev : ∀ᶠ q in 𝓝 p,
        dyConformal (nariaiComparisonK μ Λ C_star v) q =
          dyConformal Lsin q + dyConformal Lgrad q := by
      filter_upwards [hk_ev'.eventually_nhds, hLsin_c2.eventually (by norm_num),
        hLgrad_c2.eventually (by norm_num)] with q hkq hsc hgc
      have hsd_q : DifferentiableAt ℝ Lsin q := hsc.differentiableAt (by decide)
      have hgd_q : DifferentiableAt ℝ Lgrad q := hgc.differentiableAt (by decide)
      change directional (directions 1) (nariaiComparisonK μ Λ C_star v) q = _
      rw [directional_congr (directions 1) hkq,
          directional_add_fn (directions 1) ((differentiableAt_const _).fun_add hsd_q) hgd_q,
          directional_add_fn (directions 1) (differentiableAt_const _) hsd_q,
          directional_const, zero_add]
      rfl
    have hLsx_d : DifferentiableAt ℝ (dxConformal Lsin) p :=
      (dir_contDiffAt_d3 (k := 1) (directions 0) hLsin_c2).differentiableAt (by decide)
    have hLgx_d : DifferentiableAt ℝ (dxConformal Lgrad) p :=
      (dir_contDiffAt_d3 (k := 1) (directions 0) hLgrad_c2).differentiableAt (by decide)
    have hLsy_d : DifferentiableAt ℝ (dyConformal Lsin) p :=
      (dir_contDiffAt_d3 (k := 1) (directions 1) hLsin_c2).differentiableAt (by decide)
    have hLgy_d : DifferentiableAt ℝ (dyConformal Lgrad) p :=
      (dir_contDiffAt_d3 (k := 1) (directions 1) hLgrad_c2).differentiableAt (by decide)
    unfold conformalLaplacian
    have hxx_split : dxConformal (dxConformal (nariaiComparisonK μ Λ C_star v)) p =
        dxConformal (dxConformal Lsin) p + dxConformal (dxConformal Lgrad) p := by
      change directional (directions 0) (dxConformal (nariaiComparisonK μ Λ C_star v)) p = _
      rw [directional_congr (directions 0) hkx_ev]
      exact directional_add_fn (directions 0) hLsx_d hLgx_d
    have hyy_split : dyConformal (dyConformal (nariaiComparisonK μ Λ C_star v)) p =
        dyConformal (dyConformal Lsin) p + dyConformal (dyConformal Lgrad) p := by
      change directional (directions 1) (dyConformal (nariaiComparisonK μ Λ C_star v)) p = _
      rw [directional_congr (directions 1) hky_ev]
      exact directional_add_fn (directions 1) hLsy_d hLgy_d
    rw [hxx_split, hyy_split]
    unfold conformalLaplacian at hLgrad_lap
    have hvp_lap := hharm p hp
    unfold conformalLaplacian at hvp_lap
    have hlg_yy : dyConformal (dyConformal Lgrad) p = -(μ⁻¹ ^ 2 * dxConformal (dxConformal Lgrad) p) := by
      linarith
    have hv_yy : dyConformal (dyConformal v) p = -(μ⁻¹ ^ 2 * dxConformal (dxConformal v) p) := by
      linarith
    have hcs2 : (Real.cos (v p)) ^ 2 = 1 - (Real.sin (v p)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (v p)]
    rw [hLsin_xx, hLsin_yy, hlg_yy, hv_yy]
    unfold conformalDot
    field_simp [hsin_ne, hμ]
    linear_combination
      -(dxConformal v p ^ 2 + μ ^ 2 * dyConformal v p ^ 2) * hcs2
  -- Exponential terms `exp(2 k_hat - u_hat)` and `exp(-2 u_hat)`:
  have hexp_2ku :
      Real.exp (2 * nariaiComparisonK μ Λ C_star v p - nariaiComparisonU Λ C_star v p) =
        (C_star / Λ) * conformalDot μ v v p := by
    unfold nariaiComparisonK nariaiComparisonU
    rw [Real.log_mul hCL_ne hsin_ne]
    have hlin :
        2 * (Real.log (C_star / Λ) + Real.log (Real.sin (v p)) +
            (1 / 2 : ℝ) * Real.log (conformalDot μ v v p)) -
          (Real.log (C_star / Λ) + 2 * Real.log (Real.sin (v p))) =
        Real.log (C_star / Λ) + Real.log (conformalDot μ v v p) := by ring
    rw [hlin, Real.exp_add, Real.exp_log hCL_pos, Real.exp_log hgrad_pos]
  have hexp_m2u :
      Real.exp (-(2 * nariaiComparisonU Λ C_star v p)) =
        (Λ / C_star) ^ 2 / (Real.sin (v p)) ^ 4 := by
    unfold nariaiComparisonU
    have hlin :
        -(2 * (Real.log (C_star / Λ) + 2 * Real.log (Real.sin (v p)))) =
          -(2 * Real.log (C_star / Λ)) - 4 * Real.log (Real.sin (v p)) := by ring
    rw [hlin, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_neg,
        show (2 : ℝ) * Real.log (C_star / Λ) = ((2 : ℕ) : ℝ) * Real.log (C_star / Λ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hCL_pos,
        show (4 : ℝ) * Real.log (Real.sin (v p)) = ((4 : ℕ) : ℝ) * Real.log (Real.sin (v p)) by norm_num,
        Real.exp_nat_mul, Real.exp_log hsin_pos]
    field_simp [hC.ne', hΛ.ne', hsin_ne]
  -- Assemble `routhianConstraintC`:
  have hmain :
      routhianConstraintC μ Λ
          (nariaiComparisonK μ Λ C_star v)
          (nariaiComparisonU Λ C_star v)
          (nariaiComparisonY J v) p =
        (-1 + C_star + (9 * Λ ^ 2 * J ^ 2 / C_star ^ 2) * (Real.sin (v p)) ^ 2) *
          conformalDot μ v v p := by
    unfold routhianConstraintC
    rw [hk_lap, hexp_2ku, hexp_m2u]
    have hdot_u : conformalDot μ (nariaiComparisonU Λ C_star v) (nariaiComparisonU Λ C_star v) p =
        4 * ((Real.cos (v p)) ^ 2 / (Real.sin (v p)) ^ 2) * conformalDot μ v v p := by
      unfold conformalDot
      rw [hux, huy]
      field_simp [hsin_ne]
      ring
    have hdot_Y : conformalDot μ (nariaiComparisonY J v) (nariaiComparisonY J v) p =
        36 * J ^ 2 * (Real.sin (v p)) ^ 6 * conformalDot μ v v p := by
      unfold conformalDot
      rw [hYx, hYy]
      ring
    have hcs2 : (Real.cos (v p)) ^ 2 = 1 - (Real.sin (v p)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (v p)]
    rw [hdot_u, hdot_Y, hcs2]
    field_simp [hC.ne', hΛ.ne', hsin_ne]
    ring
  refine ⟨hmain, fun hsub => ?_, ⟨by simp [Real.cos_zero]; ring, by simp [Real.cos_pi]; ring⟩⟩
  rw [hmain]
  have hsin_le : (Real.sin (v p)) ^ 2 ≤ 1 := Real.sin_sq_le_one (v p)
  have hterm_nonneg : 0 ≤ 9 * Λ ^ 2 * J ^ 2 / C_star ^ 2 := by positivity
  have hcoef : -1 + C_star + (9 * Λ ^ 2 * J ^ 2 / C_star ^ 2) * (Real.sin (v p)) ^ 2 ≤ 0 := by
    nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg hcoef hgrad_pos.le

/-- **Explicit Rational Verification of `C_* = 1 - 16 Λ² J²` on `Λ |J| ≤ 1 / 10`**:
Whenever `0 < Λ` and `Λ * |J| ≤ 1 / 10`, choosing `C_star = 1 - 16 * Λ ^ 2 * J ^ 2` gives
`21 / 25 ≤ C_star`, `C_star ≤ 1`, and `C_star + 9 * Λ ^ 2 * J ^ 2 / C_star ^ 2 ≤ 1`. -/
public theorem nariai_comparison_cstar_ten_percent_spin
    {Λ J : ℝ} (hΛ : 0 < Λ) (hJ : Λ * |J| ≤ 1 / 10) :
    let C_star : ℝ := 1 - 16 * Λ ^ 2 * J ^ 2
    (21 / 25 : ℝ) ≤ C_star ∧ C_star ≤ 1 ∧
    C_star + 9 * Λ ^ 2 * J ^ 2 / C_star ^ 2 ≤ 1 := by
  dsimp only
  have hLJ_nn : 0 ≤ Λ * |J| := mul_nonneg hΛ.le (abs_nonneg J)
  have hsq : Λ ^ 2 * J ^ 2 ≤ 1 / 100 := by
    have h1 : (Λ * |J|) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
    have h2 : (Λ * |J|) ^ 2 = Λ ^ 2 * J ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  have hsq_nn : 0 ≤ Λ ^ 2 * J ^ 2 := by positivity
  have hC_low : (21 / 25 : ℝ) ≤ 1 - 16 * Λ ^ 2 * J ^ 2 := by linarith
  have hC_hi : 1 - 16 * Λ ^ 2 * J ^ 2 ≤ 1 := by linarith
  have hC_pos : 0 < 1 - 16 * Λ ^ 2 * J ^ 2 := by linarith
  have hC2_low : (441 / 625 : ℝ) ≤ (1 - 16 * Λ ^ 2 * J ^ 2) ^ 2 := by nlinarith
  refine ⟨hC_low, hC_hi, ?_⟩
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (sq_pos_of_pos hC_pos)]
  have hsub : 1 - (1 - 16 * Λ ^ 2 * J ^ 2) = 16 * (Λ ^ 2 * J ^ 2) := by ring
  rw [hsub]
  nlinarith

/-! ### 3. Theorem 1(b) — Pointwise Horizon-Density Cancellation & `μ`-Free Log-Area Inequality -/

/-- **Theorem 1(b) — Pointwise Horizon-Density Cancellation & Modulus-Free Log-Area Inequality**:
1. At any horizon point where `0 < Λ`, `0 < C_star`, `0 < A_i`, `0 < sin_vi`, `0 < vi_y`, and
   `sin_vi * vi_y = (4 * Real.pi / A_i) * Real.exp ki`, the horizon conformal-factor difference
   cancels `ki` pointwise:
   `Real.log ((C_star / Λ) * sin_vi) + (1 / 2) * Real.log (vi_X ^ 2 + vi_y ^ 2) - ki =
      Real.log (4 * Real.pi * C_star / (Λ * A_i)) + (1 / 2) * Real.log (1 + vi_X ^ 2 / vi_y ^ 2)`.
2. Consequently, for continuous nonnegative horizon densities `h_b, h_c` on `[0, π]` with fluxes
   `m_b = ∫_0^π h_b`, `m_c = ∫_0^π h_c`, any Routhian boundary comparison
   `(∫_0^π h_b * diff_b) + (∫_0^π h_c * diff_c) ≤ 0` forces the `μ`-independent area bound
   `0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) + m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star))`. -/
public theorem horizon_cumulative_flux_density_cancellation_and_log_area_bound
    {Λ C_star : ℝ} (hΛ : 0 < Λ) (hC : 0 < C_star) :
    (∀ {A_i sin_vi vi_X vi_y ki : ℝ},
      0 < A_i → 0 < sin_vi → 0 < vi_y →
      sin_vi * vi_y = (4 * Real.pi / A_i) * Real.exp ki →
      Real.log ((C_star / Λ) * sin_vi) + (1 / 2 : ℝ) * Real.log (vi_X ^ 2 + vi_y ^ 2) - ki =
        Real.log (4 * Real.pi * C_star / (Λ * A_i)) +
          (1 / 2 : ℝ) * Real.log (1 + vi_X ^ 2 / vi_y ^ 2)) ∧
    (∀ {A_b A_c m_b m_c : ℝ} {h_b h_c r_b r_c : ℝ → ℝ},
      0 < A_b → 0 < A_c →
      ContinuousOn h_b (Icc 0 Real.pi) → ContinuousOn h_c (Icc 0 Real.pi) →
      ContinuousOn r_b (Icc 0 Real.pi) → ContinuousOn r_c (Icc 0 Real.pi) →
      (∀ y ∈ Icc 0 Real.pi, 0 ≤ h_b y ∧ 0 ≤ r_b y) →
      (∀ y ∈ Icc 0 Real.pi, 0 ≤ h_c y ∧ 0 ≤ r_c y) →
      (∫ y in (0 : ℝ)..Real.pi, h_b y) = m_b →
      (∫ y in (0 : ℝ)..Real.pi, h_c y) = m_c →
      (∫ y in (0 : ℝ)..Real.pi,
          h_b y * (Real.log (4 * Real.pi * C_star / (Λ * A_b)) +
            (1 / 2 : ℝ) * Real.log (1 + r_b y))) +
        (∫ y in (0 : ℝ)..Real.pi,
          h_c y * (Real.log (4 * Real.pi * C_star / (Λ * A_c)) +
            (1 / 2 : ℝ) * Real.log (1 + r_c y))) ≤ 0 →
      0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) +
            m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star))) := by
  refine ⟨?_, ?_⟩
  · intro A_i sin_vi vi_X vi_y ki hAi hsin hvy hmatch
    have hpi : 0 < 4 * Real.pi := by positivity
    have hexp_ki : Real.exp ki = (A_i / (4 * Real.pi)) * (sin_vi * vi_y) := by
      have h1 : (A_i / (4 * Real.pi)) * ((4 * Real.pi / A_i) * Real.exp ki) = Real.exp ki := by
        field_simp [hAi.ne', Real.pi_ne_zero]
      rw [← h1, ← hmatch]
    have hki_eq : ki = Real.log (A_i / (4 * Real.pi)) + Real.log sin_vi + Real.log vi_y := by
      have h1 := congrArg Real.log hexp_ki
      rw [Real.log_exp,
          Real.log_mul (div_pos hAi hpi).ne' (mul_pos hsin hvy).ne',
          Real.log_mul hsin.ne' hvy.ne'] at h1
      linarith
    have hgrad_split :
        (1 / 2 : ℝ) * Real.log (vi_X ^ 2 + vi_y ^ 2) =
          Real.log vi_y + (1 / 2 : ℝ) * Real.log (1 + vi_X ^ 2 / vi_y ^ 2) := by
      have hfac : vi_X ^ 2 + vi_y ^ 2 = vi_y ^ 2 * (1 + vi_X ^ 2 / vi_y ^ 2) := by
        field_simp [hvy.ne']; ring
      have h1pos : 0 < 1 + vi_X ^ 2 / vi_y ^ 2 := by positivity
      rw [hfac, Real.log_mul (sq_pos_of_pos hvy).ne' h1pos.ne', Real.log_pow,
          Nat.cast_ofNat]
      ring
    have hfirst : Real.log ((C_star / Λ) * sin_vi) = Real.log (C_star / Λ) + Real.log sin_vi :=
      Real.log_mul (div_pos hC hΛ).ne' hsin.ne'
    have htarget :
        Real.log (4 * Real.pi * C_star / (Λ * A_i)) =
          Real.log (C_star / Λ) - Real.log (A_i / (4 * Real.pi)) := by
      have hrat : 4 * Real.pi * C_star / (Λ * A_i) = (C_star / Λ) / (A_i / (4 * Real.pi)) := by
        field_simp [hΛ.ne', hAi.ne', Real.pi_ne_zero]
      rw [hrat, Real.log_div (div_pos hC hΛ).ne' (div_pos hAi hpi).ne']
    rw [hfirst, hgrad_split, hki_eq, htarget]
    ring
  · intro A_b A_c m_b m_c h_b h_c r_b r_c hAb hAc hhb_c hhc_c hrb_c hrc_c
      hhb_nn hhc_nn hmb hmc hineq
    have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have hlog_inv (A : ℝ) (hA : 0 < A) :
        Real.log (4 * Real.pi * C_star / (Λ * A)) =
          -Real.log (Λ * A / (4 * Real.pi * C_star)) := by
      have hpos1 : 0 < 4 * Real.pi * C_star := by positivity
      have hpos2 : 0 < Λ * A := mul_pos hΛ hA
      rw [← Real.log_inv, inv_div]
    have hint_lower (h r : ℝ → ℝ) (A m : ℝ) (hA : 0 < A)
        (hh_c : ContinuousOn h (Icc 0 Real.pi)) (hr_c : ContinuousOn r (Icc 0 Real.pi))
        (hnn : ∀ y ∈ Icc 0 Real.pi, 0 ≤ h y ∧ 0 ≤ r y)
        (hm : (∫ y in (0 : ℝ)..Real.pi, h y) = m) :
        -m * Real.log (Λ * A / (4 * Real.pi * C_star)) ≤
          ∫ y in (0 : ℝ)..Real.pi,
            h y * (Real.log (4 * Real.pi * C_star / (Λ * A)) +
              (1 / 2 : ℝ) * Real.log (1 + r y)) := by
      have h1 : IntervalIntegrable (fun y => h y * Real.log (4 * Real.pi * C_star / (Λ * A)))
          volume 0 Real.pi := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hpi_le]
        exact hh_c.mul continuousOn_const
      have h2 : IntervalIntegrable
          (fun y => h y * ((1 / 2 : ℝ) * Real.log (1 + r y))) volume 0 Real.pi := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hpi_le]
        refine hh_c.mul (continuousOn_const.mul ?_)
        refine ContinuousOn.log (continuousOn_const.add hr_c) ?_
        intro y hy; linarith [(hnn y hy).2]
      have hsplit :
          (∫ y in (0 : ℝ)..Real.pi,
            h y * (Real.log (4 * Real.pi * C_star / (Λ * A)) +
              (1 / 2 : ℝ) * Real.log (1 + r y))) =
          (∫ y in (0 : ℝ)..Real.pi, h y * Real.log (4 * Real.pi * C_star / (Λ * A))) +
          (∫ y in (0 : ℝ)..Real.pi, h y * ((1 / 2 : ℝ) * Real.log (1 + r y))) := by
        rw [← intervalIntegral.integral_add h1 h2]
        refine intervalIntegral.integral_congr fun y _ => by ring
      have hconst :
          (∫ y in (0 : ℝ)..Real.pi, h y * Real.log (4 * Real.pi * C_star / (Λ * A))) =
            -m * Real.log (Λ * A / (4 * Real.pi * C_star)) := by
        rw [intervalIntegral.integral_mul_const, hm, hlog_inv A hA]
        ring
      have hrem_nn : 0 ≤ ∫ y in (0 : ℝ)..Real.pi, h y * ((1 / 2 : ℝ) * Real.log (1 + r y)) := by
        refine intervalIntegral.integral_nonneg hpi_le fun y hy => ?_
        have hlog_nn : 0 ≤ Real.log (1 + r y) :=
          Real.log_nonneg (by linarith [(hnn y hy).2])
        have hhy : 0 ≤ h y := (hnn y hy).1
        positivity
      rw [hsplit, hconst]
      linarith
    have hlb := hint_lower h_b r_b A_b m_b hAb hhb_c hrb_c hhb_nn hmb
    have hlc := hint_lower h_c r_c A_c m_c hAc hhc_c hrc_c hhc_nn hmc
    linarith

/-! ### 4. Theorem 3 — Modulus-Independent Small-Spin Area Floor & Slow-Rotation Window -/

/-- **Theorem 3 — Modulus-Independent Small-Spin Area Floor & Slow-Rotation Entry**:
1. Whenever `0 < Λ`, `0 < A_b`, `0 < A_c`, `0 < m_b`, `0 < m_c`, `0 < C_star ≤ 1`,
   `0 ≤ m_b ln(Λ A_b / (4 π C_*)) + m_c ln(Λ A_c / (4 π C_*))`, `Λ A_b ≤ 12 π`, `Λ A_c ≤ 12 π`,
   and `|fluxLogRatioSigma m_b m_c| ≤ S₀`, both horizons satisfy the `μ`-independent floor
   `4 * Real.pi * C_star * (C_star / 3) ^ Real.exp (2 * S₀) ≤ Λ * min A_b A_c`.
2. Furthermore, `0 < smallSpinSlowRotationWindow Λ S₀`, and when the log-area bound holds at
   `C_star = 1 - 16 * Λ ^ 2 * J ^ 2`, every spin `|J| ≤ smallSpinSlowRotationWindow Λ S₀` satisfies
   `Λ * |J| ≤ 1 / 10` and `|J| ≤ slowRotationThresholdJ0 Λ A_b A_c` across **all** moduli `μ > 0`. -/
public theorem small_spin_modulus_independent_area_floor_and_slow_rotation_entry
    {Λ S₀ : ℝ} (hΛ : 0 < Λ) :
    0 < smallSpinSlowRotationWindow Λ S₀ ∧
    (∀ {A_b A_c m_b m_c C_star : ℝ},
      0 < A_b → 0 < A_c → 0 < m_b → 0 < m_c →
      0 < C_star → C_star ≤ 1 →
      0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) +
            m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star)) →
      Λ * A_b ≤ 12 * Real.pi →
      Λ * A_c ≤ 12 * Real.pi →
      |fluxLogRatioSigma m_b m_c| ≤ S₀ →
      4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c) ∧
    (∀ {J A_b A_c m_b m_c : ℝ},
      0 < A_b → 0 < A_c → 0 < m_b → 0 < m_c →
      |J| ≤ smallSpinSlowRotationWindow Λ S₀ →
      0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * (1 - 16 * Λ ^ 2 * J ^ 2))) +
            m_c * Real.log (Λ * A_c / (4 * Real.pi * (1 - 16 * Λ ^ 2 * J ^ 2))) →
      Λ * A_b ≤ 12 * Real.pi →
      Λ * A_c ≤ 12 * Real.pi →
      |fluxLogRatioSigma m_b m_c| ≤ S₀ →
      Λ * |J| ≤ 1 / 10 ∧ |J| ≤ slowRotationThresholdJ0 Λ A_b A_c) := by
  have hwin_pos : 0 < smallSpinSlowRotationWindow Λ S₀ := by
    unfold smallSpinSlowRotationWindow
    refine lt_min (by positivity) ?_
    have hrpow_pos : 0 < (7 / 25 : ℝ) ^ Real.exp (2 * S₀) :=
      Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hfloor :
      ∀ {A_b A_c m_b m_c C_star : ℝ},
        0 < A_b → 0 < A_c → 0 < m_b → 0 < m_c →
        0 < C_star → C_star ≤ 1 →
        0 ≤ m_b * Real.log (Λ * A_b / (4 * Real.pi * C_star)) +
              m_c * Real.log (Λ * A_c / (4 * Real.pi * C_star)) →
        Λ * A_b ≤ 12 * Real.pi →
        Λ * A_c ≤ 12 * Real.pi →
        |fluxLogRatioSigma m_b m_c| ≤ S₀ →
        4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c := by
    intro A_b A_c m_b m_c C_star hAb hAc hmb hmc hC hC1 hlog_sum hAb_hi hAc_hi hsig
    rcases flux_ratio_bounds_of_abs_sigma_le hmb hmc hsig with ⟨_, hbc_hi, _, hcb_hi⟩
    have h4piC : 0 < 4 * Real.pi * C_star := by positivity
    have h3C_ge1 : 1 ≤ 3 / C_star := by
      rw [one_le_div hC]; linarith
    have hlog3C_nn : 0 ≤ Real.log (3 / C_star) := Real.log_nonneg h3C_ge1
    have hsingle (A₁ A₂ m₁ m₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
        (hm₁ : 0 < m₁) (_hm₂ : 0 < m₂)
        (hsum : 0 ≤ m₁ * Real.log (Λ * A₁ / (4 * Real.pi * C_star)) +
                      m₂ * Real.log (Λ * A₂ / (4 * Real.pi * C_star)))
        (hA₂_hi : Λ * A₂ ≤ 12 * Real.pi)
        (hrat_hi : m₂ / m₁ ≤ Real.exp (2 * S₀)) :
        4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * A₁ := by
      have hA₂_rat : Λ * A₂ / (4 * Real.pi * C_star) ≤ 3 / C_star := by
        rw [div_le_div_iff₀ h4piC hC]
        nlinarith [Real.pi_pos, hC, hA₂_hi]
      have hlog_A₂ : Real.log (Λ * A₂ / (4 * Real.pi * C_star)) ≤ Real.log (3 / C_star) :=
        Real.log_le_log (div_pos (mul_pos hΛ hA₂) h4piC) hA₂_rat
      have hdiv_sum :
          -(m₂ / m₁) * Real.log (3 / C_star) ≤ Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
        have h1 : -(m₂ * Real.log (3 / C_star)) ≤
            m₁ * Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
          nlinarith [_hm₂, hlog_A₂, hsum]
        have h2 : (-(m₂ * Real.log (3 / C_star))) / m₁ ≤
            Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
          rw [div_le_iff₀ hm₁]; linarith
        linarith [show (-(m₂ * Real.log (3 / C_star))) / m₁ = -(m₂ / m₁) * Real.log (3 / C_star)
          by ring]
      have hexp_bound :
          -Real.exp (2 * S₀) * Real.log (3 / C_star) ≤
            Real.log (Λ * A₁ / (4 * Real.pi * C_star)) := by
        have hmul : (m₂ / m₁) * Real.log (3 / C_star) ≤
            Real.exp (2 * S₀) * Real.log (3 / C_star) :=
          mul_le_mul_of_nonneg_right hrat_hi hlog3C_nn
        linarith
      have hrpow_log :
          Real.log ((C_star / 3) ^ Real.exp (2 * S₀)) =
            -Real.exp (2 * S₀) * Real.log (3 / C_star) := by
        rw [Real.log_rpow (by positivity),
            show C_star / 3 = (3 / C_star)⁻¹ by field_simp [hC.ne'],
            Real.log_inv]
        ring
      rw [← hrpow_log] at hexp_bound
      have hrpow_le :
          (C_star / 3) ^ Real.exp (2 * S₀) ≤ Λ * A₁ / (4 * Real.pi * C_star) := by
        have h := Real.exp_le_exp.mpr hexp_bound
        rwa [Real.exp_log (Real.rpow_pos_of_pos (by positivity) _),
             Real.exp_log (div_pos (mul_pos hΛ hA₁) h4piC)] at h
      exact (le_div_iff₀' h4piC).mp hrpow_le
    have hb_fl := hsingle A_b A_c m_b m_c hAb hAc hmb hmc hlog_sum hAc_hi hcb_hi
    have hc_fl := hsingle A_c A_b m_c m_b hAc hAb hmc hmb (by linarith) hAb_hi hbc_hi
    rw [mul_min_of_nonneg _ _ hΛ.le]
    exact le_min hb_fl hc_fl
  refine ⟨hwin_pos, hfloor, ?_⟩
  intro J A_b A_c m_b m_c hAb hAc hmb hmc hJ_win hlog_sum hAb_hi hAc_hi hsig
  have hJ_1 : |J| ≤ 1 / (10 * Λ) := le_trans hJ_win (min_le_left _ _)
  have hLJ : Λ * |J| ≤ 1 / 10 := by
    have h1 := mul_le_mul_of_nonneg_left hJ_1 hΛ.le
    have h2 : Λ * (1 / (10 * Λ)) = 1 / 10 := by field_simp [hΛ.ne']
    linarith
  rcases nariai_comparison_cstar_ten_percent_spin hΛ hLJ with ⟨hC_low, hC_hi, _⟩
  let C_star : ℝ := 1 - 16 * Λ ^ 2 * J ^ 2
  have hC_pos : 0 < C_star := lt_of_lt_of_le (by norm_num) hC_low
  have hmin_fl :
      4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c :=
    hfloor hAb hAc hmb hmc hC_pos hC_hi hlog_sum hAb_hi hAc_hi hsig
  have hrpow_mono :
      (7 / 25 : ℝ) ^ Real.exp (2 * S₀) ≤ (C_star / 3) ^ Real.exp (2 * S₀) := by
    refine Real.rpow_le_rpow (by norm_num) ?_ (Real.exp_pos _).le
    dsimp only [C_star] at hC_low ⊢
    linarith
  have hnum_fl :
      4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀)) ≤ Λ * min A_b A_c := by
    have h1 : 4 * Real.pi * (21 / 25 : ℝ) ≤ 4 * Real.pi * C_star := by
      dsimp only [C_star] at hC_low ⊢
      nlinarith [Real.pi_pos, hC_low]
    have h2 : 0 ≤ (7 / 25 : ℝ) ^ Real.exp (2 * S₀) := (Real.rpow_pos_of_pos (by norm_num) _).le
    have h3 : 4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀)) ≤
        4 * Real.pi * C_star * ((C_star / 3) ^ Real.exp (2 * S₀)) :=
      mul_le_mul h1 hrpow_mono h2 (by positivity)
    exact le_trans h3 hmin_fl
  have hmin_div :
      (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ ≤ min A_b A_c := by
    rw [div_le_iff₀' hΛ]; exact hnum_fl
  have hJ_2 :
      |J| ≤ (((10 : ℝ) ^ 23)⁻¹ / Λ) *
        (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4 :=
    le_trans hJ_win (min_le_right _ _)
  have hpow4 :
      ((4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ) ^ 4 ≤
        (min A_b A_c) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hmin_div 4
  have hrew :
      (((10 : ℝ) ^ 23)⁻¹ / Λ) *
          (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4 =
        ((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 *
          ((4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ) ^ 4 := by
    field_simp [hΛ.ne']
  refine ⟨hLJ, ?_⟩
  unfold slowRotationThresholdJ0
  calc |J|
      ≤ (((10 : ℝ) ^ 23)⁻¹ / Λ) *
          (4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) ^ 4 := hJ_2
    _ = ((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 *
          ((4 * Real.pi * (21 / 25 : ℝ) * ((7 / 25 : ℝ) ^ Real.exp (2 * S₀))) / Λ) ^ 4 := hrew
    _ ≤ ((10 : ℝ) ^ 23)⁻¹ * Λ ^ 3 * (min A_b A_c) ^ 4 :=
          mul_le_mul_of_nonneg_left hpow4 (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness
end
