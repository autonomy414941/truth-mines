module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Statement.HorizonModel
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Differential identities of the conformal Einstein equations -/
@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

private theorem dir_diffAt {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (v : OrbitPlane) (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (directional v f) p :=
  (directional_contDiffAt (n := 1) v hf).differentiableAt (by decide)

/-- Two constant-direction derivatives commute for a twice differentiable field. -/
theorem dir_comm2 {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 2 f p) (u v : OrbitPlane) :
    directional u (directional v f) p = directional v (directional u f) p := by
  have hsym := hf.isSymmSndFDerivAt (n := 2) (by norm_num)
  have hd (u' w' : OrbitPlane) :
      directional u' (directional w' f) p = fderiv ℝ (fderiv ℝ f) p u' w' :=
    directional_compL u' (ContinuousLinearMap.apply ℝ ℝ w')
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [hd u v, hd v u, hsym.eq u v]

/-- Exchange the outer two entries of the third derivative. -/
theorem dir_comm3_outer {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : ContDiffAt ℝ 3 f p) (u v w : OrbitPlane) :
    directional u (directional v (directional w f)) p =
      directional v (directional u (directional w f)) p :=
  dir_comm2 (directional_contDiffAt (n := 2) w hf) u v

/-- Exchange the inner two entries of the third derivative on an open set. -/
theorem dir_comm3_inner {f : OrbitPlane → ℝ} {Ω : Set OrbitPlane} {p : OrbitPlane}
    (hO : IsOpen Ω) (hf : ContDiffOn ℝ 3 f Ω) (hp : p ∈ Ω) (u v w : OrbitPlane) :
    directional u (directional v (directional w f)) p =
      directional u (directional w (directional v f)) p := by
  refine directional_congr u ?_
  filter_upwards [hO.mem_nhds hp] with q hq
  exact dir_comm2 ((hf.contDiffAt (hO.mem_nhds hq)).of_le (by norm_num)) v w

private theorem diffAt_div_cr {f g : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hne : g p ≠ 0) :
    DifferentiableAt ℝ (fun q => f q / g q) p := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg.hasFDerivAt).differentiableAt

private theorem dir_div_cr (v : OrbitPlane) {f g : OrbitPlane → ℝ} {p : OrbitPlane}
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

private theorem dir_const_mul_cr (v : OrbitPlane) (c : ℝ) {f : OrbitPlane → ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) :
    directional v (fun q => c * f q) p = c * directional v f p := by
  rw [directional_mul_real v (differentiableAt_const c) hf, directional_const, zero_mul, zero_add]

private theorem dMul {A B : OrbitPlane → ℝ} {p : OrbitPlane}
    (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) :
    DifferentiableAt ℝ (fun q => A q * B q) p := hA.mul hB

/-- Forming `U · conformalEqV + V · conformalEqU` cancels the frame-dragging energy `|dY|_μ²`
identically and yields the principal Dirichlet eigenfunction equation
`Δ_μ(U V) + 2 Λ e^{2a} (U V)` for the orbit area density `ρ = U V`. -/
theorem conformal_areaEigen_of_eqV_eqU
    (μ Λ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hU : ContDiffAt ℝ 2 U p) (hV : ContDiffAt ℝ 2 V p)
    (hUne : U p ≠ 0) (hVne : V p ≠ 0) :
    U p * conformalEqV μ Λ U V a Y p + V p * conformalEqU μ Λ U V a Y p =
      conformalLaplacian μ (fun q => U q * V q) p +
        2 * Λ * Real.exp (2 * a p) * (U p * V p) := by
  have hUd : DifferentiableAt ℝ U p := hU.differentiableAt (by decide)
  have hVd : DifferentiableAt ℝ V p := hV.differentiableAt (by decide)
  have hUxd : DifferentiableAt ℝ (dxConformal U) p := dir_diffAt (directions 0) hU
  have hUyd : DifferentiableAt ℝ (dyConformal U) p := dir_diffAt (directions 1) hU
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV
  have hUVx : dxConformal (fun q => U q * V q) =ᶠ[𝓝 p]
      fun q => dxConformal U q * V q + U q * dxConformal V q := by
    filter_upwards [hU.eventually (by norm_num), hV.eventually (by norm_num)] with q hUq hVq
    exact directional_mul_real (directions 0)
      (hUq.differentiableAt (by decide)) (hVq.differentiableAt (by decide))
  have hUVy : dyConformal (fun q => U q * V q) =ᶠ[𝓝 p]
      fun q => dyConformal U q * V q + U q * dyConformal V q := by
    filter_upwards [hU.eventually (by norm_num), hV.eventually (by norm_num)] with q hUq hVq
    exact directional_mul_real (directions 1)
      (hUq.differentiableAt (by decide)) (hVq.differentiableAt (by decide))
  unfold conformalEqV conformalEqU conformalLaplacian conformalDot
  unfold dxConformal at hUVx hUxd hVxd ⊢
  unfold dyConformal at hUVy hUyd hVyd ⊢
  rw [directional_congr (directions 0) hUVx, directional_congr (directions 1) hUVy,
      directional_add_real (directions 0) (dMul hUxd hVd) (dMul hUd hVxd),
      directional_add_real (directions 1) (dMul hUyd hVd) (dMul hUd hVyd),
      directional_mul_real (directions 0) hUxd hVd,
      directional_mul_real (directions 0) hUd hVxd,
      directional_mul_real (directions 1) hUyd hVd,
      directional_mul_real (directions 1) hUd hVyd]
  field_simp [hUne, hVne]
  ring
private theorem dir_log_cr (v : OrbitPlane) {V : OrbitPlane → ℝ} {p : OrbitPlane}
    (hVd : DifferentiableAt ℝ V p) (hVne : V p ≠ 0) :
    directional v (fun q => Real.log (V q)) p = directional v V p / V p := by
  have hl : HasFDerivAt (fun q => Real.log (V q)) ((V p)⁻¹ • fderiv ℝ V p) p :=
    (Real.hasDerivAt_log hVne).comp_hasFDerivAt p hVd.hasFDerivAt
  unfold directional
  rw [hl.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  field_simp [hVne]

/-- Exact `U`-free hyperbolic Routhian PDE combination (`k = a + ln V`, `u_E = 2 ln V`):
`2 Δ_μ k + 2 Λ e^{2 k - u_E} + (1 / 2) (|∇u_E|_μ² + e^{-2 u_E} |∇Y|_μ²) = 2 eq_a + (2 / V) eq_V`.
Adding `2 eq_a` and `(2 / V) eq_V` cancels `⟨∇U, ∇V⟩_μ / (U V)` identically, yielding a
self-contained convex elliptic equation on `ℝ_k × ℍ²` independent of `U`. -/
theorem conformal_routhian_u_free_pde
    (μ Λ : ℝ) {U V a Y : OrbitPlane → ℝ} {p : OrbitPlane}
    (hV : ContDiffAt ℝ 2 V p) (ha : ContDiffAt ℝ 2 a p)
    (hUne : U p ≠ 0) (hVpos : 0 < V p) :
    let k : OrbitPlane → ℝ := fun q => a q + Real.log (V q)
    let uE : OrbitPlane → ℝ := fun q => 2 * Real.log (V q)
    2 * conformalLaplacian μ k p +
        2 * Λ * Real.exp (2 * k p - uE p) +
        (1 / 2) * (conformalDot μ uE uE p +
          Real.exp (-(2 * uE p)) * conformalDot μ Y Y p) =
      2 * conformalEqA μ U V a Y p + (2 / V p) * conformalEqV μ Λ U V a Y p := by
  dsimp only
  have hVne : V p ≠ 0 := hVpos.ne'
  have hVd : DifferentiableAt ℝ V p := hV.differentiableAt (by decide)
  have had : DifferentiableAt ℝ a p := ha.differentiableAt (by decide)
  have hVxd : DifferentiableAt ℝ (dxConformal V) p := dir_diffAt (directions 0) hV
  have hVyd : DifferentiableAt ℝ (dyConformal V) p := dir_diffAt (directions 1) hV
  have haxd : DifferentiableAt ℝ (dxConformal a) p := dir_diffAt (directions 0) ha
  have hayd : DifferentiableAt ℝ (dyConformal a) p := dir_diffAt (directions 1) ha
  have hVne_ev : ∀ᶠ q in 𝓝 p, V q ≠ 0 := hVd.continuousAt.eventually_ne hVne
  have hlogd : DifferentiableAt ℝ (fun q => Real.log (V q)) p :=
    ((Real.hasDerivAt_log hVne).comp_hasFDerivAt p hVd.hasFDerivAt).differentiableAt
  have hkx_ev : dxConformal (fun q => a q + Real.log (V q)) =ᶠ[𝓝 p]
      fun q => dxConformal a q + dxConformal V q / V q := by
    filter_upwards [ha.eventually (by norm_num), hV.eventually (by norm_num), hVne_ev]
      with q haq hVq hVneq
    have hadq := haq.differentiableAt (by decide)
    have hVdq := hVq.differentiableAt (by decide)
    have hldq : DifferentiableAt ℝ (fun r => Real.log (V r)) q :=
      ((Real.hasDerivAt_log hVneq).comp_hasFDerivAt q hVdq.hasFDerivAt).differentiableAt
    unfold dxConformal
    rw [directional_add_real (directions 0) hadq hldq, dir_log_cr (directions 0) hVdq hVneq]
  have hky_ev : dyConformal (fun q => a q + Real.log (V q)) =ᶠ[𝓝 p]
      fun q => dyConformal a q + dyConformal V q / V q := by
    filter_upwards [ha.eventually (by norm_num), hV.eventually (by norm_num), hVne_ev]
      with q haq hVq hVneq
    have hadq := haq.differentiableAt (by decide)
    have hVdq := hVq.differentiableAt (by decide)
    have hldq : DifferentiableAt ℝ (fun r => Real.log (V r)) q :=
      ((Real.hasDerivAt_log hVneq).comp_hasFDerivAt q hVdq.hasFDerivAt).differentiableAt
    unfold dyConformal
    rw [directional_add_real (directions 1) hadq hldq, dir_log_cr (directions 1) hVdq hVneq]
  have hux : dxConformal (fun q => 2 * Real.log (V q)) p = 2 * (dxConformal V p / V p) := by
    unfold dxConformal
    rw [dir_const_mul_cr (directions 0) 2 hlogd, dir_log_cr (directions 0) hVd hVne]
  have huy : dyConformal (fun q => 2 * Real.log (V q)) p = 2 * (dyConformal V p / V p) := by
    unfold dyConformal
    rw [dir_const_mul_cr (directions 1) 2 hlogd, dir_log_cr (directions 1) hVd hVne]
  have hexp_k : Real.exp (2 * (a p + Real.log (V p)) - 2 * Real.log (V p)) = Real.exp (2 * a p) := by
    congr 1; ring
  have hexp_u : Real.exp (-(2 * (2 * Real.log (V p)))) = 1 / (V p) ^ 4 := by
    have h4 : -(2 * (2 * Real.log (V p))) = -(4 * Real.log (V p)) := by ring
    rw [h4, Real.exp_neg, show (4 : ℝ) * Real.log (V p) = Real.log ((V p) ^ 4) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hVpos 4), one_div]
  rw [hexp_k, hexp_u]
  unfold conformalEqA conformalEqV conformalLaplacian conformalDot
  unfold dxConformal at hkx_ev hux hVxd haxd ⊢
  unfold dyConformal at hky_ev huy hVyd hayd ⊢
  rw [hux, huy,
      directional_congr (directions 0) hkx_ev,
      directional_congr (directions 1) hky_ev,
      directional_add_real (directions 0) haxd (diffAt_div_cr hVxd hVd hVne),
      directional_add_real (directions 1) hayd (diffAt_div_cr hVyd hVd hVne),
      dir_div_cr (directions 0) hVxd hVd hVne,
      dir_div_cr (directions 1) hVyd hVd hVne]
  field_simp [hUne, hVne]
  ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
