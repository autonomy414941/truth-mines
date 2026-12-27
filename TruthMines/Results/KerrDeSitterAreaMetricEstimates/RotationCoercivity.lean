module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.RotationPotential
import Mathlib.Tactic

/-! # Local coercivity of the normalized twist and its fourth-order flux -/
@[expose] public noncomputable section
open Set
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates

private theorem expTwo {F : Fields} {p : OrbitPlane} (hv : 0<F.axial p) :
    expWeight (-2) (logRadius F) p = (F.axial p ^ 2)⁻¹ := by
  unfold expWeight logRadius
  rw [show (-2:ℝ) * Real.log (F.axial p) = -(Real.log (F.axial p ^ 2)) by
    rw [Real.log_pow]; ring,Real.exp_neg,Real.exp_log (sq_pos_of_pos hv)]

private theorem grad_normalized {F : Fields} {p : OrbitPlane} (c : ℝ) (v : OrbitPlane)
    (hv : 0<F.axial p) (dV : DifferentiableAt ℝ F.axial p) (dY : DifferentiableAt ℝ F.twist p) :
    directional v (normalizedTwist F c (-2)) p = directional v F.twist p / F.axial p^2
      - 2 * normalizedTwist F c (-2) p * directional v (logRadius F) p := by
  have dw : DifferentiableAt ℝ (logRadius F) p := dV.log hv.ne'
  have ed (z : ℝ) : HasDerivAt (fun x : ℝ=>Real.exp ((-2)*x)) ((-2)*Real.exp ((-2)*z)) z := by
    convert (((hasDerivAt_id z).const_mul (-2:ℝ)).exp) using 1 <;> simp [mul_comm]
  have de : DifferentiableAt ℝ (expWeight (-2) (logRadius F)) p :=
    (ed _).differentiableAt.comp p dw
  unfold normalizedTwist
  rw [directional_mul_real v (a:=fun q=>F.twist q-c) (dY.sub_const c) de,
    directional_sub_real v (a:=F.twist) (b:=fun _=>c) dY (differentiableAt_const c),directional_const]
  change (_-0)*expWeight (-2) (logRadius F) p + _*directional v
    (fun q=>Real.exp ((-2)*logRadius F q)) p = _
  rw [dir_chain dw (ed _)]
  change _*expWeight (-2) (logRadius F) p + _*((-2)*expWeight (-2) (logRadius F) p*_) = _
  rw [expTwo hv]
  ring

theorem rotationSq_nonneg (μ : ℝ) (F : Fields) (p : OrbitPlane) : 0≤rotationSq μ F p := by
  unfold rotationSq conformalDot
  simp only [← sq]
  positivity

/-- The sign-free square completion used in the Bernstein argument. -/
theorem normalizedTwist_gradient_lower {μ : ℝ} {F : Fields} {p : OrbitPlane} (c : ℝ)
    (hv : 0<F.axial p) (dV : DifferentiableAt ℝ F.axial p)
    (dY : DifferentiableAt ℝ F.twist p) :
    rotationSq μ F p / 2 ≤
      conformalDot μ (normalizedTwist F c (-2)) (normalizedTwist F c (-2)) p+
        4*(normalizedTwist F c (-2) p)^2*conformalDot μ (logRadius F) (logRadius F) p := by
  have cert (t a b : ℝ) : a*a/2 ≤ (a-2*t*b)*(a-2*t*b)+4*t^2*b*b := by
    nlinarith only [sq_nonneg (a-4*t*b)]
  let y := fun v=>directional v F.twist p / F.axial p^2
  let w := fun v=>directional v (logRadius F) p
  let t := normalizedTwist F c (-2) p
  have p₀:=mul_le_mul_of_nonneg_left (cert t (y (directions 0)) (w (directions 0))) (sq_nonneg μ⁻¹)
  have p₁:=cert t (y (directions 1)) (w (directions 1))
  unfold rotationSq conformalDot dxConformal dyConformal
  rw [grad_normalized c (directions 0) hv dV dY,grad_normalized c (directions 1) hv dV dY]
  convert add_le_add p₀ p₁ using 1 <;> dsimp [y,w,t] <;> simp only [div_eq_mul_inv,inv_pow] <;> ring

theorem normalizedTwist_square_warpedLap {μ Λ : ℝ} {F : Fields} {Ω : Set OrbitPlane}
    (hΩ : IsOpen Ω) (hF : F.Solves μ Λ Ω) {p : OrbitPlane} (hp : p∈Ω) (c : ℝ) :
    let η := normalizedTwist F c (-2)
    rotationSq μ F p/(2*areaScale F p)+2*Λ*(η p)^2/(F.axial p)^2 ≤
      warpedLap μ F (fun q=>η q*η q) p/2 := by
  dsimp only
  obtain ⟨u,v⟩:=hF.positive p hp
  have U:=hF.Ureg.contDiffAt (hΩ.mem_nhds hp)
  have V:=hF.Vreg.contDiffAt (hΩ.mem_nhds hp)
  have Y:=hF.Yreg.contDiffAt (hΩ.mem_nhds hp)
  let η:=normalizedTwist F c (-2)
  have w : ContDiffAt ℝ 2 (logRadius F) p := V.log v.ne'
  have N : ContDiffAt ℝ 2 η p := (Y.sub contDiffAt_const).mul (contDiffAt_const.mul w).exp
  have nρ : orbitRadius F p≠0:=mul_ne_zero u.ne' v.ne'
  have a : 0<areaScale F p := Real.exp_pos _
  have law:=normalizedTwist_warpedLap hΩ hF hp c
  rw [warpedLap_eq_drift (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) nρ N] at law
  have law':=normalizedTwist_gradient_lower (μ:=μ) c v (V.differentiableAt (by norm_num))
    (Y.differentiableAt (by norm_num))
  rw [warpedLap_eq_drift (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) nρ
    (f:=fun q=>η q*η q) (N.mul N),drift_mul μ (orbitRadius F) N N]
  change drift μ (orbitRadius F) η p / areaScale F p=η p*_ at law
  change rotationSq μ F p /2≤conformalDot μ η η p+4*(η p)^2*_ at law'
  have extra:=mul_nonneg (sq_nonneg (η p)) (rotationSq_nonneg μ F p)
  field_simp [a.ne', v.ne'] at law
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  apply (le_div_iff₀ a).2
  field_simp [v.ne',a.ne']
  linear_combination (norm:=nlinarith only [law',extra]) -(2*η p)*law

end TruthMines.Results.KerrDeSitterAreaMetricEstimates
