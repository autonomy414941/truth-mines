/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradient
public import TruthMines.Core.Analysis.HolderSpaces.ScaledJetBounds
import Mathlib.Tactic

/-! # Actual arbitrary-radius interior gradient inequality

Translation and dilation preserve the local equation with its true
second-order factor. The singular-source moment has homogeneity one,
which gives the radius-independent constant in the ball-center estimate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.Analysis.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

theorem euclidean_scaled_laplacian (v:Euclidean n→ℝ)(hv:ContDiff ℝ ∞ v)
    (c:Euclidean n)(r:ℝ)(x:Euclidean n):
    Δ (scaledAt c r v) x=r^2 * Δ v (r•x+c):=by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ),
    iteratedFDeriv_scaledAt (hv.of_le (by simp) : ContDiff ℝ (2:ℕ) v),
    smul_apply,smul_eq_mul,Finset.mul_sum]

theorem euclidean_scaled_gradient (v:Euclidean n→ℝ)(hv:ContDiff ℝ ∞ v)
    (c:Euclidean n)(r:ℝ):
    fderiv ℝ (scaledAt c r v) 0=r • fderiv ℝ v c:=by
  ext x
  have H:=congrArg (fun F:ContinuousMultilinearMap ℝ (fun _:Fin 1=>Euclidean n) ℝ=>F (fun _=>x))
    (iteratedFDeriv_scaledAt (hv.of_le (by simp) : ContDiff ℝ (1:ℕ) v) c r 0)
  simpa only [iteratedFDeriv_one_apply,smul_apply,
    smul_apply,smul_zero,zero_add,pow_one] using H

theorem euclidean_ball_singular_moment_scale (v:Euclidean n→ℝ)(hv:ContDiff ℝ ∞ v)
    (c:Euclidean n){r:ℝ}(hr:0<r):
    (∫ x in ball (0:Euclidean n) 1,‖x‖^((1:ℝ)-n)*|Δ (scaledAt c r v) x|)=
    r*(∫ y in ball c r,‖y-c‖^((1:ℝ)-n)*|Δ v y|):=by
  let F:Euclidean n→ℝ:=(ball (0:Euclidean n) r).indicator
    (fun y=>‖y‖^((1:ℝ)-n)*|Δ v (y+c)|)
  let P:Euclidean n→ℝ:=(ball (0:Euclidean n) 1).indicator
    (fun x=>‖x‖^((1:ℝ)-n)*|Δ (scaledAt c r v) x|)
  have hmem(x:Euclidean n):r•x∈ball (0:Euclidean n) r↔x∈ball (0:Euclidean n) 1:=by
    rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
    constructor
    · intro h
      by_contra! H
      exact (not_lt_of_ge (by simpa only [mul_one] using mul_le_mul_of_nonneg_left H hr.le)) h
    · intro h
      simpa only [mul_one] using mul_lt_mul_of_pos_left h hr
  have hpt(x:Euclidean n):r^2 * F (r•x)=r^((1:ℝ)-n)*P x:=by
    by_cases hx:x∈ball (0:Euclidean n) 1
    · rw [show F (r•x)=‖r•x‖^((1:ℝ)-n)*|Δ v (r•x+c)| from indicator_of_mem ((hmem x).2 hx) _,
        show P x=‖x‖^((1:ℝ)-n)*|Δ (scaledAt c r v) x| from indicator_of_mem hx _,
        norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _),
        euclidean_scaled_laplacian v hv,abs_mul,abs_of_nonneg (sq_nonneg r)]
      ring
    · rw [show F (r•x)=0 from indicator_of_notMem (fun h=>hx ((hmem x).1 h)) _,
        show P x=0 from indicator_of_notMem hx _,mul_zero,mul_zero]
  have H:(∫ x:Euclidean n,r^2 * F (r•x))=∫ x,r^((1:ℝ)-n)*P x:=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [integral_const_mul,integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume F r (hR:=hr.le),
    show Module.finrank ℝ (Euclidean n)=n by simp,smul_eq_mul] at H
  have hp:r^((1:ℝ)-n)*r^n=r:=by
    rw [←Real.rpow_natCast,←Real.rpow_add hr]
    simp
  have hpn:0<r^((1:ℝ)-n):=Real.rpow_pos_of_pos hr _
  have hrn:0<r^n:=pow_pos hr _
  have H2:(∫ x,P x)=r*(∫ x,F x):=by
    apply mul_left_cancel₀ hr.ne'
    calc
      r*(∫ x,P x)=r^n*(r^((1:ℝ)-n)*(∫ x,P x)):=by rw [←mul_assoc,mul_comm (r^n),hp]
      _=r^n*(r^2*((r^n)⁻¹*(∫ x,F x))):=by rw [←H]
      _=r*(r*(∫ x,F x)):=by field_simp
  rw [show (∫ x in ball (0:Euclidean n) 1,‖x‖^((1:ℝ)-n)*|Δ (scaledAt c r v) x|)=∫ x,P x from
    (integral_indicator measurableSet_ball).symm,H2]
  congr 1
  unfold F
  rw [integral_indicator measurableSet_ball]
  calc
    _=∫ y in ball (0:Euclidean n) r,‖(y+c)-c‖^((1:ℝ)-n)*|Δ v (y+c)|:=by simp
    _=_:=euclidean_integral_ball_translate (fun y=>‖y-c‖^((1:ℝ)-n)*|Δ v y|) c r

/-- Actual local center-gradient estimate, with constants independent
of the center, the radius, and the field.  A larger open smoothness ball
allows the actual closed smaller ball to be used in the localization. -/
theorem euclidean_local_center_gradient_estimate (hn:3≤n):
    ∃ C ≥ 0, ∀ (u : Euclidean n → ℝ) (c : Euclidean n) (r R : ℝ),
      0 < r → r < R → ContDiffOn ℝ ∞ u (ball c R) → ∀ M ≥ 0,
      (∀ x ∈ ball c r, |u x-u c| ≤ M) →
      ‖fderiv ℝ u c‖≤C*(M/r+∫ y in ball c r,‖y-c‖^((1:ℝ)-n)*|Δ u y|):=by
  obtain ⟨C,hC,hU⟩:=euclidean_unit_gradient_estimate hn
  refine ⟨C,hC,?_⟩
  intro u c r R hr hrR hu M hM hbd
  obtain ⟨v,hv,he,hLap⟩:=exists_smooth_ball_extension hr hrR hu
  have hve:v=ᶠ[𝓝 c]u:=by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with x hx
    exact he (ball_subset_closedBall hx)
  let w:=fun x=>v x-u c
  have hw:ContDiff ℝ ∞ w:=hv.sub contDiff_const
  have hwD:fderiv ℝ w c=fderiv ℝ u c:=by
    rw [show fderiv ℝ w c=fderiv ℝ v c from
      (hv.differentiable (by simp) c).hasFDerivAt.sub_const (u c) |>.fderiv,hve.fderiv_eq]
  have hwLap:EqOn (Δ w) (Δ u) (ball c r):=by
    intro x hx
    have HL:Δ (v - (fun _:Euclidean n=>u c)) x=Δ v x-Δ (fun _:Euclidean n=>u c) x:=
      (hv.contDiffAt.of_le (by simp)).laplacian_sub (contDiffAt_const (c:=u c))
    rw [InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero] at HL
    exact HL.trans (hLap hx)
  have hsc(x:Euclidean n)(hx:x∈ball (0:Euclidean n) 1):r•x+c∈ball c r:=by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr.le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
  have H:=hU (scaledAt c r w) (hw.comp ((contDiff_id.const_smul r).add contDiff_const)) M hM
    (fun x hx=>by
      change |v (r•x+c)-u c|≤M
      rw [he (ball_subset_closedBall (hsc x hx))]
      exact hbd _ (hsc x hx))
  rw [euclidean_scaled_gradient w hw,hwD,norm_smul,Real.norm_of_nonneg hr.le,
    euclidean_ball_singular_moment_scale w hw c hr] at H
  have E:(∫ y in ball c r,‖y-c‖^((1:ℝ)-n)*|Δ w y|)=
    ∫ y in ball c r,‖y-c‖^((1:ℝ)-n)*|Δ u y|:=by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    change ‖x-c‖^((1:ℝ)-n)*|Δ w x|=‖x-c‖^((1:ℝ)-n)*|Δ u x|
    rw [hwLap hx]
  rw [E] at H
  calc
    _≤C*(M+r*(∫ y in ball c r,‖y-c‖^((1:ℝ)-n)*|Δ u y|))/r:=by
      exact (le_div_iff₀ hr).2 (by simpa only [mul_comm] using H)
    _=_:=by field_simp

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
