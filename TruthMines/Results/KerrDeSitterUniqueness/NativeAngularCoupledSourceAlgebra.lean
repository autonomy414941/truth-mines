/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveAngularLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitCutoffNewtonSplit
import Mathlib.Tactic

/-! # Genuine native angular system after the Newton split

The drift is the Euclidean gradient of the actual positive density
logarithm. Finite orthonormal coordinates give the exact dual norm
and Cauchy inequality. The signed source estimates follow from the
literal native equations and the positive radius/twist-energy law.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def angularGradient {n:ℕ}(f:Euclidean n→ℝ)(z:Euclidean n):Euclidean n:=
  WithLp.toLp 2 (fun i:Fin n=>partialDeriv i f z)

theorem angularGradient_norm {n:ℕ}(f:Euclidean n→ℝ)(z:Euclidean n):
    ‖angularGradient f z‖=‖fderiv ℝ f z‖:=by
  have H:‖angularGradient f z‖^2=‖fderiv ℝ f z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,euclidean_fderiv_norm_sq]
    simp [angularGradient,Real.norm_eq_abs,sq_abs]
  nlinarith only [H,norm_nonneg (angularGradient f z),norm_nonneg (fderiv ℝ f z)]

theorem angularEuclideanDot_eq_inner {n:ℕ}(f g:Euclidean n→ℝ)(z:Euclidean n):
    angularEuclideanDot f g z=⟪angularGradient f z, angularGradient g z⟫:=by
  rw [PiLp.inner_apply]
  simp [angularEuclideanDot,angularGradient,mul_comm]

theorem angularEuclideanDot_abs_le {n:ℕ}(f g:Euclidean n→ℝ)(z:Euclidean n):
    |angularEuclideanDot f g z|≤‖fderiv ℝ f z‖*‖fderiv ℝ g z‖:=by
  rw [angularEuclideanDot_eq_inner,←angularGradient_norm f z,←angularGradient_norm g z]
  exact abs_real_inner_le_norm _ _

theorem angularEuclideanDot_sq {n:ℕ}(f:Euclidean n→ℝ)(z:Euclidean n):
    angularEuclideanDot f f z=‖fderiv ℝ f z‖^2:=by
  rw [angularEuclideanDot_eq_inner,real_inner_self_eq_norm_sq,angularGradient_norm]

def angularLogDrift {n:ℕ}(q:Euclidean n→ℝ)(z:Euclidean n):Euclidean n:=
  (q z)⁻¹ • angularGradient q z

theorem angularLogDrift_norm {n:ℕ}{q:Euclidean n→ℝ}{z:Euclidean n}
    (hq:DifferentiableAt ℝ q z)(hpos:0<q z):
    ‖angularLogDrift q z‖=‖fderiv ℝ (fun x=>Real.log (q x)) z‖:=by
  rw [show fderiv ℝ (fun x=>Real.log (q x)) z=(q z)⁻¹ • fderiv ℝ q z from
    (hq.hasFDerivAt.log hpos.ne').fderiv,angularLogDrift,norm_smul,norm_smul,angularGradient_norm]

theorem angular_log_drift_abs_le {n:ℕ}{q:Euclidean n→ℝ}{z:Euclidean n}(hpos:0<q z)
    (f:Euclidean n→ℝ):
    |angularEuclideanDot q f z/q z|≤‖angularLogDrift q z‖*‖fderiv ℝ f z‖:=by
  rw [abs_div,abs_of_pos hpos,angularLogDrift,norm_smul,angularGradient_norm,
    Real.norm_eq_abs,abs_inv,abs_of_pos hpos]
  have H:=div_le_div_of_nonneg_right (angularEuclideanDot_abs_le q f z) hpos.le
  exact H.trans_eq (by ring)

private theorem angularDot_add_second {n:ℕ}{f g:Euclidean n→ℝ}(q:Euclidean n→ℝ)
    {z:Euclidean n}(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
    angularEuclideanDot q (f+g) z=angularEuclideanDot q f z+angularEuclideanDot q g z:=by
  unfold angularEuclideanDot
  have E(i:Fin n):partialDeriv i (f+g) z=partialDeriv i f z+partialDeriv i g z:=partialDeriv_add hf hg
  simp_rw [E,mul_add,Finset.sum_add_distrib]

private theorem angularDot_add_first {n:ℕ}{f g:Euclidean n→ℝ}(q:Euclidean n→ℝ)
    {z:Euclidean n}(hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
    angularEuclideanDot (f+g) q z=angularEuclideanDot f q z+angularEuclideanDot g q z:=by
  unfold angularEuclideanDot
  have E(i:Fin n):partialDeriv i (f+g) z=partialDeriv i f z+partialDeriv i g z:=partialDeriv_add hf hg
  simp_rw [E,add_mul,Finset.sum_add_distrib]

private theorem angularDot_const_second {n:ℕ}(q:Euclidean n→ℝ)(a:ℝ)(z:Euclidean n):
    angularEuclideanDot q (fun _=>a) z=0:=by
  unfold angularEuclideanDot
  simp [partialDeriv_const]

private theorem angularDot_const_first {n:ℕ}(q:Euclidean n→ℝ)(a:ℝ)(z:Euclidean n):
    angularEuclideanDot (fun _=>a) q z=0:=by
  unfold angularEuclideanDot
  simp [partialDeriv_const]

/-- The true positive radius lower bound gives the nonnegative kinetic
energy estimate in the exact Euclidean dual norm. -/
theorem AngularEuclideanSystem.energy_norm_bounds {n:ℕ}{q w ψ Q Tk V:Euclidean n→ℝ}
    {η m:ℝ}{z:Euclidean n}(H:AngularEuclideanSystem q w ψ Q Tk V η z)
    (hm:0<m)(hη:0<η)(hV:m*Real.sqrt η≤V z):
    0≤Tk z ∧ Tk z≤(4*m^4)⁻¹*‖fderiv ℝ ψ z‖^2:=by
  have hVpos:0<V z:=(mul_pos hm (Real.sqrt_pos.2 hη)).trans_le hV
  have H0:0≤4*(V z)^4*Tk z:=H.2.2.2 ▸
    mul_nonneg (sq_nonneg η) (by rw [angularEuclideanDot_sq];positivity)
  refine ⟨nonneg_of_mul_nonneg_right H0 (by positivity),?_⟩
  simpa only [angularEuclideanDot_sq] using H.energy_le hm hη hV

/-- Actual source inequalities for the uniformly bounded shifted field.
The Newton potential has the exact Laplacian -Q/2 at the point. -/
theorem AngularEuclideanSystem.newton_split_sources {n:ℕ}
    {q w ψ Q Tk V w₀:Euclidean n→ℝ}{η m a:ℝ}{z:Euclidean n}
    (H:AngularEuclideanSystem q w ψ Q Tk V η z)
    (hw:ContDiff ℝ ∞ w)(h₀:ContDiff ℝ ∞ w₀)
    (hLap:Δ w₀ z= -Q z/2)
    (hm:0<m)(hη:0<η)(hV:m*Real.sqrt η≤V z):
    let u:Euclidean n→ℝ:=w-(fun _=>a)-w₀
    let b:=angularLogDrift q z
    |Δ u z|≤‖b‖*‖fderiv ℝ u z‖+‖b‖*‖fderiv ℝ w₀ z‖+
      (2*(4*m^4)⁻¹)*‖fderiv ℝ ψ z‖^2 ∧
    |Δ ψ z|≤(‖b‖+4*‖fderiv ℝ w₀ z‖)*‖fderiv ℝ ψ z‖+
      4*‖fderiv ℝ u z‖*‖fderiv ℝ ψ z‖:=by
  let u:Euclidean n→ℝ:=w-(fun _=>a)-w₀
  let b:=angularLogDrift q z
  have hu:ContDiff ℝ ∞ u:=(hw.sub contDiff_const).sub h₀
  have hwe:w=(u+w₀)+(fun _=>a):=by ext x;dsimp[u];ring
  have hD1:angularEuclideanDot q w z=angularEuclideanDot q u z+angularEuclideanDot q w₀ z:=by
    rw [hwe,angularDot_add_second (f:=u+w₀) (g:=fun _:Euclidean n=>a) q ((hu.add h₀).differentiable (by simp) z) (differentiableAt_const _),
      angularDot_const_second,add_zero,angularDot_add_second (f:=u) (g:=w₀) q (hu.differentiable (by simp) z)
        (h₀.differentiable (by simp) z)]
  have hD2:angularEuclideanDot w ψ z=angularEuclideanDot u ψ z+angularEuclideanDot w₀ ψ z:=by
    rw [hwe,angularDot_add_first (f:=u+w₀) (g:=fun _:Euclidean n=>a) ψ ((hu.add h₀).differentiable (by simp) z) (differentiableAt_const _),
      angularDot_const_first,add_zero,angularDot_add_first (f:=u) (g:=w₀) ψ (hu.differentiable (by simp) z)
        (h₀.differentiable (by simp) z)]
  have hL:Δ u z=Δ w z-Δ w₀ z:=by
    have H1:Δ u z=Δ (w-(fun _:Euclidean n=>a)) z-Δ w₀ z:=
      ((hw.sub (contDiff_const (c:=a))).contDiffAt.of_le (by simp)).laplacian_sub
        (h₀.contDiffAt.of_le (by simp))
    have H2:Δ (w-(fun _:Euclidean n=>a)) z=Δ w z-Δ (fun _:Euclidean n=>a) z:=
      (hw.contDiffAt.of_le (by simp)).laplacian_sub (contDiffAt_const (c:=a))
    rw [H1,H2,InnerProductSpace.laplacian_const,Pi.zero_apply,sub_zero]
  have hE:=H.energy_norm_bounds hm hη hV
  have hB1:=angular_log_drift_abs_le H.1 u
  have hB2:=angular_log_drift_abs_le H.1 w₀
  have hB3:=angular_log_drift_abs_le H.1 ψ
  have hB4:=angularEuclideanDot_abs_le u ψ z
  have hB5:=angularEuclideanDot_abs_le w₀ ψ z
  have hEq1:Δ u z= -angularEuclideanDot q u z/q z-angularEuclideanDot q w₀ z/q z-2*Tk z:=by
    rw [hL,H.2.1,hLap,hD1]
    ring
  have hEq2:Δ ψ z= -angularEuclideanDot q ψ z/q z+4*angularEuclideanDot u ψ z+
      4*angularEuclideanDot w₀ ψ z:=by rw [H.2.2.1,hD2];ring
  refine ⟨?_,?_⟩
  · change |Δ u z|≤_
    rw [hEq1]
    have H1:=abs_sub (-angularEuclideanDot q u z/q z-angularEuclideanDot q w₀ z/q z) (2*Tk z)
    have H2:=abs_sub (-angularEuclideanDot q u z/q z) (angularEuclideanDot q w₀ z/q z)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg hE.1] at H1
    simp only [neg_div,abs_neg] at H1 H2 ⊢
    change _≤‖b‖*‖fderiv ℝ u z‖+‖b‖*‖fderiv ℝ w₀ z‖+(2*(4*m^4)⁻¹)*‖fderiv ℝ ψ z‖^2
    change _≤‖b‖*‖fderiv ℝ u z‖ at hB1
    change _≤‖b‖*‖fderiv ℝ w₀ z‖ at hB2
    nlinarith only [H1,H2,hB1,hB2,hE.2]
  · rw [hEq2]
    have H1:=abs_add_le (-angularEuclideanDot q ψ z/q z+4*angularEuclideanDot u ψ z)
      (4*angularEuclideanDot w₀ ψ z)
    have H2:=abs_add_le (-angularEuclideanDot q ψ z/q z) (4*angularEuclideanDot u ψ z)
    simp only [neg_div,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at H1 H2 ⊢
    change _≤‖b‖*‖fderiv ℝ ψ z‖ at hB3
    change _≤(‖b‖+4*‖fderiv ℝ w₀ z‖)*‖fderiv ℝ ψ z‖+4*‖fderiv ℝ u z‖*‖fderiv ℝ ψ z‖
    nlinarith only [H1,H2,hB3,hB4,hB5]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
