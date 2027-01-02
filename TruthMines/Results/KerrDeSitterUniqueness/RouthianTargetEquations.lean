/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularRouthian
public import TruthMines.Results.KerrDeSitterUniqueness.LinearizedBulkIdentity
import TruthMines.Results.KerrDeSitterUniqueness.FrameDefectDirichletUniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # Exact target-frame scalar equations

The reduced Routhian equations in `(ρ,p,q,Y)` are rewritten as
the two component weighted target equations, the radius equation,
and the conformal logarithmic equation. The physical directional
operator keeps the original rectangle modulus. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Complex
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable (μ:ℝ)

theorem d0 (f:OrbitPlane→ℝ)(p:OrbitPlane):d μ 0 f p=μ⁻¹*dxConformal f p:=by
  unfold d dxConformal directional
  change (fderiv ℝ f p) (μ⁻¹,0)=μ⁻¹*(fderiv ℝ f p) (directions 0)
  rw [show ((μ⁻¹,0):OrbitPlane)=μ⁻¹•directions 0 by ext <;> simp [directions,radial]]
  rw [map_smul,smul_eq_mul]

theorem d1 (f:OrbitPlane→ℝ)(p:OrbitPlane):d μ 1 f p=dyConformal f p:=rfl

theorem d_smoothAt (i:Fin 2){f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ ∞ f p):
    ContDiffAt ℝ ∞ (d μ i f) p:=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem d_local_eq (i:Fin 2){f g:OrbitPlane→ℝ}{p:OrbitPlane}(h:f=ᶠ[𝓝 p] g):
    d μ i f p=d μ i g p:=directional_congr _ h

theorem d_product (i:Fin 2){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    d μ i (fun q=>f q*g q) p=d μ i f p*g p+f p*d μ i g p:=directional_mul_real _ hf hg

theorem d_sumTwo (i:Fin 2){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    d μ i (fun q=>f q+g q) p=d μ i f p+d μ i g p:=directional_add_real _ hf hg

theorem d_difference (i:Fin 2){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p):
    d μ i (fun q=>f q-g q) p=d μ i f p-d μ i g p:=directional_sub_real _ hf hg

theorem d_scale (i:Fin 2)(c:ℝ){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p):
    d μ i (fun q=>c*f q) p=c*d μ i f p:=by
  rw [d_product μ i (differentiableAt_const c) hf]
  simp [d,directional_const]

theorem d_scale_nonzero (i:Fin 2){c:ℝ}(hc:c≠0)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    d μ i (fun q=>c*f q) p=c*d μ i f p:=by
  by_cases h:DifferentiableAt ℝ f p
  · exact d_scale μ i c h
  · have nh:¬DifferentiableAt ℝ (fun q=>c*f q) p:=by
      intro H
      have D:DifferentiableAt ℝ (fun q=>c⁻¹*(c*f q)) p:=
        (differentiableAt_const (c:=c⁻¹)).mul H
      have E:(fun q=>c⁻¹*(c*f q))=f:=by
        funext q
        field_simp [hc]
      rw [E] at D
      exact h D
    unfold d directional
    rw [fderiv_zero_of_not_differentiableAt h,fderiv_zero_of_not_differentiableAt nh]
    simp

theorem d_exponential (i:Fin 2){f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:DifferentiableAt ℝ f p):
    d μ i (fun q=>Real.exp (f q)) p=Real.exp (f p)*d μ i f p:=by
  have H:HasFDerivAt (fun q=>Real.exp (f q)) (Real.exp (f p) • fderiv ℝ f p) p:=
    (Real.hasDerivAt_exp (f p)).comp_hasFDerivAt p hf.hasFDerivAt
  unfold d directional
  rw [H.fderiv]
  rfl

theorem d_commute (i j:Fin 2){f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ ∞ f p):
    d μ i (d μ j f) p=d μ j (d μ i f) p:=by
  let v:OrbitPlane:=if i=0 then (μ⁻¹,0) else (0,1)
  let w:OrbitPlane:=if j=0 then (μ⁻¹,0) else (0,1)
  have h:ContDiffAt ℝ 2 f p:=hf.of_le (by simp)
  have H (u z:OrbitPlane):directional u (directional z f) p=
      fderiv ℝ (fderiv ℝ f) p u z:=
    directional_compL u (ContinuousLinearMap.apply ℝ ℝ z)
      ((h.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
  change directional v (directional w f) p=directional w (directional v f) p
  rw [H,H]
  exact (h.isSymmSndFDerivAt (n:=2) (by norm_num)).eq _ _

theorem dot_eq_dsum (f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot μ f g p=∑i,d μ i f p*d μ i g p:=by
  simp only [Fin.sum_univ_two,conformalDot,d0,d1]
  ring

theorem div_eq_dsum {w f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hw:ContDiffAt ℝ ∞ w p)(hf:ContDiffAt ℝ ∞ f p):
    conformalDiv μ w f p=∑i,d μ i (fun q=>w q*d μ i f q) p:=by
  have e:ContDiffAt ℝ ∞ (dxConformal f) p:=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have E:(fun q=>w q*d μ 0 f q)=fun q=>μ⁻¹*(w q*dxConformal f q):=by
    funext q
    rw [d0]
    ring
  rw [Fin.sum_univ_two,E,d_scale μ 0 μ⁻¹ ((hw.mul e).differentiableAt (by simp))]
  simp only [conformalDiv,d0,d1]
  ring

theorem laplacian_eq_dsum {f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ ∞ f p):
    conformalLaplacian μ f p=∑i,d μ i (d μ i f) p:=by
  have H:=div_eq_dsum μ (w:=fun _=>1) contDiffAt_const hf
  simpa [conformalDiv,conformalLaplacian] using H

structure TargetBackground where
  ρ : OrbitPlane→ℝ
  p : OrbitPlane→ℝ
  q : OrbitPlane→ℝ
  Y : OrbitPlane→ℝ
  Λ : ℝ

variable (A:TargetBackground)

def targetPotential (z:OrbitPlane):ℝ:=A.Λ*Real.exp (2*(A.q z-A.p z))
def targetB (i:Fin 2)(z:OrbitPlane):ℝ:=
  d μ i A.Y z/(2*Real.exp (2*A.p z))
def targetDivergence (z:OrbitPlane):ℝ:=
  ∑i,d μ i (fun w=>A.ρ w*d μ i A.p w) z

def TargetEquationsAt (z:OrbitPlane):Prop:=
    laplacian μ A.ρ z+2*targetPotential A z*A.ρ z=0 ∧
    targetDivergence μ A z= -A.ρ z*(2*(∑i,(targetB μ A i z)^2) + targetPotential A z) ∧
    (∑i,d μ i (fun q=>A.ρ q*targetB μ A i q) z)=
      2*A.ρ z*(∑i,d μ i A.p z*targetB μ A i z) ∧
    laplacian μ A.q z = -(∑i:Fin 2,((d μ i A.p z)^2+(targetB μ A i z)^2))-targetPotential A z

theorem targetB_eq (i:Fin 2)(z:OrbitPlane):
    targetB μ A i z=(1/2:ℝ)*Real.exp (-2*A.p z)*d μ i A.Y z:=by
  unfold targetB
  rw [show -2*A.p z=-(2*A.p z) by ring,Real.exp_neg]
  ring

theorem targetB_smoothAt (i:Fin 2){z:OrbitPlane}(ps:ContDiffAt ℝ ∞ A.p z)
    (Ys:ContDiffAt ℝ ∞ A.Y z):ContDiffAt ℝ ∞ (targetB μ A i) z:=by
  rw [funext (targetB_eq μ A i)]
  exact ((contDiffAt_const.mul (Real.contDiff_exp.comp_contDiffAt z
    (contDiffAt_const.mul ps)))).mul (d_smoothAt μ i Ys)

theorem targetPotential_smoothAt {z:OrbitPlane}(ps:ContDiffAt ℝ ∞ A.p z)
    (qs:ContDiffAt ℝ ∞ A.q z):ContDiffAt ℝ ∞ (targetPotential A) z:=
  contDiffAt_const.mul (Real.contDiff_exp.comp_contDiffAt z
    (contDiffAt_const.mul (qs.sub ps)))

theorem targetPotential_rate (i:Fin 2){z:OrbitPlane}(ps:ContDiffAt ℝ ∞ A.p z)
    (qs:ContDiffAt ℝ ∞ A.q z):
    d μ i (targetPotential A) z=2*targetPotential A z*(d μ i A.q z-d μ i A.p z):=by
  have Dp:=ps.differentiableAt (by simp)
  have Dq:=qs.differentiableAt (by simp)
  have es:ContDiffAt ℝ ∞ (fun q=>Real.exp (2*(A.q q-A.p q))) z:=
    Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul (qs.sub ps))
  have Dqp:DifferentiableAt ℝ (fun q=>A.q q-A.p q) z:=Dq.sub Dp
  have D2:DifferentiableAt ℝ (fun q=>2*(A.q q-A.p q)) z:=(differentiableAt_const (c:=(2:ℝ))).mul Dqp
  unfold targetPotential
  rw [d_scale μ i A.Λ (es.differentiableAt (by simp)),d_exponential μ i D2,
    d_scale μ i 2 Dqp,d_difference μ i Dq Dp]
  ring

theorem targetB_curl (i j:Fin 2){z:OrbitPlane}
    (ps:ContDiffAt ℝ ∞ A.p z)(Ys:ContDiffAt ℝ ∞ A.Y z):
    d μ i (targetB μ A j) z-d μ j (targetB μ A i) z=
      -2*d μ i A.p z*targetB μ A j z+2*d μ j A.p z*targetB μ A i z:=by
  have es:ContDiffAt ℝ ∞ (fun q=>Real.exp (-2*A.p q)) z:=
    Real.contDiff_exp.comp_contDiffAt z (contDiffAt_const.mul ps)
  have e:=es.differentiableAt (by simp)
  have pd:=ps.differentiableAt (by simp)
  have Dp2:DifferentiableAt ℝ (fun q=> -2*A.p q) z:=(differentiableAt_const (c:=(-2:ℝ))).mul pd
  have D (l k:Fin 2):d μ l (targetB μ A k) z=
      -2*d μ l A.p z*targetB μ A k z+
      (1/2:ℝ)*Real.exp (-2*A.p z)*d μ l (d μ k A.Y) z:=by
    rw [funext (targetB_eq μ A k)]
    rw [d_product μ l ((contDiffAt_const.mul es).differentiableAt (by simp))
      ((d_smoothAt μ k Ys).differentiableAt (by simp)),
      d_scale μ l (1/2:ℝ) e,d_exponential μ l Dp2,d_scale μ l (-2) pd]
    ring
  rw [D,D,d_commute μ i j Ys]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
