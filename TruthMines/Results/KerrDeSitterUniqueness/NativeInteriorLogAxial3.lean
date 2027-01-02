/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorDensityBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialEuclidean
import Mathlib.Tactic

/-! # The genuine flat three-dimensional interior lift

The fields are constant in the third Euclidean coordinate. Their
conductivity equation is precisely the original physical planar
equation; there is no radial term in the interior. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem interiorLogAxial2_weighted_equation (S:Space)(T:GlobalTwist S)
    {z:E₂}(hz:z∈interiorDomain2 S):
    let ρ:=physicalCoord S T 0
    let p:=physicalCoord S T 1
    conductivityDiv ρ p z=
      -(ρ z)*(2*(∑i:Fin 2,(LocalDisk.hyperbolicZ p (physicalCoord S T 3) i z)^2)+
        S.Λ*Real.exp (2*physicalTargetScalar S S.a z)):=by
  let ρ:=physicalCoord S T 0
  let p:=physicalCoord S T 1
  have hO:interiorDomain2 S∈𝓝 z:=(interiorDomain2_open S).mem_nhds hz
  have hsρ:ContDiffAt ℝ ∞ ρ z:=(physicalCoord_smoothOn S T 0).contDiffAt hO
  have hsp:ContDiffAt ℝ ∞ p z:=(physicalCoord_smoothOn S T 1).contDiffAt hO
  have hdi(i:Fin 2):DifferentiableAt ℝ (partialDeriv i p) z:=
    ((hsp.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hr:0<ρ z:=physicalCoord_rho_pos S T hz
  have E:Δ p z= -physicalGradientDot ρ p z/ρ z-
      2*(∑i:Fin 2,(LocalDisk.hyperbolicZ p (physicalCoord S T 3) i z)^2)-
      S.Λ*Real.exp (2*physicalTargetScalar S S.a z):=by
    have H:=(physicalCoord_equations S T hz).2.1
    rw [physicalCoord_sigma] at H
    exact H
  change conductivityDiv ρ p z=_
  calc
    conductivityDiv ρ p z=physicalGradientDot ρ p z+ρ z*Δ p z:=by
      unfold conductivityDiv physicalGradientDot
      rw [euclidean_laplacian_eq_partial_sum hsp]
      simp only [Fin.sum_univ_two]
      rw [partialDeriv_mul (hsρ.differentiableAt (by simp)) (hdi 0),
        partialDeriv_mul (hsρ.differentiableAt (by simp)) (hdi 1)]
      ring
    _=_:=by rw [E];field_simp [hr.ne'];ring

theorem radialProj_norm_le (z:E₃):‖radialProj z‖≤‖z‖:=by
  have h:‖z‖^2=(z 0)^2+(z 1)^2+(z 2)^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
    simp [Real.norm_eq_abs,sq_abs]
  have h':=radialNorm_sq z
  nlinarith [norm_nonneg z,norm_nonneg (radialProj z),sq_nonneg (z 2)]

def interiorFlatCenter3 (c:E₂):E₃:=WithLp.toLp 2 ![c 0,c 1,0]

theorem radialProj_interiorFlatCenter3 (c:E₂):
    radialProj (interiorFlatCenter3 c)=c:=by
  ext i
  fin_cases i <;> rfl

theorem radialProj_dist_center_le (z:E₃)(c:E₂):
    dist (radialProj z) c≤dist z (interiorFlatCenter3 c):=by
  rw [←radialProj_interiorFlatCenter3 c,dist_eq_norm,dist_eq_norm,←map_sub]
  exact radialProj_norm_le _

private theorem radialProj_basis0:
    radialProj (stdBasis (0:Fin 3))=stdBasis (0:Fin 2):=by
  ext i
  fin_cases i <;> simp [radialProj_zero,radialProj_one,stdBasis]

private theorem radialProj_basis1:
    radialProj (stdBasis (1:Fin 3))=stdBasis (1:Fin 2):=by
  ext i
  fin_cases i <;> simp [radialProj_zero,radialProj_one,stdBasis]

private theorem radialProj_basis2:
    radialProj (stdBasis (2:Fin 3))=0:=by
  ext i
  fin_cases i <;> simp [radialProj_zero,radialProj_one,stdBasis]

theorem flatPull_partial0 {f:E₂→ℝ}{z:E₃}(hf:DifferentiableAt ℝ f (radialProj z)):
    partialDeriv (0:Fin 3) (f∘radialProj) z=partialDeriv (0:Fin 2) f (radialProj z):=by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.comp z radialProj.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,radialProj_basis0]

theorem flatPull_partial1 {f:E₂→ℝ}{z:E₃}(hf:DifferentiableAt ℝ f (radialProj z)):
    partialDeriv (1:Fin 3) (f∘radialProj) z=partialDeriv (1:Fin 2) f (radialProj z):=by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.comp z radialProj.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,radialProj_basis1]

theorem flatPull_partial2 {f:E₂→ℝ}{z:E₃}(hf:DifferentiableAt ℝ f (radialProj z)):
    partialDeriv (2:Fin 3) (f∘radialProj) z=0:=by
  unfold partialDeriv
  rw [(hf.hasFDerivAt.comp z radialProj.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,radialProj_basis2,map_zero]

theorem flatPull_conductivityDiv {a u:E₂→ℝ}{V:Set E₂}(hV:IsOpen V)
    (ha:ContDiffOn ℝ ∞ a V)(hu:ContDiffOn ℝ ∞ u V){z:E₃}(hz:radialProj z∈V):
    conductivityDiv (a∘radialProj) (u∘radialProj) z=
      conductivityDiv a u (radialProj z):=by
  let F(i:Fin 2):E₂→ℝ:=fun x=>a x*partialDeriv i u x
  have hF(i:Fin 2):DifferentiableAt ℝ (F i) (radialProj z):=
    ((ha.contDiffAt (hV.mem_nhds hz)).mul
      (((hu.contDiffAt (hV.mem_nhds hz)).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)).differentiableAt (by simp)
  have hW:IsOpen (radialProj ⁻¹' V):=hV.preimage radialProj.continuous
  have G0:(fun w:E₃=>(a∘radialProj) w*partialDeriv (0:Fin 3) (u∘radialProj) w)=ᶠ[𝓝 z]
      F 0∘radialProj:=by
    filter_upwards [hW.mem_nhds hz] with w hw
    rw [flatPull_partial0 ((hu.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp))]
    rfl
  have G1:(fun w:E₃=>(a∘radialProj) w*partialDeriv (1:Fin 3) (u∘radialProj) w)=ᶠ[𝓝 z]
      F 1∘radialProj:=by
    filter_upwards [hW.mem_nhds hz] with w hw
    rw [flatPull_partial1 ((hu.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp))]
    rfl
  have G2:(fun w:E₃=>(a∘radialProj) w*partialDeriv (2:Fin 3) (u∘radialProj) w)=ᶠ[𝓝 z]
      fun _=>0:=by
    filter_upwards [hW.mem_nhds hz] with w hw
    rw [flatPull_partial2 ((hu.contDiffAt (hV.mem_nhds hw)).differentiableAt (by simp)),mul_zero]
  unfold conductivityDiv
  rw [Fin.sum_univ_three,Fin.sum_univ_two,partial_eq_germ _ G0,partial_eq_germ _ G1,
    partial_eq_germ _ G2,flatPull_partial0 (hF 0),flatPull_partial1 (hF 1)]
  unfold partialDeriv
  simp [F,partialDeriv]

def interiorFlatDomain3 (S:Space):Set E₃:=radialProj ⁻¹' interiorDomain2 S

def interiorFlatP3 (S:Space)(T:GlobalTwist S):E₃→ℝ:=physicalCoord S T 1∘radialProj

def interiorFlatDensity3 (S:Space)(T:GlobalTwist S)(c:E₂):E₃→ℝ:=
  (fun x=>physicalCoord S T 0 x/physicalCoord S T 0 c)∘radialProj

theorem interiorFlatP3_smoothOn (S:Space)(T:GlobalTwist S):
    ContDiffOn ℝ ∞ (interiorFlatP3 S T) (interiorFlatDomain3 S):=
  (physicalCoord_smoothOn S T 1).comp radialProj.contDiff.contDiffOn fun _ h=>h

theorem interiorFlatDensity3_smoothOn (S:Space)(T:GlobalTwist S)(c:E₂):
    ContDiffOn ℝ ∞ (interiorFlatDensity3 S T c) (interiorFlatDomain3 S):=by
  unfold interiorFlatDensity3
  exact ((physicalCoord_smoothOn S T 0).div_const _).comp radialProj.contDiff.contDiffOn fun _ h=>h

theorem interiorFlat_ball_subset (S:Space){c:E₂}{R:ℝ}
    (h:ball c R⊆interiorDomain2 S):
    ball (interiorFlatCenter3 c) R⊆interiorFlatDomain3 S:=by
  intro z hz
  exact h ((radialProj_dist_center_le z c).trans_lt hz)

theorem interiorFlatDensity3_ratio (S:Space)(T:GlobalTwist S)(c:E₂){R C:ℝ}
    (h:∀z∈closedBall c R,1/C≤physicalCoord S T 0 z/physicalCoord S T 0 c ∧
      physicalCoord S T 0 z/physicalCoord S T 0 c≤C):
    ∀z∈closedBall (interiorFlatCenter3 c) R,
      1/C ≤ interiorFlatDensity3 S T c z ∧ interiorFlatDensity3 S T c z≤C:=by
  intro z hz
  exact h (radialProj z) ((radialProj_dist_center_le z c).trans hz)

/-- Dividing the scalar conductivity by a fixed number divides the
actual divergence by that same number. This does not require a
lower bound for the original conductivity. -/
theorem conductivityDiv_div_const {n:ℕ}{a u:EuclideanSpace ℝ (Fin n)→ℝ}
    {z:EuclideanSpace ℝ (Fin n)}(ha:ContDiffAt ℝ ∞ a z)(hu:ContDiffAt ℝ ∞ u z)(k:ℝ):
    conductivityDiv (fun x=>a x/k) u z=k⁻¹*conductivityDiv a u z:=by
  unfold conductivityDiv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd:DifferentiableAt ℝ (fun y=>a y*partialDeriv i u y) z:=
    (ha.mul ((hu.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const)).differentiableAt (by simp)
  have He:(fun y=>a y/k*partialDeriv i u y)=
      (fun y=>k⁻¹*(a y*partialDeriv i u y)):=by funext y;ring
  rw [He]
  change fderiv ℝ (fun y=>k⁻¹*(a y*partialDeriv i u y)) z (stdBasis i)=
    k⁻¹*fderiv ℝ (fun y=>a y*partialDeriv i u y) z (stdBasis i)
  rw [(hd.hasFDerivAt.const_mul k⁻¹).fderiv]
  rfl

/-- Division by the positive center density preserves the actual
superharmonic inequality in the flat three-dimensional lift. -/
theorem interiorFlatP3_superharmonic (S:Space)(T:GlobalTwist S){c:E₂}
    (hc:c∈interiorDomain2 S){z:E₃}(hz:z∈interiorFlatDomain3 S):
    conductivityDiv (interiorFlatDensity3 S T c) (interiorFlatP3 S T) z≤0:=by
  let ρ:=physicalCoord S T 0
  let p:=physicalCoord S T 1
  let V:=interiorDomain2 S
  have hρ:0<ρ c:=physicalCoord_rho_pos S T hc
  have hV:IsOpen V:=interiorDomain2_open S
  have hρs:ContDiffOn ℝ ∞ ρ V:=physicalCoord_smoothOn S T 0
  have hps:ContDiffOn ℝ ∞ p V:=physicalCoord_smoothOn S T 1
  have hq:radialProj z∈V:=hz
  have H:=interiorLogAxial2_weighted_equation S T hq
  have hscale:=conductivityDiv_div_const (hρs.contDiffAt (hV.mem_nhds hq))
    (hps.contDiffAt (hV.mem_nhds hq)) (ρ c)
  rw [interiorFlatDensity3,interiorFlatP3,flatPull_conductivityDiv hV (hρs.div_const _) hps hq,hscale,H]
  have hpos:0<ρ (radialProj z):=physicalCoord_rho_pos S T hq
  have hs:0≤2*(∑ i:Fin 2,(LocalDisk.hyperbolicZ p (physicalCoord S T 3) i (radialProj z))^2)+
      S.Λ*Real.exp (2*physicalTargetScalar S S.a (radialProj z)):=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _=>sq_nonneg _))
      (mul_nonneg S.Λ_pos.le (Real.exp_pos _).le)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hρ.le) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) hs)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
