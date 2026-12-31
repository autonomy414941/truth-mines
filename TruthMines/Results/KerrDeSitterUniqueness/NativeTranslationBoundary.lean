/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslationFlux
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonJacobiKernel
public import TruthMines.Results.KerrDeSitterUniqueness.HorizonSurfaceGravity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # True translation boundary flux

At the axes the factorization of the radius and the genuine
elementary-flatness identity cancel the normal flux. At a
horizon its surviving term is precisely one half the surface
gravity times the graph Jacobi density of the constant test,
with the sign of the inward normal. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open Routhian

theorem native_axis_translationS_eq (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Ioo 0 Real.pi)(hy:y=0∨y=Real.pi):
    translationRegularS S.μ (nativeRegularFields S T) (x,y)=
      2*translationRegularP S.μ (nativeRegularFields S T) (x,y):=by
  let F:=nativeRegularFields S T
  have rel:∀t∈Icc (0:ℝ) Real.pi,regularLogV S (t,y)=S.a (t,y):=by
    intro t ht
    rcases hy with H|H
    · rw [H]
      unfold regularLogV
      rw [(S.strut_free_axes t ht).1,Real.log_exp]
    · rw [H]
      unfold regularLogV
      rw [(S.strut_free_axes t ht).2,Real.log_exp]
  have E:(fun t=>regularLogV S (t,y))=ᶠ[𝓝 x] fun t=>S.a (t,y):=by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact rel t (Ioo_subset_Icc_self ht)
  have D:=E.deriv_eq
  rw [(sliceX_hasDeriv (regularLogV_smooth S) x y).deriv,
    (sliceX_hasDeriv S.a_smooth x y).deriv] at D
  change translationRegularS S.μ F (x,y)=2*translationRegularP S.μ F (x,y)
  unfold translationRegularS translationRegularP
  rw [d_sumTwo S.μ 0 (F.a_smooth.differentiable (by simp) (x,y))
    (F.b_smooth.differentiable (by simp) (x,y)),d0,d0]
  change S.μ⁻¹*orbD 0 (regularLogV S) (x,y)+S.μ⁻¹*orbD 0 S.a (x,y)=
    2*(S.μ⁻¹*orbD 0 (regularLogV S) (x,y))
  rw [D]
  ring

theorem translationRegularV_axis_rate (μ:ℝ)(F:RegularTrialFields){p:OrbitPlane}
    (hy:Real.sin p.2=0):
    d μ 1 (translationRegularV μ F) p=Real.cos p.2*translationRegularH μ F p:=by
  rw [funext (translationRegularV_factor μ F)]
  have si:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.sin q.2):=sineCoord_smooth 1
  rw [d_product μ 1 (si.differentiable (by simp) p)
    ((translationRegularH_smooth μ F).differentiable (by simp) p)]
  rw [d1]
  change orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p*translationRegularH μ F p+
    Real.sin p.2*d μ 1 (translationRegularH μ F) p=_
  rw [show orbD 1 (fun q:OrbitPlane=>Real.sin q.2) p=Real.cos p.2 from sineCoord_first 1 1 p,hy]
  simp

theorem nativeTranslationFlux_axis (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Ioo 0 Real.pi)(hy:y=0∨y=Real.pi):
    regularTranslationFlux S.μ (nativeRegularFields S T) T.J 1 (x,y)=0:=by
  let F:=nativeRegularFields S T
  have z:Real.sin y=0:=by rcases hy with H|H <;> simp [H]
  have rho0:F.rho (x,y)=0:=by unfold RegularTrialFields.rho;simp [z]
  have v0:translationRegularV S.μ F (x,y)=0:=by rw [translationRegularV_factor,z,zero_mul]
  have dV:=translationRegularV_axis_rate S.μ F (p:=(x,y)) z
  have dS:=native_axis_translationS_eq S T hx hy
  change regularTranslationFlux S.μ F T.J 1 (x,y)=0
  unfold regularTranslationFlux regularTranslationVdp
  simp only [Fin.isValue,one_ne_zero,ite_false,rho0,v0,mul_zero,zero_mul,zero_add,add_zero,
    zero_sub,dV]
  rw [dS]
  ring

theorem nativeTranslationFlux_axis_all (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Icc 0 Real.pi)(hy:y=0∨y=Real.pi):
    regularTranslationFlux S.μ (nativeRegularFields S T) T.J 1 (x,y)=0:=by
  let f:=fun t=>regularTranslationFlux S.μ (nativeRegularFields S T) T.J 1 (t,y)
  have fc:Continuous f:=((regularTranslationFlux_smooth S.μ (nativeRegularFields S T) T.J 1).comp
    (contDiff_id.prodMk contDiff_const)).continuous
  have H:EqOn f (fun _=>0) (Ioo (0:ℝ) Real.pi):=fun t ht=>nativeTranslationFlux_axis S T ht hy
  have C:=H.closure fc continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at C
  exact C hx

private theorem nativeTranslation_horizon_fields (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi):
    let F:=nativeRegularFields S T
    F.rho (x,y)=0 ∧ translationRegularP S.μ F (x,y)=0 ∧
      translationRegularZ S.μ F (x,y)=0 ∧ translationRegularS S.μ F (x,y)=0:=by
  dsimp only
  let F:=nativeRegularFields S T
  have z:Real.sin x=0:=by rcases hx with H|H <;> simp [H]
  have a0:orbD 0 F.a (x,y)=0:=reflected_derivativeX_zero F.a_smooth F.a_reflected z
  have b0:orbD 0 F.b (x,y)=0:=reflected_derivativeX_zero F.b_smooth F.b_reflected z
  have w0:orbD 0 F.W (x,y)=0:=reflected_derivativeX_zero F.W_smooth F.W_reflected z
  refine ⟨?_,?_,?_,?_⟩
  · change F.rho (x,y)=0
    simp [RegularTrialFields.rho,RegularTrialFields.H,z]
  · change translationRegularP S.μ F (x,y)=0
    unfold translationRegularP
    rw [d0]
    change S.μ⁻¹*orbD 0 F.a (x,y)=0
    rw [a0,mul_zero]
  · change translationRegularZ S.μ F (x,y)=0
    simp [translationRegularZ,RegularTrialFields.Bx,w0]
  · change translationRegularS S.μ F (x,y)=0
    unfold translationRegularS
    rw [d_sumTwo S.μ 0 (F.a_smooth.differentiable (by simp) (x,y))
      (F.b_smooth.differentiable (by simp) (x,y)),d0,d0]
    change S.μ⁻¹*orbD 0 F.a (x,y)+S.μ⁻¹*orbD 0 F.b (x,y)=0
    simp [a0,b0]

theorem nativeTranslationV_horizon (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Icc 0 Real.pi):
    translationRegularV S.μ (nativeRegularFields S T) (x,y)=
      Real.cos x*surfaceGravityProfile S (x,0)*meridianDensity S (x,y):=by
  let F:=nativeRegularFields S T
  have zx:Real.sin x=0:=by rcases hx with H|H <;> simp [H]
  rw [←horizon_surfaceGravity_constant S hx hy]
  change translationRegularV S.μ F (x,y)=_
  rw [translationRegularV_factor]
  unfold translationRegularH
  rw [d0]
  change Real.sin y*(S.μ⁻¹*orbD 0 F.H (x,y))=_
  change Real.sin y*(S.μ⁻¹*orbD 0 (sineExp 0 F.r) (x,y))=_
  rw [sineExp_first F.r_smooth 0 0,sineCoord_first 0 0]
  have er:Real.exp (F.r (x,y))=S.u₀ (x,y)*S.v₀ (x,y):=by
    change Real.exp (regularLogU S (x,y)+regularLogV S (x,y))=_
    rw [Real.exp_add]
    simp [regularLogU,regularLogV,Real.exp_log (uProfile_pos S (x,y)),Real.exp_log (vProfile_pos S (x,y))]
  rw [er]
  unfold sineCoord cosineCoord meridianDensity surfaceGravityProfile
    TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [Real.exp_neg]
  simp [zx]
  field_simp [Real.exp_ne_zero _]

private theorem logArea_x_rate (S:Space){p:OrbitPlane}(hy:p.2∈Ioo 0 Real.pi):
    orbD 0 (logArea S.V S.a) p=orbD 0 (fun q=>regularLogV S q+S.a q) p:=by
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S p)
  have D:=((S.a_smooth.differentiable (by simp) p).hasFDerivAt).add
    (((V_smooth S).differentiable (by simp) p).hasFDerivAt.log hv.ne')
  change HasFDerivAt (logArea S.V S.a) _ p at D
  have E:orbD 0 (logArea S.V S.a) p=orbD 0 S.a p+orbD 0 S.V p/S.V p:=by
    unfold orbD
    rw [D.fderiv]
    simp [div_eq_mul_inv,mul_comm]
  rw [E,orbD_add (regularLogV_smooth S) S.a_smooth,nativeV_sineExp]
  have H:=sineExp_ratio (regularLogV_smooth S) 1 0 (p:=p)
    (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  simp at H
  rw [H]
  ring

theorem nativeTranslationS_jacobi (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Ioo 0 Real.pi):
    meridianDensity S (x,y)*d S.μ 0 (translationRegularS S.μ (nativeRegularFields S T)) (x,y)=
      graphJacobiPotential S x y:=by
  let F:=nativeRegularFields S T
  have hO:IsOpen {p:OrbitPlane|p.2∈Ioo (0:ℝ) Real.pi}:=isOpen_Ioo.preimage continuous_snd
  have E:orbD 0 (logArea S.V S.a)=ᶠ[𝓝 (x,y)]
      orbD 0 (fun q=>regularLogV S q+S.a q):=by
    filter_upwards [hO.mem_nhds hy] with q hq
    exact logArea_x_rate S hq
  have EE:orbD 0 (orbD 0 (logArea S.V S.a)) (x,y)=
      orbD 0 (orbD 0 (fun q=>regularLogV S q+S.a q)) (x,y):=
    congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 0)) E.fderiv_eq
  change meridianDensity S (x,y)*d S.μ 0 (translationRegularS S.μ F) (x,y)=_
  unfold translationRegularS graphJacobiPotential
  have H:(d S.μ 0 (fun q=>F.a q+F.b q))=
      fun q=>S.μ⁻¹*orbD 0 (fun q=>regularLogV S q+S.a q) q:=by
    funext q; rw [d0];rfl
  rw [H,d_scale_nonzero S.μ 0 (inv_ne_zero S.μ_pos.ne'),d0,horizonDensity_second_eq S hx hy,EE]
  change meridianDensity S (x,y)*(S.μ⁻¹*(S.μ⁻¹*orbD 0
    (orbD 0 (fun q=>regularLogV S q+S.a q)) (x,y)))=_
  ring

theorem nativeTranslationFlux_horizon (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x=0∨x=Real.pi)(hy:y∈Icc 0 Real.pi):
    regularTranslationFlux S.μ (nativeRegularFields S T) T.J 0 (x,y)=
      (1/2:ℝ)*Real.cos x*surfaceGravityProfile S (x,0)*graphJacobiPotential S x y:=by
  let F:=nativeRegularFields S T
  have H:EqOn (fun y=>regularTranslationFlux S.μ F T.J 0 (x,y))
      (fun y=>(1/2:ℝ)*Real.cos x*surfaceGravityProfile S (x,0)*graphJacobiPotential S x y)
      (Ioo (0:ℝ) Real.pi):=by
    intro t ht
    obtain ⟨r0,P0,Z0,s0⟩:=nativeTranslation_horizon_fields S T (y:=t) hx
    change regularTranslationFlux S.μ F T.J 0 (x,t)=_
    unfold regularTranslationFlux
    rw [P0,Z0,s0,r0]
    simp only [zero_mul,zero_add,add_zero,sub_zero,mul_zero]
    rw [nativeTranslationV_horizon S T hx (Ioo_subset_Icc_self ht)]
    have E:=nativeTranslationS_jacobi S T hx ht
    change meridianDensity S (x,t)*d S.μ 0 (translationRegularS S.μ F) (x,t)=_ at E
    calc _=(1/2:ℝ)*Real.cos x*surfaceGravityProfile S (x,0)*
        (meridianDensity S (x,t)*d S.μ 0 (translationRegularS S.μ F) (x,t)):=by ring
      _=_:=by rw [E]
  have fc:Continuous (fun y=>regularTranslationFlux S.μ F T.J 0 (x,y)):=
    ((regularTranslationFlux_smooth S.μ F T.J 0).comp (contDiff_const.prodMk contDiff_id)).continuous
  have gc:Continuous (fun y=>(1/2:ℝ)*Real.cos x*surfaceGravityProfile S (x,0)*graphJacobiPotential S x y):=
    continuous_const.mul (graphJacobiPotential_smooth S x).continuous
  have E:=H.closure fc gc
  rw [closure_Ioo Real.pi_pos.ne] at E
  exact E hy

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
