/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaUpper
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxialGradient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteRegularConstraintJets
import Mathlib.Tactic

/-! The genuine finite energy-gradient inequality and two-sided
conformal and axial bounds control the first derivatives of the
hyperbolic target in physical coordinates away from the axes. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem conformalDot_self_nonneg' (μ:ℝ)(f:OrbitPlane→ℝ)(p:OrbitPlane):
    0≤conformalDot μ f f p:=by
  rw [dot_eq_dsum]
  simp only [←pow_two]
  exact Finset.sum_nonneg fun _ _=>sq_nonneg _

/-- The exact physical logarithmic gradient factor at positive
axial radius. -/
theorem nativeLogAxial_gradient_factor (S:Space){p:OrbitPlane}(hv:0<S.V p):
    (S.V p)^2*conformalDot S.μ (fun z=>Real.log (S.V z)) (fun z=>Real.log (S.V z)) p=
      conformalDot S.μ S.V S.V p:=by
  let f:=fun z=>Real.log (S.V z)
  have hd(i:Fin 2):orbD i f p=orbD i S.V p/S.V p:=
    NativeFiniteConstraint.orbD_log_at ((V_smooth S).differentiable (by simp) p) hv.ne' i
  change (S.V p)^2*conformalDot S.μ f f p=_
  simp only [conformalDot,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl,hd]
  field_simp [hv.ne']

/-- Exact physical twist gradient and first-order target energy. -/
theorem nativeTwist_gradient_factor (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hv:0<S.V p):
    conformalDot S.μ T.Y T.Y p=
      4*(S.V p)^4*(∑i:Fin 2,(nativeCurrentTwist S T i p)^2):=by
  have hRate(i:Fin 2):d S.μ i T.Y p=2*(S.V p)^2*nativeCurrentTwist S T i p:=by
    rw [nativeCurrentTwist_eq_target S T i hv,targetB,nativeOpenHorizon_target_p_eq]
    change d S.μ i T.Y p=2*(S.V p)^2*
      (d S.μ i T.Y p/(2*Real.exp (2*Real.log (S.V p))))
    rw [show 2*Real.log (S.V p)=Real.log (S.V p)+Real.log (S.V p) by ring,
      Real.exp_add,Real.exp_log hv]
    field_simp [hv.ne']
  rw [dot_eq_dsum]
  simp only [Fin.sum_univ_two,hRate]
  ring

/-- The actual target energy is the Busemann-controlled energy
divided by the positive squared axial radius. -/
theorem nativeBusemann_target_gradient_energy (S:Space)(T:GlobalTwist S)
    (hJ:T.J≠0){p:OrbitPlane}(hx:p.1∈Icc 0 Real.pi)(hy:p.2∈Ioo 0 Real.pi):
    (S.V p)^2*(conformalDot S.μ (fun z=>Real.log (S.V z)) (fun z=>Real.log (S.V z)) p+
      ∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)≤16*Real.exp (2*S.a p):=by
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  simp_rw [←nativeCurrentTwist_eq_target S T _ hv]
  rw [mul_add,nativeLogAxial_gradient_factor S hv]
  exact nativeBusemann_axial_gradient_energy S T hJ hx hy

/-- Uniform true first-jet estimates in the normalized orbit chart,
with the physical anisotropy included. The hypotheses are the
fixed-spin bounded-area conditions already used for the value bounds. -/
theorem fixedSpin_awayAxis_firstJet_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ),
      (conformalDot S.μ (fun z=>Real.log (S.V z)) (fun z=>Real.log (S.V z)) p+
        ∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2)≤C ∧
      conformalDot S.μ S.V S.V p≤C ∧ conformalDot S.μ T.Y T.Y p≤C:=by
  obtain ⟨L,hL,HL⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hδ hδ'
  obtain ⟨U,hU,HU⟩:=fixedSpin_awayAxis_axial_bounds (A:=A) hΛ hJ hδ hδ'
  obtain ⟨m,hm,HM⟩:=fixedSpin_awayAxis_X_floor (A:=A) hΛ hJ hδ hδ'
  let K:=16*Real.exp (2*L)
  have hK:0<K:=by dsimp [K];positivity
  let C:=max (K/m) (max K (4*U^2*K))
  refine ⟨C,(div_nonneg hK.le hm.le).trans (le_max_left _ _),?_⟩
  intro S T hS hT hLe hRi p hp
  have hy:p.2∈Ioo 0 Real.pi:=⟨hδ.trans_le hp.2.1,by linarith [hp.2.2]⟩
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)
  have hJ':T.J≠0:=by rwa [hT]
  have hσ:S.a p≤L:=(le_abs_self _).trans (HL S T hS hT hLe hRi p hp)
  have hU':S.V p≤U:=(HU S T hS hT hLe hRi p hp).2
  have hsq:(S.V p)^2≤U^2:=pow_le_pow_left₀ hv.le hU' _
  have hsq':m≤(S.V p)^2:=HM S T hS hT hLe hRi p hp
  have hExp:16*Real.exp (2*S.a p)≤K:=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  let P:=conformalDot S.μ (fun z=>Real.log (S.V z)) (fun z=>Real.log (S.V z)) p
  let E:=∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i p)^2
  have hP:0≤P:=conformalDot_self_nonneg' _ _ _
  have hE:0≤E:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hPE:(S.V p)^2*(P+E)≤K:=
    (nativeBusemann_target_gradient_energy S T hJ' hp.1 hy).trans hExp
  have hnorm:P+E≤K/m:=(le_div_iff₀ hm).2 (by
    calc (P+E)*m≤(P+E)*(S.V p)^2:=mul_le_mul_of_nonneg_left hsq' (add_nonneg hP hE)
      _≤K:=by simpa only [mul_comm] using hPE)
  have hV:conformalDot S.μ S.V S.V p≤K:=(nativeBusemann_axial_gradient_le S T hJ' hp.1 hy).trans hExp
  have hB:(S.V p)^2*E≤K:=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hP) (sq_nonneg _)).trans hPE
  have hY:conformalDot S.μ T.Y T.Y p≤4*U^2*K:=by
    rw [nativeTwist_gradient_factor S T hv]
    simp_rw [nativeCurrentTwist_eq_target S T _ hv]
    change 4*(S.V p)^4*E≤_
    calc _=4*(S.V p)^2*((S.V p)^2*E):=by ring
      _≤4*U^2*K:=mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hB
        (mul_nonneg (sq_nonneg _) hE) (by positivity)
  exact ⟨hnorm.trans (le_max_left _ _),hV.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hY.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private theorem physical_scalar_gradSq_eq (S:Space){f:OrbitPlane→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (physicalTargetPoint S z)):
    gradSq (physicalTargetScalar S f) z=conformalDot S.μ f f (physicalTargetPoint S z):=by
  rw [dot_eq_dsum]
  simp only [gradSq,physicalTargetScalar_partial S hf,pow_two]

/-- The same estimate for the actual physical Euclidean Fréchet
derivatives, including the open horizon sides. -/
theorem fixedSpin_awayAxis_physical_firstJet_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀z:E₂,z 0∈Icc 0 (S.μ*Real.pi)→z 1∈Icc δ (Real.pi-δ)→
      ‖fderiv ℝ (physicalTargetScalar S (fun p=>Real.log (S.V p))) z‖^2+
        (∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i (physicalTargetPoint S z))^2)≤C ∧
      ‖fderiv ℝ (physicalTargetScalar S S.V) z‖^2≤C ∧
      ‖fderiv ℝ (physicalTargetScalar S T.Y) z‖^2≤C:=by
  obtain ⟨C,hC,H⟩:=fixedSpin_awayAxis_firstJet_bounds (A:=A) hΛ hJ hδ hδ'
  refine ⟨C,hC,?_⟩
  intro S T hS hT hLe hRi z hx hy
  let p:=physicalTargetPoint S z
  have hp:p∈Icc 0 Real.pi ×ˢ Icc δ (Real.pi-δ):=by
    change (z 0/S.μ,z 1)∈_
    exact ⟨⟨div_nonneg hx.1 S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 (by linarith [hx.2])⟩,hy⟩
  have hv:0<S.V p:=mul_pos (Real.sin_pos_of_pos_of_lt_pi (hδ.trans_le hp.2.1)
    (by linarith [hp.2.2])) (vProfile_pos S _)
  have hV:DifferentiableAt ℝ S.V p:=(V_smooth S).differentiable (by simp) _
  have hLog:DifferentiableAt ℝ (fun w=>Real.log (S.V w)) p:=(hV.hasFDerivAt.log hv.ne').differentiableAt
  have hY:DifferentiableAt ℝ T.Y p:=T.smooth.differentiable (by simp) _
  have Hgrad(f:OrbitPlane→ℝ):
      ‖fderiv ℝ (physicalTargetScalar S f) z‖^2=gradSq (physicalTargetScalar S f) z:=
    gradientMagnitude_sq_eq_gradSq _ _
  rw [Hgrad,Hgrad,Hgrad,physical_scalar_gradSq_eq S hLog,
    physical_scalar_gradSq_eq S hV,physical_scalar_gradSq_eq S hY]
  exact H S T hS hT hLe hRi p hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
