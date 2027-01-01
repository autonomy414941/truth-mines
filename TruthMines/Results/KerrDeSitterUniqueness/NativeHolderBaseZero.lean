/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAugmentedMap
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAffineFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderTrialEvaluation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetBackground
import Mathlib.Tactic

/-! # The actual frozen spacetime gives a zero of the bordered map -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set Filter
open scoped NNReal ContDiff Topology Interval Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
open TruthMines.Results.KerrDeSitterUniqueness.SmoothAxisDivision
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}

theorem zero_of_exterior {u:EvenPeriodic2 m α}(h:∀p∈Exterior,u p=0):u=0:=by
  have ho:EqOn (u:OrbitPlane→ℝ) (fun _=>0) Exterior:=h
  have hc:=ho.closure u.contDiff.continuous continuous_const
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  rw [cl] at hc
  have R:=evenPeriodic_reflected u
  apply EvenPeriodic2.ext
  intro p
  obtain ⟨x,hx,ex⟩:=reflected_fold (f:=fun x=>u (x,p.2))
    (fun x=>(R x p.2).1) (fun x=>(R x p.2).2.1) p.1
  obtain ⟨y,hy,ey⟩:=reflected_fold (f:=fun y=>u (x,y))
    (fun y=>(R x y).2.2.1) (fun y=>(R x y).2.2.2) p.2
  have H:=hc (show (x,y)∈closedOrbitRect2 from ⟨hx,hy⟩)
  rw [ey,ex] at H
  exact H

theorem nativeRegularTrialRows_zero (S:Space)(T:GlobalTwist S){p:OrbitPlane}(hp:p∈Exterior):
    ∀i,(nativeRegularFields S T).regularTrialRow S.μ S.Λ T.J i p=0:=by
  let F:=nativeRegularFields S T
  have hA:F.trialTarget S.Λ T.J=actualTargetBackground S T:=by
    simp only [F,trialTarget,actualTargetBackground,nativeRegularFields_twist]
  have hz(k:Fin 4):residualAt S.μ (F.trialTarget S.Λ T.J) k p=0:=by
    rw [hA]
    exact residualAt_eq_zero S.μ _ (actualTargetBackground_equations S T hp) k
  have hρ:F.rho p≠0:=by
    change (nativeRegularFields S T).rho p≠0
    rw [nativeRegularFields_rho]
    exact mul_ne_zero (U_pos S hp).ne' (V_pos S hp).ne'
  obtain ⟨h0,h1,h2,h3⟩:=F.trialTarget_rawResidual S.μ S.Λ T.J hp
  have e0:F.regularTrialRow S.μ S.Λ T.J 0 p=0:=
    (mul_eq_zero.mp (h0.symm.trans (hz 0))).resolve_left hρ
  have e1:F.regularTrialRow S.μ S.Λ T.J 1 p=0:=
    (mul_eq_zero.mp (h1.symm.trans (hz 1))).resolve_left hρ
  have e2:F.regularTrialRow S.μ S.Λ T.J 2 p=0:=by
    have H:=h2.symm.trans (hz 3)
    rwa [e1,add_zero] at H
  have coeff:(1/2:ℝ)*F.rho p*Real.exp (-2*F.a p)*(Real.sin p.2)^2≠0:=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hρ) (Real.exp_ne_zero _))
      (pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne')
  have e3:F.regularTrialRow S.μ S.Λ T.J 3 p=0:=
    (mul_eq_zero.mp (h3.symm.trans (hz 2))).resolve_left coeff
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem nativeHolderRegularResidual_zero (hα:0<α)(ha:α≤1)(S:Space)(T:GlobalTwist S):
    holderRegularResidual hα ha S.Λ T.J (nativeHolderFields (n:=m+2) ha S T,S.μ⁻¹)=0:=by
  funext i
  apply zero_of_exterior
  intro p hp
  have E:=holderRegularResidual_eval_trial (m:=m) hα ha (nativeRegularFields S T)
    S.μ S.Λ T.J hp i
  exact E.trans (nativeRegularTrialRows_zero S T hp i)

theorem nativeHolderBoundaryRows_zero (ha:α≤1)(S:Space)(T:GlobalTwist S):
    let u:=nativeHolderFields (n:=m+2) ha S T
    holderBoundaryRows ha (u 0) (u,S.horizonAreaLeft)=0:=by
  let u:=nativeHolderFields (n:=m+2) ha S T
  have hx:Real.pi/2∈Icc 0 Real.pi:=⟨by positivity,by linarith [Real.pi_pos]⟩
  have A:=S.strut_free_axes (Real.pi/2) hx
  have N:u 1 (Real.pi/2,0)=u 2 (Real.pi/2,0):=by
    have H:=nativeHolderFields_values (n:=m+2) ha S T (Real.pi/2,0)
    rw [H.2.1,H.2.2.1]
    change Real.log (S.v₀ (Real.pi/2,0))=S.a (Real.pi/2,0)
    rw [A.1,Real.log_exp]
  have P:u 1 (Real.pi/2,Real.pi)=u 2 (Real.pi/2,Real.pi):=by
    have H:=nativeHolderFields_values (n:=m+2) ha S T (Real.pi/2,Real.pi)
    rw [H.2.1,H.2.2.1]
    change Real.log (S.v₀ (Real.pi/2,Real.pi))=S.a (Real.pi/2,Real.pi)
    rw [A.2,Real.log_exp]
  have area:holderHorizonArea ha 0 (u 1) (u 2)=S.horizonAreaLeft:=by
    rw [holderHorizonArea_apply]
    unfold TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.horizonAreaLeft
    congr 1
    apply intervalIntegral.integral_congr
    intro y _
    have E:=nativeHolderFields_values (n:=m+2) ha S T (0,y)
    change Real.sin y*Real.exp ((nativeHolderFields (n:=m+2) ha S T 1) (0,y)+
      (nativeHolderFields (n:=m+2) ha S T 2) (0,y))=_
    rw [E.2.1,E.2.2.1]
    change Real.sin y*Real.exp (Real.log (S.v₀ (0,y))+S.a (0,y))=
      (Real.sin y*S.v₀ (0,y))*Real.exp (S.a (0,y))
    rw [Real.exp_add,Real.exp_log (vProfile_pos S (0,y))]
    ring
  change holderBoundaryRows ha (u 0) (u,S.horizonAreaLeft)=0
  have hz:(∫p in closedOrbitRect2,(0:EvenPeriodic2 (m+2) α) p)=0:=by
    change (∫p in closedOrbitRect2,(0:ℝ))=0
    simp
  funext i
  fin_cases i <;> simp [holderBoundaryRows,N,P,area,evenEval_apply,EvenPeriodic2.sub_apply,hz]

theorem nativeHolderAugmentedMap_zero
    (hα:0<α)(ha:α≤1)(S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ):
    let u:=nativeHolderFields (n:=m+2) ha S T
    holderAugmentedMap C hα ha S.Λ T.J (u 0) ((u,(S.μ⁻¹,0)),S.horizonAreaLeft)=0:=by
  dsimp only
  rw [holderAugmentedMap_beta_zero,nativeHolderRegularResidual_zero,nativeHolderBoundaryRows_zero]
  rfl

/-- The fixed columns used in the infinitesimal kernel proof are
the same columns at the reference point of the actual nonlinear
corner correction, with the same cutoff sizes. -/
def fixedColumnsOfHolderCornerData (S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ):
    FixedCornerColumns S T where
  f:=fun j=>cornerCutoff j.succ (C j).ε
  E:=fun j=>(nativeRegularFields S T).cornerCorrectionE S.μ j.succ (C j).ε
  G:=fun j=>(nativeRegularFields S T).cornerCorrectionG S.μ j.succ (C j).ε
  f_smooth:=fun j=>(cornerCutoff_signed j.succ (C j).ε (C j).ε_pos.ne').smooth
  E_smooth:=fun j=>((nativeRegularFields S T).cornerCorrection_signed
    (C j).ε_pos (C j).det_nonzero).2.smooth
  G_smooth:=fun j=>((nativeRegularFields S T).cornerCorrection_signed
    (C j).ε_pos (C j).det_nonzero).1.smooth
  f_reflected:=fun j=>even_reflected (cornerCutoff_signed j.succ (C j).ε (C j).ε_pos.ne')
  E_reflected:=fun j=>even_reflected ((nativeRegularFields S T).cornerCorrection_signed
    (C j).ε_pos (C j).det_nonzero).2
  G_reflected:=fun j=>even_reflected ((nativeRegularFields S T).cornerCorrection_signed
    (C j).ε_pos (C j).det_nonzero).1
  values:=fun i j=>cornerCutoff_values i.succ j (C i).ε_pos (C i).ε_le
  forcing:=fun j _p hp=>(nativeRegularFields S T).actualCornerForcing_eq
    (C j).ε_pos (C j).det_nonzero hp

theorem fixedColumnsOfHolderCornerData_eval (ha:α≤1)(S:Space)(T:GlobalTwist S)
    (C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)
    (j:Fin 3)(p:OrbitPlane):
    let z:=(nativeHolderFields (n:=m+2) ha S T,S.μ⁻¹)
    let D:=fixedColumnsOfHolderCornerData S T C
    holderCornerCorrectionE (m:=m) (C j) ha z p=D.E j p∧
      holderCornerCorrectionG (m:=m) (C j) ha z p=D.G j p:=by
  have hr(q:OrbitPlane):nativeHolderFields (n:=m+2) ha S T 0 q=
      (nativeRegularFields S T).r q:=(nativeHolderFields_values ha S T q).1
  have ha0(q:OrbitPlane):nativeHolderFields (n:=m+2) ha S T 1 q=
      (nativeRegularFields S T).a q:=(nativeHolderFields_values ha S T q).2.1
  have H:=holderCornerCorrection_background (m:=m) (C j) ha hr ha0
    (z:=(nativeHolderFields (n:=m+2) ha S T,S.μ⁻¹)) rfl p
  exact ⟨H.2,H.1⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
