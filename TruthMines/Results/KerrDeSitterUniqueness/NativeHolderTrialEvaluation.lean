/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderRegularResidual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderReflectedFunctions
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteTrialResidual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import Mathlib.Tactic

/-! # Exact evaluation of the Banach residual on native trial fields

Every expression in the smooth Banach map evaluates to the actual
off-shell scalar row on the nonpolar rectangle. No alternative
differential operator is used for the kernel or reconstruction. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open Set Filter
open scoped NNReal ContDiff Topology Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α

def trialHolderCoefficients (ha:α≤1)(F:RegularTrialFields):Fin 4→X:=
  ![reflectedHolder (m+2) ha F.r_smooth F.r_reflected,
    reflectedHolder (m+2) ha F.a_smooth F.a_reflected,
    reflectedHolder (m+2) ha F.b_smooth F.b_reflected,
    reflectedHolder (m+2) ha F.W_smooth F.W_reflected]

theorem trialHolderCoefficients_eq (ha:α≤1)(F:RegularTrialFields):
    ((trialHolderCoefficients (m:=m) ha F 0: X):OrbitPlane→ℝ)=F.r ∧
    ((trialHolderCoefficients (m:=m) ha F 1: X):OrbitPlane→ℝ)=F.a ∧
    ((trialHolderCoefficients (m:=m) ha F 2: X):OrbitPlane→ℝ)=F.b ∧
    ((trialHolderCoefficients (m:=m) ha F 3: X):OrbitPlane→ℝ)=F.W:=by
  exact ⟨rfl,rfl,rfl,rfl⟩

@[simp] theorem lowerFirst_apply (ha:α≤1)(u:X)(p:OrbitPlane):lowerFirst ha u p=u p:=
  evenPeriodicLowerCLM_apply _ _ _ _

@[simp] theorem lowerScalar_apply (ha:α≤1)(u:X)(p:OrbitPlane):lowerScalar ha u p=u p:=
  angularInclusionCLM_apply ha u p

theorem regularRow_apply_of_eq (hα:0<α)(ha:α≤1)(i j:ℕ)(ν μ:ℝ)
    (u:X){f:OrbitPlane→ℝ}(he:(u:OrbitPlane→ℝ)=f){p:OrbitPlane}(hp:p∈Exterior):
    regularRow hα ha i j ν μ⁻¹ u p=angularScalarRow μ i j ν f p:=by
  rcases p with ⟨x,y⟩
  unfold regularRow
  rw [weightedAngularOperator_apply_of_nonpolar hα ha i j μ⁻¹ ν u x y
    (Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
    (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne']
  change μ⁻¹^2*(partialX (partialX u) (x,y)+i*cotX (x,y)*partialX u (x,y))+
    partialY (partialY u) (x,y)+j*cotY (x,y)*partialY u (x,y)-ν*u (x,y)=_
  rw [he]
  rfl

theorem regularGradientProduct_apply_of_eq (ha:α≤1)(μ:ℝ)(u v:X)
    {f g:OrbitPlane→ℝ}(hu:(u:OrbitPlane→ℝ)=f)(hv:(v:OrbitPlane→ℝ)=g)(p:OrbitPlane):
    regularGradientProduct ha μ⁻¹ u v p=conformalDot μ f g p:=by
  have e1:(lowerFirst ha u:OrbitPlane→ℝ)=f:=
    (funext (lowerFirst_apply ha u)).trans hu
  have e2:(lowerFirst ha v:OrbitPlane→ℝ)=g:=
    (funext (lowerFirst_apply ha v)).trans hv
  simp only [regularGradientProduct,HolderMapCalculus.gradient,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,
    dxProductCLM_apply,dyProduct_apply,e1,e2]
  change μ⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p=_
  rfl

@[simp] theorem cosY_apply (ha:α≤1)(p:OrbitPlane):cosY (m:=m) ha p=Real.cos p.2:=by
  rcases p with ⟨x,y⟩
  rw [cosY,swapCLM_apply,evenCosX_apply]

@[simp] theorem sineSqY_apply (ha:α≤1)(p:OrbitPlane):sineSqY (m:=m) ha p=(Real.sin p.2)^2:=by
  simp only [sineSqY,EvenPeriodic2.sub_apply,evenConst_apply,evenMul_apply,cosY_apply]
  nlinarith [Real.sin_sq_add_cos_sq p.2]

private theorem partialX_eq_orbD:partialX=orbD 0:=rfl
private theorem partialY_eq_orbD:partialY=orbD 1:=rfl

private theorem dot_orbD_eval (μ:ℝ)(f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot μ f g p=μ⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p:=rfl

theorem regularSpinDensity_eval (ha:α≤1)(μ J:ℝ)(a W:X)(p:OrbitPlane):
    regularSpinDensity ha J μ⁻¹ a W p=
      μ⁻¹^2*((1/2:ℝ)*Real.exp (-2*a p)*(Real.sin p.2)^2*orbD 0 W p)^2+
      ((1/2:ℝ)*Real.exp (-2*a p)*Real.sin p.2*twistRegularPolar J W p)^2:=by
  have e1:(lowerFirst ha W:OrbitPlane→ℝ)=(W:OrbitPlane→ℝ):=
    funext (lowerFirst_apply ha W)
  simp only [regularSpinDensity,HolderMapCalculus.spinDensity,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,
    evenMul_apply,evenExp_apply,evenConst_apply,sineSqY_apply,cosY_apply,lowerScalar_apply,
    sineYDerivativeCLM_apply,dxProductCLM_apply,e1]
  simp only [partialX_eq_orbD,partialY_eq_orbD]
  unfold twistRegularPolar
  rw [show Real.exp (-4*a p)=(Real.exp (-2*a p))^2 by
    rw [pow_two,←Real.exp_add];congr 1;ring]
  ring

theorem regularSpinDensity_apply_of_eq (ha:α≤1)(μ J:ℝ)(a W:X)
    (F:RegularTrialFields)(ea:(a:OrbitPlane→ℝ)=F.a)(ew:(W:OrbitPlane→ℝ)=F.W)(p:OrbitPlane):
    regularSpinDensity ha J μ⁻¹ a W p=trialSpinDensity F μ J p:=by
  rw [regularSpinDensity_eval,ea,ew]
  rfl

theorem holderRegularResidual_eval_finite (hα:0<α)(ha:α≤1)
    (u:Fin 4→X)(μ Λ J:ℝ){p:OrbitPlane}(hp:p∈Exterior)(i:Fin 4):
    let F:FiniteRegularTrialFields m α:=⟨u 0,u 1,u 2,u 3⟩
    holderRegularResidual hα ha Λ J (u,μ⁻¹) i p=
      F.finiteRegularTrialRow μ Λ J i p:=by
  let F:FiniteRegularTrialFields m α:=⟨u 0,u 1,u 2,u 3⟩
  have er:(u 0:OrbitPlane→ℝ)=F.r:=rfl
  have ea:(u 1:OrbitPlane→ℝ)=F.a:=rfl
  have eb:(u 2:OrbitPlane→ℝ)=F.b:=rfl
  have ew:(u 3:OrbitPlane→ℝ)=F.W:=rfl
  change holderRegularResidual hα ha Λ J (u,μ⁻¹) i p=F.finiteRegularTrialRow μ Λ J i p
  have E(i j:ℕ)(ν:ℝ)(v:X){f:OrbitPlane→ℝ}(eq:(v:OrbitPlane→ℝ)=f):=
    regularRow_apply_of_eq hα ha i j ν μ v eq hp
  have D(v w:X){f g:OrbitPlane→ℝ}(e:(v:OrbitPlane→ℝ)=f)(e':(w:OrbitPlane→ℝ)=g):=
    regularGradientProduct_apply_of_eq ha μ v w e e' p
  have H:regularSpinDensity ha J μ⁻¹ (u 1) (u 3) p=
      μ⁻¹^2*(F.Bx p)^2+(F.By J p)^2:=by
    exact regularSpinDensity_eval ha μ J (u 1) (u 3) p
  have hy:Real.sin p.2≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
  have hx:Real.sin p.1≠0:=(Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2).ne'
  have Yc(v:X)(f:OrbitPlane→ℝ)(eq:(v:OrbitPlane→ℝ)=f):
      cotDerivativeYCLM hα ha v p=cotY p*orbD 1 f p:=by
    rcases p with ⟨x,y⟩
    rw [cotDerivativeYCLM_apply,sinDivisionYCLM_apply,ite_eq_right hy,eq]
    change Real.cos y*(orbD 1 f (x,y)/Real.sin y)=_
    unfold cotY
    ring
  have Xc(v:X)(f:OrbitPlane→ℝ)(eq:(v:OrbitPlane→ℝ)=f):
      cotDerivativeXCLM hα ha v p=cotX p*orbD 0 f p:=by
    rcases p with ⟨x,y⟩
    rw [cotDerivativeXCLM_apply,sinDivisionX,ite_eq_right hx,eq]
    unfold cotX
    change Real.cos x*(orbD 0 f (x,y)/Real.sin x)=_
    ring
  let diff:=u 0-(4:ℝ)•u 1
  have de:(diff:OrbitPlane→ℝ)=fun q=>F.r q-4*F.a q:=by
    funext q
    simp [diff,er,ea]
  have dif(j:OrbitSlot):orbD j (fun q=>F.r q-4*F.a q) p=
      orbD j F.r p-4*orbD j F.a p:=by
    have hr:DifferentiableAt ℝ (F.r:OrbitPlane→ℝ) p:=
      F.r.contDiff.differentiable (by simp) p
    have ha':DifferentiableAt ℝ (F.a:OrbitPlane→ℝ) p:=
      F.a.contDiff.differentiable (by simp) p
    change fderiv ℝ ((F.r:OrbitPlane→ℝ)-(fun q=>4*F.a q)) p (planarBasis j)=_
    rw [(hr.hasFDerivAt.sub (ha'.hasFDerivAt.const_mul 4)).fderiv]
    simp [orbD]
  fin_cases i
  · change ((regularRow hα ha 2 2 0 μ⁻¹ (u 0)+regularGradientProduct ha μ⁻¹ (u 0) (u 0)-
        evenConst (m:=m) (α:=α) (μ⁻¹^2+1)+(2:ℝ)•(Λ•evenExp (m:=m) (α:=α) ha ((2:ℝ)•lowerScalar ha (u 2))):Y)) p=_
    simp only [EvenPeriodic2.add_apply,EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,
      evenConst_apply,evenExp_apply,lowerScalar_apply,E 2 2 0 _ er,D _ _ er er,eb]
    unfold FiniteRegularTrialFields.finiteRegularTrialRow
    rfl
  · change ((regularRow hα ha 1 1 0 μ⁻¹ (u 1)+cotDerivativeYCLM hα ha (u 0)+
        regularGradientProduct ha μ⁻¹ (u 0) (u 1)-evenConst (m:=m) (α:=α) 1+
        (2:ℝ)•regularSpinDensity ha J μ⁻¹ (u 1) (u 3)+Λ•evenExp (m:=m) (α:=α) ha ((2:ℝ)•lowerScalar ha (u 2)):Y)) p=_
    simp only [EvenPeriodic2.add_apply,EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,
      evenConst_apply,evenExp_apply,lowerScalar_apply,E 1 1 0 _ ea,D _ _ er ea,Yc _ _ er,H,eb]
    unfold FiniteRegularTrialFields.finiteRegularTrialRow
    rfl
  · change ((regularRow hα ha 0 0 0 μ⁻¹ (u 2)+cotDerivativeYCLM hα ha (u 1)-
        μ⁻¹^2•cotDerivativeXCLM hα ha (u 1)-cotDerivativeYCLM hα ha (u 0)+
        regularGradientProduct ha μ⁻¹ (u 1) (u 1)-regularGradientProduct ha μ⁻¹ (u 0) (u 1)-
        regularSpinDensity ha J μ⁻¹ (u 1) (u 3))) p=_
    simp only [EvenPeriodic2.add_apply,EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,
      E 0 0 0 _ eb,Yc _ _ ea,Xc _ _ ea,Yc _ _ er,D _ _ ea ea,D _ _ er ea,H]
    simp [FiniteRegularTrialFields.finiteRegularTrialRow]
    ring
  · change ((regularRow hα ha 1 5 4 μ⁻¹ (u 3)+regularGradientProduct ha μ⁻¹ diff (u 3)+
        evenMul ha (evenConst (6*J)+(4:ℝ)•evenMul ha (cosY ha) (lowerScalar ha (u 3)))
          (sinDivisionYCLM hα ha diff))) p=_
    simp only [EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,evenMul_apply,evenConst_apply,
      cosY_apply,lowerScalar_apply,E 1 5 4 _ ew,D _ _ de ew,ew]
    rcases p with ⟨x,y⟩
    rw [sinDivisionYCLM_apply,ite_eq_right hy,de]
    simp [FiniteRegularTrialFields.finiteRegularTrialRow,dot_orbD_eval,partialY_eq_orbD,dif]
    ring

theorem holderRegularResidual_eval_trial (hα:0<α)(ha:α≤1)(F:RegularTrialFields)
    (μ Λ J:ℝ){p:OrbitPlane}(hp:p∈Exterior)(i:Fin 4):
    holderRegularResidual hα ha Λ J (trialHolderCoefficients (m:=m) ha F,μ⁻¹) i p=
      F.regularTrialRow μ Λ J i p:=by
  exact holderRegularResidual_eval_finite hα ha (trialHolderCoefficients (m:=m) ha F) μ Λ J hp i

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
