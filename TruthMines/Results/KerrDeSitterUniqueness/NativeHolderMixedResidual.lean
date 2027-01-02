/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderRegularResidual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderLowerTopology
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderPairedRows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import Mathlib.Tactic

/-! # The actual high/low split of the regular residual

The lower-order inputs are genuine one-derivative-lower Holder
functions. The mixed residual specializes to the original four
rows when those inputs are the native compact inclusion. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open scoped NNReal Topology ContDiff Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => EvenPeriodic2 (m+1) α

def lowerGradientProduct (ha:α≤1)(k:ℝ)(u v:Z):Y:=
  HolderMapCalculus.gradient (ContinuousLinearMap.id ℝ Z)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (dyProduct (m:=m) (α:=α) ha) (k,(u,v))

theorem lowerGradientProduct_smooth (ha:α≤1):
    ContDiff ℝ ∞ (fun z:ℝ×(Z×Z)=>lowerGradientProduct (m:=m) (α:=α) ha z.1 z.2.1 z.2.2):=
  HolderMapCalculus.gradient_smooth («X»:=Z) («Z»:=Z) («Y»:=Y)
    (ContinuousLinearMap.id ℝ Z)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (dyProduct (m:=m) (α:=α) ha)
    (dxProduct_smooth (m:=m) (α:=α) ha) (dyProduct_smooth (m:=m) (α:=α) ha)

def lowerSpinDensity (ha:α≤1)(J k:ℝ)(a W:Z):Y:=
  HolderMapCalculus.spinDensity
    (ContinuousLinearMap.id ℝ Z) (lowerToScalar (m:=m) (α:=α) ha)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (sineYDerivativeCLM (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α) (6*J)) (sineSqY (m:=m) (α:=α) ha) (cosY (m:=m) (α:=α) ha)
    (k,(a,W))

theorem lowerSpinDensity_smooth (ha:α≤1)(J:ℝ):
    ContDiff ℝ ∞ (fun z:ℝ×(Z×Z)=>lowerSpinDensity (m:=m) (α:=α) ha J z.1 z.2.1 z.2.2):=
  HolderMapCalculus.spinDensity_smooth («X»:=Z) («Z»:=Z) («Y»:=Y)
    (ContinuousLinearMap.id ℝ Z) (lowerToScalar (m:=m) (α:=α) ha)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (sineYDerivativeCLM (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α) (6*J)) (sineSqY (m:=m) (α:=α) ha) (cosY (m:=m) (α:=α) ha)
    (dxProduct_smooth (m:=m) (α:=α) ha)
    (evenMul_smooth (m:=m) (α:=α) ha) (evenExp_smooth (m:=m) (α:=α) ha)

theorem lowerToScalar_lowerFirst_eq (ha:α≤1)(u:X):
    lowerToScalar ha (lowerFirst ha u)=lowerScalar ha u:=by
  change ((lowerToScalar (m:=m) ha).comp
    (evenPeriodicLowerCLM (Nat.le_succ (m+1)) ha)) u=angularInclusionCLM ha u
  rw [lowerToScalar_comp_eq]

theorem regularGradientProduct_eq_lower (ha:α≤1)(k:ℝ)(u v:X):
    regularGradientProduct ha k u v=lowerGradientProduct ha k (lowerFirst ha u) (lowerFirst ha v):=by
  simp [regularGradientProduct,lowerGradientProduct,HolderMapCalculus.gradient]

theorem regularSpinDensity_eq_lower (ha:α≤1)(J k:ℝ)(a W:X):
    regularSpinDensity ha J k a W=lowerSpinDensity ha J k (lowerFirst ha a) (lowerFirst ha W):=by
  simp [regularSpinDensity,lowerSpinDensity,HolderMapCalculus.spinDensity,lowerToScalar_lowerFirst_eq]

theorem lowerFields_component (ha:α≤1)(u:Fin 4→X)(i:Fin 4):
    lowerFields ha u i=lowerFirst ha (u i):=rfl

def holderMixedRegularResidual (hα:0<α)(ha:α≤1)(Λ J k:ℝ)
    (z:(Fin 4→X)×(Fin 4→Z)):Fin 4→Y:=
  HolderMapCalculus.pairedRows
    (regularRow (m:=m) (α:=α) hα ha)
    (lowerGradientProduct (m:=m) (α:=α) ha)
    (lowerSpinDensity (m:=m) (α:=α) ha J)
    (cotDerivativeXCLM (m:=m) hα ha) (cotDerivativeYCLM (m:=m) hα ha)
    (sinDivisionYCLM (m:=m) hα ha) (lowerToScalar (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α)) (cosY (m:=m) (α:=α) ha) Λ J k z

theorem holderMixedRegularResidual_smooth (hα:0<α)(ha:α≤1)(Λ J k:ℝ):
    ContDiff ℝ ∞ (holderMixedRegularResidual (m:=m) (α:=α) hα ha Λ J k):=
  HolderMapCalculus.pairedRows_smooth («X»:=X) («Z»:=Z) («Y»:=Y)
    (regularRow (m:=m) (α:=α) hα ha)
    (lowerGradientProduct (m:=m) (α:=α) ha)
    (lowerSpinDensity (m:=m) (α:=α) ha J)
    (cotDerivativeXCLM (m:=m) hα ha) (cotDerivativeYCLM (m:=m) hα ha)
    (sinDivisionYCLM (m:=m) hα ha) (lowerToScalar (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α)) (cosY (m:=m) (α:=α) ha) Λ J k
    (regularRow_smooth (m:=m) (α:=α) hα ha)
    (lowerGradientProduct_smooth (m:=m) (α:=α) ha)
    (lowerSpinDensity_smooth (m:=m) (α:=α) ha J)
    (evenMul_smooth (m:=m) (α:=α) ha) (evenExp_smooth (m:=m) (α:=α) ha)
    (evenConst_smooth (m:=m) (α:=α))

theorem holderRegularResidual_eq_mixed (hα:0<α)(ha:α≤1)(Λ J k:ℝ)(u:Fin 4→X):
    holderRegularResidual hα ha Λ J (u,k)=holderMixedRegularResidual hα ha Λ J k
      (u,lowerFields ha u):=by
  funext i
  fin_cases i <;> simp [holderRegularResidual,holderMixedRegularResidual,HolderMapCalculus.pairedRows,
    HolderMapCalculus.regularRows,lowerFields_component,regularGradientProduct_eq_lower,
    regularSpinDensity_eq_lower,lowerToScalar_lowerFirst_eq,map_sub,map_smul]

def holderPrincipalCoefficient (ha:α≤1)(J:ℝ)(v:Fin 4→Z):Y:=
  evenConst (m:=m) (α:=α) (6*J)+(4:ℝ)•
    evenMul ha (cosY (m:=m) (α:=α) ha) (lowerToScalar ha (v 3))

theorem holderMixedRegularResidual_high_delta (hα:0<α)(ha:α≤1)(Λ J k:ℝ)
    (u:Fin 4→X)(v:Fin 4→Z):
    let f:=holderMixedRegularResidual hα ha Λ J k
    let Tx:=cotDerivativeXCLM (m:=m) hα ha
    let Ty:=cotDerivativeYCLM (m:=m) hα ha
    let Dy:=sinDivisionYCLM (m:=m) hα ha
    let B:=evenRepresentation ha (holderPrincipalCoefficient ha J v)
    f (u,v)-f (0,v)=
      ![regularRow hα ha 2 2 0 k (u 0),
        regularRow hα ha 1 1 0 k (u 1)+Ty (u 0),
        regularRow hα ha 0 0 0 k (u 2)-Ty (u 0)+(Ty (u 1)-k^2•Tx (u 1)),
        regularRow hα ha 1 5 4 k (u 3)+B (Dy (u 0))-(4:ℝ)•B (Dy (u 1))]:=
  HolderMapCalculus.pairedRows_high_delta («X»:=X) («Z»:=Z) («Y»:=Y)
    (fun i j ν k=>weightedAngularOperator (m:=m) hα ha i j k ν)
    (lowerGradientProduct (m:=m) (α:=α) ha)
    (lowerSpinDensity (m:=m) (α:=α) ha J)
    (cotDerivativeXCLM (m:=m) hα ha) (cotDerivativeYCLM (m:=m) hα ha)
    (sinDivisionYCLM (m:=m) hα ha) (lowerToScalar (m:=m) (α:=α) ha)
    (fun a=>evenRepresentation (m:=m) (α:=α) ha a)
    (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α)) (cosY (m:=m) (α:=α) ha) Λ J k u v

theorem evenRepresentation_eq_evenMulCLM (ha:α≤1)(g:Y):
    evenRepresentation (m:=m) (α:=α) ha g=evenMulCLM ha g:=by
  apply ContinuousLinearMap.ext
  intro u
  apply EvenPeriodic2.ext
  intro p
  rw [evenRepresentation_apply,evenMulCLM_apply]

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
