/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAugmentedMap
public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic

/-! # The field block of the actual bordered derivative

With the auxiliary coefficients zero, the high-order field block
of the true bordered map is exactly the derivative of the original
four regular rows. The reciprocal modulus and corner coefficients
form the four-dimensional remaining domain border. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open scoped NNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "A" => (Fin 4→X)
local notation "B" => (Fin 4→Y)
local notation "S" => (ℝ×(Fin 3→ℝ))
local notation "T" => (Fin 4→ℝ)

variable {F₀:RegularTrialFields}{μ₀:ℝ}
variable (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)

def holderUnknownMap (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)(area:ℝ)(z:A×S):B×T:=
  holderAugmentedMap (m:=m) C hα ha Λ J r₀ (z,area)

theorem holderUnknownMap_smoothAt (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)(area:ℝ)
    {z:A×S}(hz:∀j,(z.1,z.2.1)∈holderCornerDomain (m:=m) (C j) ha):
    ContDiffAt ℝ ∞ (holderUnknownMap C hα ha Λ J r₀ area) z:=by
  have H:=holderAugmentedMap_smoothAt (m:=m) C hα ha Λ J r₀
    (w:=(z,area)) (fun j=>hz j)
  have P:ContDiffAt ℝ ∞ (fun z:A×S=>(z,area)) z:=
    contDiffAt_id.prodMk contDiffAt_const
  exact H.comp z P

def holderDerivativeFieldBlock (L:(A×S)→L[ℝ](B×T)):A→L[ℝ]B:=
  (ContinuousLinearMap.fst ℝ B T).comp
    (L.comp (ContinuousLinearMap.inl ℝ A S))

theorem holderDerivativeFieldBlock_eq (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)(area:ℝ)
    (u₀:A)(k₀:ℝ)(hz:∀j,(u₀,k₀)∈holderCornerDomain (m:=m) (C j) ha):
    let L:=fderiv ℝ (holderUnknownMap C hα ha Λ J r₀ area) (u₀,(k₀,0))
    holderDerivativeFieldBlock L=
      fderiv ℝ (fun u:A=>holderRegularResidual hα ha Λ J (u,k₀)) u₀:=by
  let F:=holderUnknownMap (m:=m) C hα ha Λ J r₀ area
  let z₀:A×S:=(u₀,(k₀,0))
  have hF:DifferentiableAt ℝ F z₀:=
    (holderUnknownMap_smoothAt (m:=m) C hα ha Λ J r₀ area
      (z:=z₀) hz).differentiableAt (by simp)
  let I:A→L[ℝ](A×S):=ContinuousLinearMap.inl ℝ A S
  have hI:HasFDerivAt (fun u:A=>(u,(k₀,(0:Fin 3→ℝ)))) I u₀:=
    (hasFDerivAt_id u₀).prodMk (hasFDerivAt_const (k₀,(0:Fin 3→ℝ)) u₀)
  have hF':HasFDerivAt F (fderiv ℝ F z₀) (u₀,(k₀,(0:Fin 3→ℝ))):=hF.hasFDerivAt
  have H:HasFDerivAt (fun u:A=>F (u,(k₀,0))) ((fderiv ℝ F z₀).comp I) u₀:=by
    have h:=HasFDerivAt.comp (g:=F) (g':=fderiv ℝ F z₀)
      (f:=fun u:A=>(u,(k₀,(0:Fin 3→ℝ)))) (f':=I) u₀ hF' hI
    exact h
  have hProj:HasFDerivAt (fun u:A=>(F (u,(k₀,0))).1)
      ((ContinuousLinearMap.fst ℝ B T).comp ((fderiv ℝ F z₀).comp I)) u₀:=
    (ContinuousLinearMap.fst ℝ B T).hasFDerivAt.comp u₀ H
  have E:(fun u:A=>(F (u,(k₀,0))).1)=(fun u:A=>holderRegularResidual hα ha Λ J (u,k₀)):=by
    funext u
    unfold F holderUnknownMap
    rw [holderAugmentedMap_beta_zero]
  rw [E] at hProj
  exact hProj.fderiv.symm

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
