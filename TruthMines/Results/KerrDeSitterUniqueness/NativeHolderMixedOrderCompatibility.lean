/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderMixedResidual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderTrialEvaluation
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularRegularityPromotion

/-!
# Compatibility of the actual mixed residual across Hölder orders

The high and lower coefficient fields may be represented in different
Hölder orders. Evaluation of their native mixed residual is independent
of the order once both inputs represent the same functions. The proof
uses the true scalar derivative evaluations, not any replacement
operator. Continuity and the existing reflection symmetry then
identify the lower-order representative also at the poles.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000

open Set
open scoped NNReal Topology ContDiff Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m n : ℕ} {α : ℝ≥0}

local notation "Plane" => ℝ × ℝ
local notation "X" m => EvenPeriodic2 (m+2) α
local notation "Y" m => EvenPeriodic2 m α
local notation "Z" m => EvenPeriodic2 (m+1) α

/-- The true lower first derivative products depend only on their
represented functions, independently of their stored Hölder orders. -/
theorem lowerGradientProduct_order_congr (ha : α≤1) (k : ℝ)
    (u v : Z m) (u' v' : Z n)
    (hu : (u : Plane→ℝ) = u') (hv : (v : Plane→ℝ) = v') (p : Plane) :
    lowerGradientProduct ha k u v p=lowerGradientProduct ha k u' v' p := by
  simp only [lowerGradientProduct,HolderMapCalculus.gradient,ContinuousLinearMap.id_apply,
    EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,dxProductCLM_apply,dyProduct_apply,hu,hv]

theorem lowerSpinDensity_order_congr (ha : α≤1) (J k : ℝ)
    (a W : Z m) (a' W' : Z n)
    (ha' : (a : Plane→ℝ) = a') (hW : (W : Plane→ℝ) = W') (p : Plane) :
    lowerSpinDensity ha J k a W p=lowerSpinDensity ha J k a' W' p := by
  simp only [lowerSpinDensity,HolderMapCalculus.spinDensity,ContinuousLinearMap.id_apply,
    EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,evenMul_apply,evenExp_apply,
    evenConst_apply,sineSqY_apply,cosY_apply,lowerToScalar_apply,sineYDerivativeCLM_apply,
    dxProductCLM_apply,ha',hW]

theorem cotDerivativeX_order_congr (hα : 0<α) (ha : α≤1)
    (u : X m) (u' : X n) (hu : (u : Plane→ℝ) = u') (x y : ℝ) :
    cotDerivativeXCLM hα ha u (x,y)=cotDerivativeXCLM hα ha u' (x,y) := by
  simp only [cotDerivativeXCLM_apply,sinDivisionX,hu]

theorem cotDerivativeY_order_congr (hα : 0<α) (ha : α≤1)
    (u : X m) (u' : X n) (hu : (u : Plane→ℝ) = u') (x y : ℝ) :
    cotDerivativeYCLM hα ha u (x,y)=cotDerivativeYCLM hα ha u' (x,y) := by
  simp only [cotDerivativeYCLM_apply,sinDivisionYCLM_apply,hu]

theorem sinDivisionY_order_congr (hα : 0<α) (ha : α≤1)
    (u : X m) (u' : X n) (hu : (u : Plane→ℝ) = u') (x y : ℝ) :
    sinDivisionYCLM hα ha u (x,y)=sinDivisionYCLM hα ha u' (x,y) := by
  simp only [sinDivisionYCLM_apply,hu]

theorem holderPrincipalCoefficient_order_congr (ha : α≤1) (J : ℝ)
    (v : Fin 4→Z m) (v' : Fin 4→Z n)
    (hv : ∀ i, (v i : Plane→ℝ) = v' i) (p : Plane) :
    holderPrincipalCoefficient ha J v p=holderPrincipalCoefficient ha J v' p := by
  simp only [holderPrincipalCoefficient,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,
    evenConst_apply,evenMul_apply,cosY_apply,lowerToScalar_apply,hv]

private theorem mixed_lower_rows (hα : 0<α) (ha : α≤1) (Λ J k : ℝ) (v : Fin 4→Z m) :
    holderMixedRegularResidual hα ha Λ J k (0,v) =
      ![lowerGradientProduct ha k (v 0) (v 0)-evenConst (k^2+1)+
          (2:ℝ)•(Λ•evenExp ha ((2:ℝ)•lowerToScalar ha (v 2))),
        lowerGradientProduct ha k (v 0) (v 1)-evenConst 1+
          (2:ℝ)•lowerSpinDensity ha J k (v 1) (v 3)+
          Λ•evenExp ha ((2:ℝ)•lowerToScalar ha (v 2)),
        lowerGradientProduct ha k (v 1) (v 1)-lowerGradientProduct ha k (v 0) (v 1)-
          lowerSpinDensity ha J k (v 1) (v 3),
        lowerGradientProduct ha k (v 0-(4:ℝ)•v 1) (v 3)] := by
  funext i
  fin_cases i <;>
    simp [holderMixedRegularResidual,HolderMapCalculus.pairedRows,HolderMapCalculus.regularRows,
      regularRow,map_sub,map_smul]

/-- The entire nonlinear lower part can be evaluated at a higher order
using the original high fields as its lower input. -/
theorem holderMixedLower_order_congr (hα : 0<α) (ha : α≤1) (Λ J k : ℝ)
    (v : Fin 4→Z m) (v' : Fin 4→Z n)
    (hv : ∀ i, (v i : Plane→ℝ) = v' i) (i : Fin 4) (p : Plane) :
    holderMixedRegularResidual hα ha Λ J k (0,v) i p =
      holderMixedRegularResidual hα ha Λ J k (0,v') i p := by
  rw [mixed_lower_rows,mixed_lower_rows]
  have D (i j : Fin 4) := lowerGradientProduct_order_congr ha k (v i) (v j)
    (v' i) (v' j) (hv i) (hv j) p
  have N := lowerSpinDensity_order_congr ha J k (v 1) (v 3) (v' 1) (v' 3) (hv 1) (hv 3) p
  have hdiff : ((v 0-(4:ℝ)•v 1 : Z m) : Plane→ℝ) =
      ((v' 0-(4:ℝ)•v' 1 : Z n) : Plane→ℝ) := by
    funext q
    simp only [EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,hv]
  have D' := lowerGradientProduct_order_congr ha k
    (v 0-(4:ℝ)•v 1) (v 3) (v' 0-(4:ℝ)•v' 1) (v' 3) hdiff (hv 3) p
  fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,EvenPeriodic2.add_apply,EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,
    evenConst_apply,evenExp_apply,lowerToScalar_apply,hv,D,N,D']

/-- Compatibility of the full genuine mixed nonlinear residual at
ordinary points. The high triangular part and the nonlinear lower part
are compared separately, retaining the actual twist coefficient. -/
theorem holderMixedRegularResidual_order_congr (hα : 0<α) (ha : α≤1) (Λ J k : ℝ)
    (u : Fin 4→X m) (u' : Fin 4→X n) (v : Fin 4→Z m) (v' : Fin 4→Z n)
    (hu : ∀ i, (u i : Plane→ℝ) = u' i) (hv : ∀ i, (v i : Plane→ℝ) = v' i)
    (i : Fin 4) (x y : ℝ) (hx : Real.sin x≠0) (hy : Real.sin y≠0) :
    holderMixedRegularResidual hα ha Λ J k (u,v) i (x,y) =
      holderMixedRegularResidual hα ha Λ J k (u',v') i (x,y) := by
  have L := holderMixedLower_order_congr hα ha Λ J k v v' hv i (x,y)
  have H := congrArg (fun f : Fin 4→Y m => f i (x,y))
    (holderMixedRegularResidual_high_delta hα ha Λ J k u v)
  have H' := congrArg (fun f : Fin 4→Y n => f i (x,y))
    (holderMixedRegularResidual_high_delta hα ha Λ J k u' v')
  have E (i j : ℕ) (ν : ℝ) (a : Fin 4) :
      regularRow hα ha i j ν k (u a) (x,y) =
      regularRow hα ha i j ν k (u' a) (x,y) :=
    weightedAngularOperator_order_congr hα ha i j k ν (u a) (u' a)
      (congrFun (hu a)) x y hx hy
  have TX (a : Fin 4) := cotDerivativeX_order_congr hα ha (u a) (u' a) (hu a) x y
  have TY (a : Fin 4) := cotDerivativeY_order_congr hα ha (u a) (u' a) (hu a) x y
  have DY (a : Fin 4) := sinDivisionY_order_congr hα ha (u a) (u' a) (hu a) x y
  have B := holderPrincipalCoefficient_order_congr ha J v v' hv (x,y)
  fin_cases i
  all_goals
    simp only [Pi.sub_apply,EvenPeriodic2.sub_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,EvenPeriodic2.add_apply,
      EvenPeriodic2.smul_apply,evenRepresentation_apply] at H H'
    simp only [E,TX,TY,DY,B] at H
    linarith only [H,H',L]

/-- Compatibility also at poles after lowering the higher output to the
common order. This uses continuity and the genuine even-periodic
representatives, rather than evaluating a quotient at a pole. -/
theorem holderMixedRegularResidual_lower_eq (hα : 0<α) (ha : α≤1) (hmn : m≤n)
    (Λ J k : ℝ) (u : Fin 4→X m) (u' : Fin 4→X n) (v : Fin 4→Z m) (v' : Fin 4→Z n)
    (hu : ∀ i, (u i : Plane→ℝ) = u' i) (hv : ∀ i, (v i : Plane→ℝ) = v' i)
    (i : Fin 4) :
    evenPeriodicLowerCLM hmn ha (holderMixedRegularResidual hα ha Λ J k (u',v') i) =
      holderMixedRegularResidual hα ha Λ J k (u,v) i := by
  let a : Y m := evenPeriodicLowerCLM hmn ha (holderMixedRegularResidual hα ha Λ J k (u',v') i)
  let b : Y m := holderMixedRegularResidual hα ha Λ J k (u,v) i
  have he : EqOn a b polarInterior := by
    intro z hz
    rw [show a z=holderMixedRegularResidual hα ha Λ J k (u',v') i z from
      evenPeriodicLowerCLM_apply hmn ha _ z]
    exact (holderMixedRegularResidual_order_congr hα ha Λ J k u u' v v' hu hv i z.1 z.2
      (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'
      (Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne').symm
  have hc := he.closure a.contDiff.continuous b.contDiff.continuous
  rw [polarInterior,closure_prod_eq,closure_Ioo Real.pi_pos.ne,← polarRectangle] at hc
  change a=b
  ext z
  obtain ⟨w,hw,hr⟩ := exists_polarRepresentative (m:=m) (α:=α) z
  exact (hr a).trans ((hc hw).trans (hr b).symm)

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
