/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderGradientProducts
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderMapCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintExtension
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import Mathlib.Tactic

/-! # The four actual regular scalar equations as a smooth Banach map

The row order is (radius, axial, area minus axial, twist). Every
singular first normal derivative is a native regularized angular
operator. The ordinary first derivatives factor through the lower
Hölder order separately. The symbol sign in the twist row is that of
the native referenceTwist convention (not a new orientation).
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open scoped NNReal Topology ContDiff Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => EvenPeriodic2 (m+1) α
local notation "Domain" => ((Fin 4→X)×ℝ)
local notation "Range" => (Fin 4→Y)

def lowerFirst (ha:α≤1):X→L[ℝ]Z:=evenPeriodicLowerCLM (m:=m+1) (n:=m+2) (by omega) ha

def lowerScalar (ha:α≤1):X→L[ℝ]Y:=angularInclusionCLM (m:=m) (α:=α) ha

def regularRow (hα:0<α)(ha:α≤1)(i j:ℕ)(ν k:ℝ)(u:X):Y:=
  weightedAngularOperator (m:=m) (α:=α) hα ha i j k ν u

theorem regularRow_smooth (hα:0<α)(ha:α≤1)(i j:ℕ)(ν:ℝ):
    ContDiff ℝ ∞ (fun z:ℝ×X=>regularRow (m:=m) (α:=α) hα ha i j ν z.1 z.2):=by
  unfold regularRow weightedAngularOperator weightedAngularLaplacian
  simp only [sub_apply,add_apply,smul_apply]
  exact (((contDiff_fst.pow 2).smul
    ((secondXCLM (m:=m) (α:=α)+(i:ℝ)•cotDerivativeXCLM (m:=m) (α:=α) hα ha).contDiff.comp contDiff_snd)).add
    ((secondYCLM (m:=m) (α:=α) ha).contDiff.comp contDiff_snd)).add
    ((contDiff_const (c:=(j:ℝ))).smul ((cotDerivativeYCLM (m:=m) (α:=α) hα ha).contDiff.comp contDiff_snd))
    |>.sub ((contDiff_const (c:=ν)).smul ((angularInclusionCLM (m:=m) (α:=α) ha).contDiff.comp contDiff_snd))

def regularGradientProduct (ha:α≤1)(k:ℝ)(u v:X):Y:=
  HolderMapCalculus.gradient (lowerFirst (m:=m) (α:=α) ha)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (dyProduct (m:=m) (α:=α) ha) (k,(u,v))

theorem regularGradientProduct_smooth (ha:α≤1):
    ContDiff ℝ ∞ (fun z:ℝ×(X×X)=>regularGradientProduct (m:=m) (α:=α) ha z.1 z.2.1 z.2.2):=by
  exact HolderMapCalculus.gradient_smooth («X»:=X) («Z»:=Z) («Y»:=Y)
    (lowerFirst (m:=m) (α:=α) ha)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (dyProduct (m:=m) (α:=α) ha)
    (dxProduct_smooth (m:=m) (α:=α) ha) (dyProduct_smooth (m:=m) (α:=α) ha)

def cosY (ha:α≤1):Y:=swapCLM (m:=m) ha (evenCosX m α ha)
def sineSqY (ha:α≤1):Y:=evenConst (m:=m) (α:=α) 1-evenMul (m:=m) (α:=α) ha (cosY (m:=m) (α:=α) ha) (cosY (m:=m) (α:=α) ha)

def regularSpinDensity (ha:α≤1)(J k:ℝ)(a W:X):Y:=
  HolderMapCalculus.spinDensity
    (lowerFirst (m:=m) (α:=α) ha) (lowerScalar (m:=m) (α:=α) ha)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (sineYDerivativeCLM (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α) (6*J)) (sineSqY (m:=m) (α:=α) ha) (cosY (m:=m) (α:=α) ha)
    (k,(a,W))

theorem regularSpinDensity_smooth (ha:α≤1)(J:ℝ):
    ContDiff ℝ ∞ (fun z:ℝ×(X×X)=>regularSpinDensity (m:=m) (α:=α) ha J z.1 z.2.1 z.2.2):=by
  exact HolderMapCalculus.spinDensity_smooth («X»:=X) («Y»:=Y) («Z»:=Z)
    (lowerFirst (m:=m) (α:=α) ha) (lowerScalar (m:=m) (α:=α) ha)
    (fun u v=>dxProductCLM (m:=m) (α:=α) ha u v)
    (sineYDerivativeCLM (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α) (6*J)) (sineSqY (m:=m) (α:=α) ha) (cosY (m:=m) (α:=α) ha)
    (dxProduct_smooth (m:=m) (α:=α) ha)
    (evenMul_smooth (m:=m) (α:=α) ha) (evenExp_smooth (m:=m) (α:=α) ha)

/-- The true row-ordered four-scalar map. The variable k is the positive
reciprocal modulus; fixed Λ,J are physical parameters. -/
def holderRegularResidual (hα:0<α)(ha:α≤1)(Λ J:ℝ)(z:Domain):Range:=
  HolderMapCalculus.regularRows
    (regularRow (m:=m) (α:=α) hα ha)
    (regularGradientProduct (m:=m) (α:=α) ha)
    (regularSpinDensity (m:=m) (α:=α) ha J)
    (cotDerivativeXCLM (m:=m) hα ha) (cotDerivativeYCLM (m:=m) hα ha)
    (sinDivisionYCLM (m:=m) hα ha) (lowerScalar (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α)) (cosY (m:=m) (α:=α) ha) Λ J z

theorem evenConst_smooth:ContDiff ℝ ∞ (evenConst (m:=m) (α:=α)):=by
  have h:evenConst (m:=m) (α:=α)=(fun c:ℝ=>c•evenConst (m:=m) (α:=α) 1):=by
    funext c
    ext p
    simp
  rw [h]
  exact contDiff_id.smul contDiff_const

theorem holderRegularResidual_smooth (hα:0<α)(ha:α≤1)(Λ J:ℝ):
    ContDiff ℝ ∞ (holderRegularResidual (m:=m) (α:=α) hα ha Λ J):=by
  exact HolderMapCalculus.regularRows_smooth («X»:=X) («Y»:=Y)
    (regularRow (m:=m) (α:=α) hα ha)
    (regularGradientProduct (m:=m) (α:=α) ha)
    (regularSpinDensity (m:=m) (α:=α) ha J)
    (cotDerivativeXCLM (m:=m) hα ha) (cotDerivativeYCLM (m:=m) hα ha)
    (sinDivisionYCLM (m:=m) hα ha) (lowerScalar (m:=m) (α:=α) ha)
    (evenMul (m:=m) (α:=α) ha) (evenExp (m:=m) (α:=α) ha)
    (evenConst (m:=m) (α:=α)) (cosY (m:=m) (α:=α) ha) Λ J
    (regularRow_smooth (m:=m) (α:=α) hα ha)
    (regularGradientProduct_smooth (m:=m) (α:=α) ha)
    (regularSpinDensity_smooth (m:=m) (α:=α) ha J)
    (evenMul_smooth (m:=m) (α:=α) ha) (evenExp_smooth (m:=m) (α:=α) ha)
    (evenConst_smooth (m:=m) (α:=α))

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
