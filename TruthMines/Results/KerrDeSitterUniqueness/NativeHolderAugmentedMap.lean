/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderRegularResidual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderCornerCorrection
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBorderRows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAugmentedRows
import Mathlib.Tactic

/-! # The native B1 bordered equation

The unknowns are the actual four Holder profiles, reciprocal
modulus, and three real corner coefficients. The external real
parameter is the prescribed left horizon area. The four scalar
boundary rows impose the genuine axis, normalization and area
conditions. Every correction is the actual variable corner source. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open scoped NNReal ContDiff Topology Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "T" => ((Fin 4→Y)×(Fin 4→ℝ))

variable {F₀:RegularTrialFields}{μ₀:ℝ}
variable (C:(j:Fin 3)→HolderCornerFixedData F₀ μ₀ j.succ)

def holderAugmentedMap (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)(w:D×ℝ):T:=
  HolderMapCalculus.augmentedRows
    (holderRegularResidual (m:=m) (α:=α) hα ha Λ J)
    (holderBoundaryRows (m:=m+2) (α:=α) ha r₀)
    (fun j=>holderCornerCorrectionE (m:=m) (C j) ha)
    (fun j=>holderCornerCorrectionG (m:=m) (C j) ha) w

theorem holderAugmentedMap_smoothAt (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)
    {w:D×ℝ}(hw:∀j,(w.1.1,w.1.2.1)∈holderCornerDomain (m:=m) (C j) ha):
    ContDiffAt ℝ ∞ (holderAugmentedMap (m:=m) C hα ha Λ J r₀) w:=
  HolderMapCalculus.augmentedRows_smoothAt
    (holderRegularResidual (m:=m) (α:=α) hα ha Λ J)
    (holderBoundaryRows (m:=m+2) (α:=α) ha r₀)
    (fun j=>holderCornerCorrectionE (m:=m) (C j) ha)
    (fun j=>holderCornerCorrectionG (m:=m) (C j) ha)
    (holderRegularResidual_smooth (m:=m) hα ha Λ J)
    (holderBoundaryRows_smooth (m:=m+2) ha r₀) w
    (fun j=>(holderCornerCorrection_smoothAt (m:=m) (C j) ha (hw j)).1)
    (fun j=>(holderCornerCorrection_smoothAt (m:=m) (C j) ha (hw j)).2)

theorem holderAugmentedMap_beta_zero (hα:0<α)(ha:α≤1)(Λ J:ℝ)(r₀:X)
    (u:Fin 4→X)(k area:ℝ):
    holderAugmentedMap C hα ha Λ J r₀ ((u,(k,0)),area)=
      (holderRegularResidual hα ha Λ J (u,k),holderBoundaryRows ha r₀ (u,area)):=
  HolderMapCalculus.augmentedRows_beta_zero
    (holderRegularResidual (m:=m) (α:=α) hα ha Λ J)
    (holderBoundaryRows (m:=m+2) (α:=α) ha r₀)
    (fun j=>holderCornerCorrectionE (m:=m) (C j) ha)
    (fun j=>holderCornerCorrectionG (m:=m) (C j) ha) u k area

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
