/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.AngularAllRealFredholm
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAngularHelpers
import Mathlib.Tactic

/-! # Principal lower-triangular blocks of the actual bordered equation

The four main diagonal operators are the native weighted angular
operators.  Every remaining second-order regularized direction is
strictly below the diagonal; the twist coefficient is frozen at
the reference field. The lower-order terms will be separated through
the compact actual one-derivative inclusion. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open scoped NNReal ContDiff Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α

def principalDiagonal (hα:0<α)(ha:α≤1)(k:ℝ):Fin 4→(X→L[ℝ]Y):=
  ![weightedAngularOperator (m:=m) hα ha 2 2 k 0,
    weightedAngularOperator (m:=m) hα ha 1 1 k 0,
    weightedAngularOperator (m:=m) hα ha 0 0 k 0,
    weightedAngularOperator (m:=m) hα ha 1 5 k 4]

def principalOffDiagonal (hα:0<α)(ha:α≤1)(k:ℝ)(g:Y):Fin 4→Fin 4→(X→L[ℝ]Y):=
  let Ty:=cotDerivativeYCLM (m:=m) hα ha
  let Tx:=k^2•cotDerivativeXCLM (m:=m) hα ha
  let B: X→L[ℝ]Y:=(evenMulCLM ha g).comp (sinDivisionYCLM hα ha)
  ![![0,0,0,0],![Ty,0,0,0],![-Ty,Ty-Tx,0,0],![B,(-4:ℝ)•B,0,0]]

theorem principalDiagonal_fredholm_index_zero (hα:0<α)(ha:α<1){k:ℝ}(hk:0<k)(i:Fin 4):
    (principalDiagonal (m:=m) hα ha.le k i).IsFredholm∧
      (principalDiagonal (m:=m) hα ha.le k i).index=0:=by
  fin_cases i
  · exact weightedAngular_isFredholm_index_zero (m:=m) hα ha 2 2 hk (ν:=0) (by norm_num)
  · exact weightedAngular_isFredholm_index_zero (m:=m) hα ha 1 1 hk (ν:=0) (by norm_num)
  · exact weightedAngular_isFredholm_index_zero (m:=m) hα ha 0 0 hk (ν:=0) (by norm_num)
  · exact weightedAngular_isFredholm_index_zero (m:=m) hα ha 1 5 hk (ν:=4) (by norm_num)

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
