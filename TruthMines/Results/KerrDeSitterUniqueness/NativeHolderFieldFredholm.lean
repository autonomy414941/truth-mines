/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderMixedResidual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderPrincipalData
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderCompactChainRule
public import TruthMines.Core.OperatorTheory.Fredholm.BlockIndex
import Mathlib.Tactic

/-! # The actual Fredholm field derivative

The high-order part is precisely the native four-block lower
triangular operator, and the lower-order part is compact by the
actual Holder inclusion. Its index is zero for positive reciprocal
modulus. The four scalar border coordinates preserve this index. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 700000
open scoped NNReal Topology ContDiff Matrix BigOperators
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
open TruthMines.Core.OperatorTheory.Fredholm

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m:ℕ}{α:ℝ≥0}
local notation "X" => EvenPeriodic2 (m+2) α
local notation "Y" => EvenPeriodic2 m α
local notation "Z" => EvenPeriodic2 (m+1) α

def holderPrincipal (hα:0<α)(ha:α≤1)(k:ℝ)(g:Y):(Fin 4→X)→L[ℝ](Fin 4→Y):=
  lowerTriangularCLM (principalDiagonal (m:=m) hα ha k)
    (principalOffDiagonal (m:=m) hα ha k g)

theorem holderPrincipal_fredholm_index_zero (hα:0<α)(ha:α<1){k:ℝ}(hk:0<k)(g:Y):
    (holderPrincipal hα ha.le k g).IsFredholm∧(holderPrincipal hα ha.le k g).index=0:=by
  let D:=principalDiagonal (m:=m) hα ha.le k
  let B:=principalOffDiagonal (m:=m) hα ha.le k g
  have hD:∀i,(D i).IsFredholm:=fun i=>(principalDiagonal_fredholm_index_zero hα ha hk i).1
  have hI:∀i,(D i).index=0:=fun i=>(principalDiagonal_fredholm_index_zero hα ha hk i).2
  refine ⟨isFredholm_lowerTriangular D B hD,?_⟩
  change (lowerTriangularCLM D B).index=0
  rw [index_lowerTriangular D B hD]
  simp [hI]

theorem holderPrincipal_rows (hα:0<α)(ha:α≤1)(k:ℝ)(g:Y)(u:Fin 4→X):
    let Tx:=cotDerivativeXCLM (m:=m) hα ha
    let Ty:=cotDerivativeYCLM (m:=m) hα ha
    let Dy:=sinDivisionYCLM (m:=m) hα ha
    let B:=evenRepresentation ha g
    holderPrincipal hα ha k g u=
      ![regularRow hα ha 2 2 0 k (u 0),
        regularRow hα ha 1 1 0 k (u 1)+Ty (u 0),
        regularRow hα ha 0 0 0 k (u 2)-Ty (u 0)+(Ty (u 1)-k^2•Tx (u 1)),
        regularRow hα ha 1 5 4 k (u 3)+B (Dy (u 0))-(4:ℝ)•B (Dy (u 1))]:=by
  funext i
  fin_cases i <;>
    simp [holderPrincipal,principalDiagonal,principalOffDiagonal,regularRow,lowerTriangularCLM_apply,
      Finset.sum_filter,Fin.sum_univ_four,evenRepresentation_eq_evenMulCLM,
      sub_apply,smul_apply] <;> abel
  all_goals rw [smul_assoc]

theorem holderField_fredholm_index_zero (hα:0<α)(ha:α<1){k:ℝ}(hk:0<k)
    (Λ J:ℝ)(u₀:Fin 4→X):
    let D:=fderiv ℝ (fun u:Fin 4→X=>holderRegularResidual hα ha.le Λ J (u,k)) u₀
    D.IsFredholm∧D.index=0:=by
  let L:(Fin 4→X)→L[ℝ](Fin 4→Z):=lowerFields ha.le
  let G:=holderMixedRegularResidual (m:=m) (α:=α) hα ha.le Λ J k
  let g:=holderPrincipalCoefficient ha.le J (L u₀)
  let P:(Fin 4→X)→L[ℝ](Fin 4→Y):=holderPrincipal hα ha.le k g
  have hG:DifferentiableAt ℝ G (u₀,L u₀):=
    (holderMixedRegularResidual_smooth (m:=m) hα ha.le Λ J k).differentiable (by simp) _
  have hL:IsCompactOperator L:=lowerFields_compact hα ha
  have hP:∀u,G (u,L u₀)-G (0,L u₀)=P u:=by
    intro u
    exact (holderMixedRegularResidual_high_delta hα ha.le Λ J k u (L u₀)).trans
      (holderPrincipal_rows hα ha.le k g u).symm
  obtain ⟨K,hK,hD⟩:=HolderMapCalculus.derivative_of_high_low G L hL u₀ hG P hP
  have hEq:(fun u:Fin 4→X=>holderRegularResidual hα ha.le Λ J (u,k))=
      (fun u=>G (u,L u)):=funext (holderRegularResidual_eq_mixed hα ha.le Λ J k)
  have hF:=holderPrincipal_fredholm_index_zero hα ha hk g
  rw [hEq,hD]
  exact ⟨isFredholm_add_compact hF.1 hK,(index_add_compact hF.1 hK).trans hF.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
