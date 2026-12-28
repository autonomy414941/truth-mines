/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationRicciFrame
import Mathlib.Tactic
/-! The exact Killing Gram jet of a circular metric written as
V(dφ−ωdt)²−U dt². The frame derivatives include the derivatives
of ω in both orders. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open ScalarJet
namespace Triangular

def coframe (ω : ℝ) : OrbitMatrix := !![1,-ω;0,1]
def coframeInv (ω : ℝ) : OrbitMatrix := !![1,ω;0,1]
def inverseDiag (U V : ℝ) : OrbitMatrix := sym2 V⁻¹ 0 (-U⁻¹)
def gramJet (U V ω : ScalarJet) : JetMatrix :=
  jetSym V (neg (mul V ω)) (sub (mul V (sq ω)) U)
def first (U V ω : ScalarJet) (i : OrbitSlot) : OrbitMatrix :=
  sym2 (V.d i) (-V.v*ω.d i) (-U.d i)
def second (U V ω : ScalarJet) (i j : OrbitSlot) : OrbitMatrix :=
  sym2 (V.dd i j) (-V.v*ω.dd i j-V.d i*ω.d j-V.d j*ω.d i)
    (-U.dd i j+2*V.v*ω.d i*ω.d j)

theorem coframe_mul_inv (ω : ℝ) : coframe ω*coframeInv ω=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coframe,coframeInv,Matrix.mul_apply,Fin.sum_univ_two]

theorem first_frame (U V ω : ScalarJet) :
    jetFirst (gramJet U V ω)=fun k=>gramCongruence (coframe ω.v) (first U V ω k) := by
  funext k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramJet,first,jetFirst,jetSym,ScalarJet.neg,ScalarJet.mul,ScalarJet.sub,ScalarJet.sq,
      gramCongruence,coframe,sym2,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] <;> ring

theorem second_frame (U V ω : ScalarJet) :
    jetSecond (gramJet U V ω)=fun k l=>gramCongruence (coframe ω.v) (second U V ω k l) := by
  funext k l
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramJet,second,jetSecond,jetSym,ScalarJet.neg,ScalarJet.mul,ScalarJet.sub,ScalarJet.sq,
      gramCongruence,coframe,sym2,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] <;> ring

theorem value_frame (U V ω : ScalarJet) :
    jetVal (gramJet U V ω)=gramCongruence (coframe ω.v) (sym2 V.v 0 (-U.v)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramJet,jetVal,jetSym,ScalarJet.neg,ScalarJet.mul,ScalarJet.sub,ScalarJet.sq,
      gramCongruence,coframe,sym2,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] <;> ring

theorem value_inv (U V ω : ScalarJet) (hU : U.v≠0) (hV : V.v≠0) :
    (jetVal (gramJet U V ω))⁻¹=coframeInv ω.v*inverseDiag U.v V.v*(coframeInv ω.v)ᵀ := by
  apply Matrix.inv_eq_left_inv
  rw [value_frame]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coframeInv,inverseDiag,gramCongruence,coframe,sym2,Matrix.mul_apply,
      Matrix.transpose_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> field_simp [hU,hV] <;> ring

end Triangular
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
