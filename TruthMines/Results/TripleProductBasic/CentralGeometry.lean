/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Original
public import TruthMines.Results.TripleProductBasic.GroupMatrix
public import TruthMines.Results.TripleProductBasic.UnitRotation
import Mathlib.Tactic.FinCases

/-!
# The point and the three physical matrices before and after absorption
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Central

open Matrix
open scoped Matrix

variable {v}

private lemma embedding_scalar (z : (LocalField v)ˣ) :
    Gn.diag ![z,1,1] * embedding v (Gn.diag (fun _ => z)) = Gn.diag (fun _ => z) := by
  apply Units.ext
  ext i j
  rw [Units.val_mul,Gn.val_diag,Gn.val_diag,Matrix.diagonal_mul,embedding_val,Gn.val_diag]
  fin_cases i <;> fin_cases j <;> simp

variable (a : Scalars v) (ε : Angular v) (x : Gamma v)

public lemma blocks :
    (representative a ε x).blocks = fun i => (embedding v (x.2.1 i))⁻¹ * x.1 i := by
  funext i
  simp only [Arguments.blocks,representative,embedding_mul]
  rw [← mul_assoc _ _ (embedding v (x.2.1 i)),embedding_scalar,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]

private lemma row (i : B) (j : Fin 2) :
    (representative a ε x).point.1 i j = (basePoint v x).1 i j := by
  simp only [Arguments.point,representative,basePoint]
  rw [_root_.mul_inv_rev,← map_inv,Units.val_mul,Gn.val_diag,Matrix.mul_diagonal]
  simp only [Pi.inv_apply,Units.val_inv_eq_inv_val]
  rw [mul_left_comm,mul_inv_cancel₀ (a i).ne_zero,mul_one]

private lemma tensor (c : Corner) :
    (representative a ε x).point.2 c = (ε⁻¹).val.val * (basePoint v x).2 c := by
  have he (i : B) :
      (∏ j, ((representative a ε x).h j).val (tip i j) (c j)) =
        (∏ j, (a j).val) * ∏ j, (x.2.1 j).val (tip i j) (c j) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    exact Matrix.diagonal_mul _ _ _ _
  have hs : (∏ j, (a j).val) = (∏ j, a j).val := by simp [Fin.prod_univ_three]
  unfold Arguments.point
  dsimp only
  simp_rw [he,← mul_sum,hs]
  simp only [basePoint,representative,Units.val_mul,_root_.mul_inv_rev,Subgroup.coe_inv,
    Units.val_inv_eq_inv_val,power,_root_.zpow_neg]
  rw [mul_assoc,mul_assoc,inv_mul_cancel_left₀ (Units.ne_zero _)]

public lemma point :
    (representative a ε x).point = turn v (basePoint v x) (1,ε⁻¹) := by
  apply Prod.ext
  · funext i j
    rw [row]
    exact (congrFun (one_mulVec ((basePoint v x).1 i)) j).symm
  · have ht : tensorMatrix v (1,ε⁻¹) = 1 := tensor_one v
    simp only [turn,ht,vecMul_one]
    exact funext (tensor a ε x)

end Central

end Fourier

end TruthMines.Results.TripleProductBasic
