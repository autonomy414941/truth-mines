/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DualAction
public import TruthMines.Results.TripleProductBasic.GroupDilation
import Mathlib.Tactic.FinCases

/-!
# The compact part of the stabilizing torus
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

open Matrix
open scoped Matrix

variable (ε : Angular v)

private lemma tip_rotation (g : Gamma v) (a : Corner) (i : B) :
    (∏ j, ((rotation v ε * g).2.1 j).val (tip i j) (a j)) =
      ε.val.val ^ 2 * ∏ j, (g.2.1 j).val (tip i j) (a j) := by
  let A : Fin 2 → (LocalField v)ˣ := ![1,ε.val]
  have h (j : B) :
      ((rotation v ε * g).2.1 j).val (tip i j) (a j) =
        (A (tip i j)).val * (g.2.1 j).val (tip i j) (a j) :=
    Matrix.diagonal_mul _ _ _ _
  simp_rw [h]
  rw [prod_mul_distrib]
  congr 1
  fin_cases i <;> simp [A,tip,Fin.prod_univ_three,sq]

public lemma unit_turn (p : Ambient v) :
    turn v p (1,ε^2) = (p.1, ε.val.val ^ 2 • p.2) := by
  apply Prod.ext
  · funext i
    change (1 : Matrix (Fin 2) (Fin 2) (LocalField v)) *ᵥ p.1 i = _
    exact one_mulVec _
  · change ε.val.val ^ 2 • (p.2 ᵥ* tensorMatrix v 1) = _
    rw [tensor_one,vecMul_one]

public lemma base_rotation (g : Gamma v) :
    basePoint v (rotation v ε * g) = turn v (basePoint v g) (1,ε^2) := by
  rw [unit_turn]
  apply Prod.ext
  · funext i j
    change ((axis v ε * g.2.1 i)⁻¹).val j 0 = ((g.2.1 i)⁻¹).val j 0
    rw [_root_.mul_inv_rev,axis,← map_inv,Units.val_mul,Gn.val_diag,Matrix.mul_diagonal]
    simp
  · funext a
    change power v (-(1 * g.2.2).toAdd) *
      (∑ i, ∏ j, ((rotation v ε * g).2.1 j).val (tip i j) (a j)) =
        ε.val.val ^ 2 * (power v (-g.2.2.toAdd) * _)
    simp_rw [tip_rotation]
    rw [one_mul,← mul_sum,mul_left_comm]

public lemma rotation_order : order v (rotation v ε) = 0 :=
  sum_eq_zero fun _ _ =>
    GodementJacquet.determinant_order_eq_zero_of_integral v _ (axis_mem v ε)

variable {v}

public lemma generator_rotation {b : Physical v} (hb : physicalCompact v b) (g : Gamma v) :
    generator v b (rotation v ε * g) = generator v b g := by
  rw [generator,generator,order_mul,rotation_order,zero_add,base_rotation]
  have he : (rotation v ε * g).2.2 = g.2.2 := one_mul _
  rw [he]
  congr 1
  have hm : (fun i => (embedding v ((rotation v ε * g).2.1 i))⁻¹ *
      (rotation v ε * g).1 i) = (fun i => (embedding v (g.2.1 i))⁻¹ * g.1 i) := by
    funext i
    change (embedding v (axis v ε * g.2.1 i))⁻¹ * (embedding v (axis v ε) * g.1 i) = _
    rw [embedding_mul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rw [hm]
  let r : Rotation v := (1,ε^2)
  have hr : block v r = 1 := block_one v
  have ht := hb (basePoint v g) r (fun i => (embedding v (g.2.1 i))⁻¹ * g.1 i) 1
  rw [hr] at ht
  simp only [Pi.one_apply,inv_one,one_mul,Subgroup.coe_one,mul_one] at ht
  exact ht

end Fourier

end TruthMines.Results.TripleProductBasic
