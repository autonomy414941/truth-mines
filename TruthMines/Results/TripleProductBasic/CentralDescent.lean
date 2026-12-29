/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MatrixIntegration
public import TruthMines.Results.TripleProductBasic.RawVariables
import Mathlib.Tactic.FinCases

/-!
# Exact central descent of the physical period
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Central

/-!
## The point and the three physical matrices before and after absorption
-/

section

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

end

/-!
## Absorption of the GL₁ variables in the actual integral

Both compact scalar units and the unrestricted auxiliary scalars
can vary independently with the effective group point.
-/

section

variable {v} {χ : Scale v} {α : Satake} {W : Functions v}
  {b : Physical v} {A : Weights} {P : Parameters}

private lemma unit_tensor (hb : physicalCompact v b) (ε : Angular v)
    (p : Ambient v) (g : Groups v) :
    b (turn v p (1,ε)) g = b p g := by
  have he := hb p (1,ε) g 1
  simpa only [block,Pi.one_apply,Subgroup.coe_one,map_one,inv_one,one_mul,mul_one] using he

public lemma absorb (P : Parameters) (hw : unramified v χ α W) (hb : physicalCompact v b)
    (a : Scalars v) (ε : Angular v) (x : Gamma v) :
    (representative a ε x).value P α W b = period v P W b x := by
  rw [Arguments.value,invariant,multiplier,blocks,point,unit_tensor hb,period,generator]
  congr 1
  exact prod_congr rfl (fun i _ => auxiliary (a i) hw i (x.1 i))

public lemma original (hw : unramified v χ α W) (hb : physicalCompact v b)
    (ht : groupFormula v P W A (period v P W b)) : originalFormula P α W A b := by
  refine ⟨raw_bijective,matrix_integration v,?_,?_⟩
  · intro r
    obtain ⟨⟨g,a,ε⟩,rfl⟩ := (raw_bijective (v := v)).surjective r
    change (representative a ε g).value P α W b =
      period v P W b (representative a ε g).effective
    rw [effective,absorb P hw hb]
  intro a ε
  have he : (fun g => (representative (a g) (ε g) g).value P α W b) =
      period v P W b := funext fun x => absorb P hw hb _ _ x
  rw [he]
  exact ht

end

end Central

end Fourier

end TruthMines.Results.TripleProductBasic
