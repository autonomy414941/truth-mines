/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Ambient

/-!
# The compact action on paired rows, tensors and matrix triples

The tensor matrix is a product of three actual entries. Composition
uses the finite product of the three two-term contractions.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

public lemma tensor_mul (r s : Rotation v) :
    tensorMatrix v (r*s) = tensorMatrix v r * tensorMatrix v s := by
  ext a b
  simp only [tensorMatrix,Matrix.of_apply,Prod.fst_mul,Pi.mul_apply,Subgroup.coe_mul,
    Units.val_mul,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

public lemma tensor_one (v : FinPlace K) : tensorMatrix v 1 = 1 := by
  ext a b
  change (∏ i, (1 : Matrix (Fin 2) (Fin 2) (LocalField v)) (a i) (b i)) = _
  simp only [Matrix.one_apply,Fintype.prod_ite_zero,prod_const_one,funext_iff]

public lemma turn_mul (p : Ambient v) (r s : Rotation v) :
    turn v (turn v p r) s = turn v p (r*s) := by
  apply Prod.ext
  · funext i
    simp only [turn,Prod.fst_mul,Pi.mul_apply,_root_.mul_inv_rev,Subgroup.coe_mul,Units.val_mul,
      mulVec_mulVec]
  · simp only [turn,smul_vecMul,vecMul_vecMul,tensor_mul,Prod.snd_mul,Subgroup.coe_mul,
      Units.val_mul,smul_smul,mul_comm]

public lemma turn_one (p : Ambient v) : turn v p 1 = p := by
  apply Prod.ext
  · funext i
    change (1 : Matrix (Fin 2) (Fin 2) (LocalField v)) *ᵥ p.1 i = p.1 i
    rw [one_mulVec]
  · change (1 : LocalField v) • (p.2 ᵥ* tensorMatrix v 1) = p.2
    rw [tensor_one,vecMul_one,one_smul]

public lemma block_mul (r s : Rotation v) : block v (r*s) = block v r * block v s := by
  funext i
  simp only [block,Prod.fst_mul,Pi.mul_apply,Subgroup.coe_mul,map_mul]

public lemma block_one (v : FinPlace K) : block v 1 = 1 := by
  funext i
  exact map_one (Units.map (blockMatrix v))

public lemma block_inv (r : Rotation v) : block v r⁻¹ = (block v r)⁻¹ := by
  funext i
  exact map_inv (Units.map (blockMatrix v)) (r.1 i).val

public lemma turn_row (T κ : Levels) (w : Angles v) (d : LocalField v)
    (r : Rotation v) (i : B) (j : Fin 2) :
    (turn v (coordinates v T κ w d) r).1 i j =
      ((r.1 i)⁻¹).val.val j 0 * power v (T i) := by
  simp [turn,coordinates,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

public lemma turn_tensor (T κ : Levels) (w : Angles v) (d : LocalField v)
    (r : Rotation v) (a : Corner) :
    (turn v (coordinates v T κ w d) r).2 a =
      r.2.val.val * (d * tensorMatrix v r top a +
        ∑ i, entry v (κ i) (w i) * tensorMatrix v r (tip i) a) := by
  simp only [turn,coordinates,add_vecMul,sum_vecMul,single_vecMul,Pi.smul_apply,
    Pi.add_apply,Finset.sum_apply,smul_eq_mul,Matrix.row_apply]

end Geometry

end TruthMines.Results.TripleProductBasic
