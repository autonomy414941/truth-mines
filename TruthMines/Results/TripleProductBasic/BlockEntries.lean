/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.TensorAction
public import TruthMines.Results.TripleProductBasic.DiagonalAction

/-!
# Embedding the two-dimensional compact factors

The lower block acts on the matrix rows while leaving the first
row fixed.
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

private lemma zero_index :
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ B).symm 0 = .inl 0 :=
  (Equiv.symm_apply_eq _).mpr rfl

private lemma succ_index (j : Fin 2) :
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ B).symm j.succ = .inr j := by
  exact (by decide : ∀ j : Fin 2, (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ B).symm j.succ = .inr j) j

variable (r : Rotation v) (i : B)

public lemma block_first (j : B) : (block v r i).val 0 j = if j = 0 then 1 else 0 := by
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 (r.1 i).val.val
    (finSumFinEquiv.symm 0) (finSumFinEquiv.symm j) = _
  induction j using Fin.cases
  · rw [zero_index,fromBlocks_apply₁₁]; simp
  · rw [zero_index,succ_index,fromBlocks_apply₁₂]; simp

public lemma block_left (j : Fin 2) : (block v r i).val j.succ 0 = 0 := by
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 (r.1 i).val.val
    (finSumFinEquiv.symm j.succ) (finSumFinEquiv.symm 0) = _
  rw [zero_index,succ_index,fromBlocks_apply₂₁]
  rfl

public lemma block_lower (j l : Fin 2) :
    (block v r i).val j.succ l.succ = (r.1 i).val.val j l := by
  change Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (LocalField v)) 0 0 (r.1 i).val.val
    (finSumFinEquiv.symm j.succ) (finSumFinEquiv.symm l.succ) = _
  rw [succ_index,succ_index,fromBlocks_apply₂₂]

private lemma block_subring (j l : B) :
    (block v r i).val j l ∈ (Place.fin v).subring := by
  induction j using Fin.cases
  · rw [block_first]; split <;> simp
  · induction l using Fin.cases
    · rw [block_left]; simp
    · rw [block_lower,Place.mem_subring_fin]
      exact finitePlaceIntegralEntryNorm v (r.1 i).property _ _

public lemma block_compact : block v r i ∈ finitePlaceIntegralSubgroup 3 v := by
  rw [finitePlaceIntegralSubgroup,integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff]
  refine ⟨block_subring r i,?_⟩
  have he : (block v r i)⁻¹ = block v r⁻¹ i := (congrFun (block_inv r) i).symm
  change ((block v r i)⁻¹).val ∈ _
  rw [he]
  exact block_subring r⁻¹ i

end Geometry

end TruthMines.Results.TripleProductBasic
