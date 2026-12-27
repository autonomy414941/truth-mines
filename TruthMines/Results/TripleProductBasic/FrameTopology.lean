/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Extension

/-!
# Continuity of the rotations, embeddings and normalized tensors

Use the product topology of the ambient coordinate space.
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

open Filter Topology IsUltrametricDist
variable {X : Type} [TopologicalSpace X]

private lemma continuous_component (v : FinPlace K) (i : B) :
    Continuous (fun r : Rotation v => (r.1 i).val.val) :=
  Units.continuous_val.comp (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst))

private lemma continuous_blocks (v : FinPlace K) (i : B) :
    Continuous (fun r : Rotation v => (block v r i).val) := by
  apply continuous_matrix
  intro a b
  induction a using Fin.cases
  · simp only [block_first]
    exact continuous_const
  · induction b using Fin.cases
    · simp only [block_left]
      exact continuous_const
    · rename_i j l
      simp only [block_lower]
      exact (continuous_component v i).matrix_elem j l

public lemma continuous_block (v : FinPlace K) : Continuous (block v) := by
  apply continuous_pi
  intro i
  rw [Units.continuous_iff]
  refine ⟨continuous_blocks v i,?_⟩
  have h := (continuous_blocks v i).comp (continuous_inv (G := Rotation v))
  simpa only [Function.comp_def,block_inv,Pi.inv_apply] using h

public lemma continuous_turn {p : X → Ambient v} (hp : Continuous p)
    {r : X → Rotation v} (hr : Continuous r) :
    Continuous (fun x => turn v (p x) (r x)) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    exact ((continuous_component v i).comp hr.inv).matrix_mulVec ((continuous_apply i).comp hp.fst)
  · have he : Continuous (fun x => (r x).2.val.val) :=
      Units.continuous_val.comp (continuous_subtype_val.comp hr.snd)
    have ht : Continuous (fun x => tensorMatrix v (r x)) := by
      apply continuous_matrix
      intro a b
      simp only [tensorMatrix,Matrix.of_apply]
      apply continuous_finsetProd
      intro i _
      exact ((continuous_component v i).comp hr).matrix_elem _ _
    exact he.smul (hp.snd.matrix_vecMul ht)

private lemma continuous_single (c : Corner) {f : X → LocalField v} (hf : Continuous f) :
    Continuous (fun x => Pi.single c (f x) : X → Tensor v) := by
  apply continuous_pi
  intro a
  simp only [Pi.single_apply]
  by_cases h : a = c
  · simp only [ite_eq_left h]; exact hf
  · simp only [ite_eq_right h]; exact continuous_const

public lemma continuous_coordinates (T κ : Levels) {w : X → Angles v} (hw : Continuous w)
    {d : X → LocalField v} (hd : Continuous d) :
    Continuous (fun x => coordinates v T κ (w x) (d x)) := by
  apply Continuous.prodMk continuous_const
  apply (continuous_single top hd).add
  apply continuous_finsetSum
  intro i _
  exact continuous_single (tip i) (continuous_const.mul (Units.continuous_val.comp
    (continuous_subtype_val.comp ((continuous_apply i).comp hw))))

end Geometry

end TruthMines.Results.TripleProductBasic
