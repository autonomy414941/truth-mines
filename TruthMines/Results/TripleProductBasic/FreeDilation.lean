/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupDilation
import Mathlib.Tactic.FinCases

/-!
# Moving a dilation past the four unipotent coordinates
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

variable (l : ℤ)

private lemma move_long (t : LocalField v) :
    shear v t * iwasawaDiagonal v (d3 l) =
      iwasawaDiagonal v (d3 l) * shear v (power v l * t) := by
  apply Units.ext
  change Matrix.transvection (1 : B) 2 t * Matrix.diagonal (fun i => power v (d3 l i)) =
    Matrix.diagonal (fun i => power v (d3 l i)) * Matrix.transvection (1 : B) 2 (power v l * t)
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection,d3,power_zero,mul_comm]

private lemma move_short (t : LocalField v) :
    line v t * iwasawaDiagonal v (d2 l) =
      iwasawaDiagonal v (d2 l) * line v (power v l * t) := by
  apply Units.ext
  change Matrix.transvection (0 : Fin 2) 1 t * Matrix.diagonal (fun i => power v (d2 l i)) =
    Matrix.diagonal (fun i => power v (d2 l i)) *
      Matrix.transvection (0 : Fin 2) 1 (power v l * t)
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection,d2,power_zero,mul_comm]

public lemma input_move (z : Free v) :
    input v z * dilation v l = dilation v l * input v (change v (fun _ => l) l z) := by
  have hs (i : B) : (Pi.single 0 (power v l * z.2) : Triple v) i =
      power v l * (Pi.single 0 z.2 : Triple v) i := by
    by_cases hi : i = 0 <;> simp [hi]
  apply Prod.ext
  · funext i
    simp only [input,dilation,change,Prod.fst_mul,Pi.mul_apply,hs,← mul_add,move_long]
  · apply Prod.ext
    · funext i
      simp only [input,dilation,change,Prod.snd_mul,Prod.fst_mul,Pi.mul_apply,hs,move_short]
    · exact (one_mul _).trans (mul_one _).symm

private lemma continuous_root {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    Continuous (fun t : LocalField v => Matrix.GeneralLinearGroup.transvection i j h t) := by
  apply (GodementJacquet.matrixVal_isOpenEmbedding v n).isEmbedding.continuous_iff.mpr
  change Continuous (fun t : LocalField v => Matrix.transvection i j t)
  apply continuous_matrix
  intro a b
  simp only [Matrix.transvection,Matrix.add_apply,Matrix.single_apply]
  exact continuous_const.add (continuous_id.if_const _ continuous_const)

public lemma continuous_input : Continuous (input v) := by
  have ht (i : B) : Continuous (fun z : Free v => (Pi.single 0 z.2 : Triple v) i) := by
    by_cases hi : i = 0
    · simpa [hi] using (continuous_snd : Continuous (fun z : Free v => z.2))
    · simp only [Pi.single_eq_of_ne hi]
      exact continuous_const
  have hs : Continuous (shear v) := continuous_root v _ _ (by decide)
  have hh : Continuous (line v) := continuous_root v _ _ (by decide)
  exact (continuous_pi fun i => hs.comp
    (((continuous_apply i).comp continuous_fst).add (ht i))).prodMk
      ((continuous_pi fun i => hh.comp (ht i)).prodMk continuous_const)

end Fourier

end TruthMines.Results.TripleProductBasic
