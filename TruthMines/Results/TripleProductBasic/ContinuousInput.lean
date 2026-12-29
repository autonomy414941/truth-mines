/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupValue

/-!
# Continuity in the four free unipotent coordinates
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

public lemma continuous_root {n : ℕ} (i j : Fin n) (h : i ≠ j) :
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
