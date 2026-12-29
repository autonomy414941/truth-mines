/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FlagMeasure

/-!
# Positive measure factors in powers of the residue cardinality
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

variable {n : ℕ}

@[expose] public def Q (e : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ e)

public lemma residue_gt : 1 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

public lemma residue_pos : 0 < (v.asIdeal.absNorm : ℝ) :=
  zero_lt_one.trans (residue_gt v)

public lemma Q_zero : Q v 0 = 1 := by rw [Q,zpow_zero,ENNReal.ofReal_one]

public lemma Q_pos (e : ℤ) : 0 < Q v e :=
  ENNReal.ofReal_pos.mpr (zpow_pos (residue_pos v) _)

public lemma Q_add (a b : ℤ) : Q v (a+b) = Q v a * Q v b := by
  rw [Q,Q,Q,zpow_add₀ (residue_pos v).ne',ENNReal.ofReal_mul (zpow_pos (residue_pos v) _).le]

end Fourier

end TruthMines.Results.TripleProductBasic
