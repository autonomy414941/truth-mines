/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodFubini
public import TruthMines.Results.TripleProductBasic.AverageSum

/-!
# The absolutely convergent integral of the matrix coefficient against three Whittaker functions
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

variable {v} {χ : Scale v} {α : Satake} {P : Parameters}
  {W : Functions v} {b : Physical v} {F : Bundle v}

open Level

public lemma group_formula {A : Weights} (hb : Extends F b)
    (hf : Lifts (opposite v χ) (average (balanced v) A) F)
    (hu : supported v (average (balanced v) A)) (hm : smooth v (average (balanced v) A))
    (hs : spherical v (average (balanced v) A))
    (hw : unramified v (opposite v χ) α W) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) :
    groupFormula v P W A (period v P W b) := by
  refine ⟨period_stabilizer P hw hb hf,period_compact P hw hb hf,?_⟩
  intro hc
  let f := average (balanced v) A
  have ht : P.cone (rootQ v) := smaller_cone v hc
  have hz (m : Level) (h : m ∉ Set.range levelOf) :
      cellIntegral P χ W f m = 0 ∧ cellNorm P χ W f m = 0 :=
    cell_invalid P χ W m fun a => h ⟨(m.base,-m.w),chart_back a⟩
  have ha : Summable (cellNorm P χ W f) := by
    apply (chart_inj.summable_iff (fun m h => (hz m h).2)).mp
    have he := symmetric_absolute v A hD hw hc
    exact Summable.congr he fun t => (cell_absolute hu hm hs hw ht t.1 t.2).symm
  have ht' : HasSum (cellIntegral P χ W f) (P.euler (rootQ v) A * ∏ i, W i 1) := by
    apply (chart_inj.hasSum_iff (fun m h => (hz m h).1)).mp
    exact (symmetric_sum v A hD hw ht).congr_fun fun t => cell_eval hu hm hs hw ht t.1 t.2
  have hme := period_coordinates P hw hb hf
  have hi := period_integrable hme (period_continuous P hw hb hf) (layer_int P χ W hu hm) ha
  exact ⟨hi,(period_hasSum hme hi).unique ht'⟩

end Fourier

end TruthMines.Results.TripleProductBasic
