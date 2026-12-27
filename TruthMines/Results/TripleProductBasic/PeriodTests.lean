/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Determine
public import TruthMines.Results.TripleProductBasic.PeriodFubini

/-!
# Reading all the moment constraints from full group periods

Absolute convergence on the smaller cone is required only for
normalized Whittaker inputs.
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

namespace Canonical

open Level

variable {v} {χ : Scale v} {α : Satake} {P : Parameters} {W : Functions v}
  {f g : Section v} {F G : Bundle v} {b b' : Physical v} {A : Weights}

public lemma period_series (hb : Extends F b) (hl : Lifts (opposite v χ) f F)
    (hf : Admissible f) (hw : unramified v (opposite v χ) α W) (hc : P.integralCone (rootQ v))
    (hi : Integrable (onGroup v (period v P W b)) (Fourier.density v)) :
    HasSum (zeta v (opposite v χ) f P α W)
      (∫ c, onGroup v (period v P W b) c ∂Fourier.density v) := by
  have ht : HasSum (cellIntegral P χ W f)
      (∫ c, onGroup v (period v P W b) c ∂Fourier.density v) :=
    period_hasSum (period_coordinates P hw hb hl) hi
  have hz (m : Level) (h : m ∉ Set.range levelOf) : cellIntegral P χ W f m = 0 :=
    (cell_invalid P χ W m fun a => h ⟨(m.base,-m.w),chart_back a⟩).1
  apply ((chart_inj.hasSum_iff hz).mpr ht).congr_fun
  intro t
  exact (cell_eval hf.support hf.regular hf.radial hw (smaller_cone v hc) t.1 t.2).symm

@[expose] public def realizes (χ : Scale v) (A : Weights) (b : Physical v) : Prop :=
  ∀ (α : Satake) (W : Functions v), unramified v (opposite v χ) α W → (∀ i, W i 1 = 1) →
    ∀ P : Parameters, (∀ i j, P.D i j = (α i j : ℂ)⁻¹) → P.integralCone (rootQ v) →
      Integrable (onGroup v (period v P W b)) (Fourier.density v) ∧
      (∫ c, onGroup v (period v P W b) c ∂Fourier.density v) = P.euler (rootQ v) A

public lemma equal_tests (hb : Extends F b) (hl : Lifts (opposite v χ) f F)
    (hf : Admissible f) (hr : realizes χ A b) (hb' : Extends G b')
    (hl' : Lifts (opposite v χ) g G) (hg : Admissible g) (hr' : realizes χ A b') :
    matched (opposite v χ) f g := by
  intro α W hw h1 P hD hc
  obtain ⟨hi,he⟩ := hr α W hw h1 P hD hc
  obtain ⟨hi',he'⟩ := hr' α W hw h1 P hD hc
  have hh := (period_series hb hl hf hw hc hi).sub (period_series hb' hl' hg hw hc hi')
  rw [he,he',sub_self] at hh
  exact hh

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
