/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodTests
public import TruthMines.Results.TripleProductBasic.ReadSection

/-!
# Pythagoras and uniqueness from the actual matrix periods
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

variable {v} {χ : Scale v} {ξ : Scale v} {b c : Physical v}
  {F G : Bundle v} {f g : Section v} {A : Weights}

public lemma extends_sub (hb : Extends F b) (hc : Extends G c) : Extends (F-G) (b-c) := by
  constructor
  · intro T κ w d r h
    simp only [Pi.sub_apply,hb.1,hc.1,prolong]
    split <;> simp [mul_sub]
  · intro p h hp
    simp only [Pi.sub_apply,hb.2 _ _ hp,hc.2 _ _ hp,sub_self]

public lemma lifts_sub (hf : Lifts ξ f F) (hg : Lifts ξ g G) : Lifts ξ (f-g) (F-G) := by
  intro T κ w d u m k
  change F T κ w d (matrixTuple u m k) - G T κ w d (matrixTuple u m k) = _
  rw [hf,hg]
  unfold value
  split <;> simp [mul_sub]

public theorem physical_minimum (C : StratumValues)
    (hb : Extends F b) (hl : Lifts (opposite v χ) (assemble v C) F)
    (hr : realizes χ A b) (hfin : squareNorm v (generator v b) ≠ ⊤)
    (hc : PhysicalData χ c) (ht : realizes χ A c) :
    squareNorm v (generator v c) =
      squareNorm v (generator v b) + squareNorm v (generator v (c-b)) ∧
    squareNorm v (generator v b) ≤ squareNorm v (generator v c) ∧
    (squareNorm v (generator v c) = squareNorm v (generator v b) → c = b) := by
  have hm := equal_tests hc.extension hc.lifts hc.admissible ht hb hl
    (admissible_assemble v C) hr
  have hs := assembled_smooth v C
  have he := generator_norm hb hl hs
  rw [he] at hfin
  rw [he,generator_norm hc.extension hc.lifts hc.admissible.regular,
    generator_norm (extends_sub hc.extension hb) (lifts_sub hc.lifts hl)
      (difference hc.admissible (admissible_assemble v C)).regular]
  obtain ⟨h₁,h₂⟩ := minimum_from_tests C hc.admissible hm hfin
  refine ⟨pythagoras C hc.admissible
    (determine_pieces hc.admissible (admissible_assemble v C) hm),h₁,?_⟩
  intro hq
  exact extension_unique hc.extension hb hc.lifts (by rw [h₂ hq]; exact hl)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
