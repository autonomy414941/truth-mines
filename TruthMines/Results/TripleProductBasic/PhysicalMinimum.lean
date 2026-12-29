/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Determine
public import TruthMines.Results.TripleProductBasic.ReadSection

/-!
# From torsion tests to the physical minimum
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

namespace Canonical

/-!
## Reading all the moment constraints from full group periods

Absolute convergence on the smaller cone is required only for
normalized Whittaker inputs at finite-order Satake data.
-/

section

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

public lemma equal_tests (hb : Extends F b) (hl : Lifts (opposite v χ) f F)
    (hf : Admissible f) (hr : torsionTests χ A b) (hb' : Extends G b')
    (hl' : Lifts (opposite v χ) g G) (hg : Admissible g) (hr' : torsionTests χ A b') :
    matched (opposite v χ) f g := by
  intro α W hw h1 P hD htor hc
  obtain ⟨hi,he⟩ := hr α W hw h1 P hD htor hc
  obtain ⟨hi',he'⟩ := hr' α W hw h1 P hD htor hc
  have hh := (period_series hb hl hf hw hc hi).sub (period_series hb' hl' hg hw hc hi')
  rw [he,he',sub_self] at hh
  exact hh

end

/-!
## Pythagoras and uniqueness from the actual matrix periods
-/

section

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
    (hr : torsionTests χ A b) (hfin : squareNorm v (generator v b) ≠ ⊤)
    (hc : PhysicalData χ c) (ht : torsionTests χ A c) :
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

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
