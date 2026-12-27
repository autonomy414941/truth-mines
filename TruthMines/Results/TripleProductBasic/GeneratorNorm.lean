/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.CellEnergy

/-!
# The squared norm of the basic vector in chart coordinates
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

variable {v} {b : Physical v} {F : Bundle v} {χ : Scale v} {f : Section v}
  (hb : Extends F b) (hf : Lifts (opposite v χ) f F)
include hb hf

public lemma generator_torus (m : Level) :
    layer v 0 (generator v b) (m.torus v) =
      if m.index = 0 then (∫⁻ z, energy (m.amplitude v f z) ∂freeMeasure v) else 0 := by
  have hh (z) : generator v b (input v z * m.torus v) = m.amplitude v f z := by
    have hp : pack v 1 = 1 := rfl
    simpa only [hp,mul_one] using m.generator_input hb hf z 1
  simp only [layer,Level.grade_torus,fiberMass,hh]

/-- No loss or overcount in the norm on the stabilizer quotient. -/
public lemma generator_norm (hs : smooth v f) :
    squareNorm v (generator v b) = ∑' x, term v f x := by
  rw [(generator_wave hb hf).norm_spherical (generator_compact hb hf)]
  simp_rw [generator_torus hb hf]
  rw [← Level.resolve_inj.tsum_eq]
  · refine tsum_congr fun x => ?_
    simp only [Level.resolve_index,ite_true,
      Level.amplitude_integral _ hs (Level.resolve_valid x),Level.resolve_base]
  · intro m hm
    by_cases hi : m.index = 0
    · by_cases h : m.valid
      · exact ⟨m.base,Level.resolve_back h hi⟩
      · simp [Function.mem_support,Level.amplitude,h,hi,energy_zero] at hm
    · simp [Function.mem_support,hi] at hm

end Fourier

end TruthMines.Results.TripleProductBasic
