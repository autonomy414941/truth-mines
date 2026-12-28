/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PermutedValues

/-!
# Symmetrization stays in the range of the orthogonal projection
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

@[expose] public def jointValues (T : Weights → StratumValues) (A : Weights) : StratumValues :=
  fun s n => (6 : ℂ)⁻¹ * ∑ π : Perm, T (A.permute π) (rearrange π s) n

variable (T : Weights → StratumValues) (A : Weights)

public lemma average_range :
    average (fun a => assemble v (T a)) A = assemble v (jointValues T A) := by
  have ha := average_supported (F := fun a => assemble v (T a)) A
    (fun _ => assembled_support v _)
  have hb := assembled_support v (jointValues T A)
  funext x w y d
  by_cases h : x.integral ∧ (y,d) ∈ rectangle v x.b
  · obtain ⟨hi,hc⟩ := h
    obtain ⟨e,he,hn⟩ := stratum_exists v x w hi hc
    rw [average,assembled_value _ hi hc (mem_Icc.mp he).1 hn,jointValues]
    simp_rw [fun π => swapped_value π (T (A.permute π)) hi w hc (mem_Icc.mp he).1 hn]
    rw [← mul_sum,mul_left_comm]
  · have hz (g : Section v) (hu : supported v g) : g x w y d = 0 := by
      by_contra hn
      exact h ⟨(hu _ _ _ _ hn).1,in_box x hu hn⟩
    rw [hz _ ha,hz _ hb]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
