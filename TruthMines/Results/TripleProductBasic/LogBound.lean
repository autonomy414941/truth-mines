/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.HarishChandra

/-!
# A common logarithmic upper bound on all frames
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace HC

@[expose] public def sigma (x : Base) : ℝ :=
  1 + x.mass * Real.log (v.asIdeal.absNorm : ℝ)

/-- Rapid decay on the integral frame after reinserting the physical
Plücker density. The constant becomes one at a threshold independent
of the place, the field and all six auxiliary weights. -/
@[expose] public def rapid (cutoff : ℕ → ℝ) (f : Section v) : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ (cutoff D ≤ rootQ v → C = 1) ∧
    ∀ x w y d, rootQ v ^ (-(∑ i, (x.κ i : ℤ))) * ‖f x w y d‖ * sigma v x ^ D ≤
      C * xi v x y

end HC

end TruthMines.Results.TripleProductBasic
