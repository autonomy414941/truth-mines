/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Section

/-!
# Internal quantitative estimate for the radial average

The factor 216 counts permutations in the initial construction,
12 pays for differencing the moments, and the last power allows
for the variation of the height within each finite class.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def profileConstant : ℝ := 216 * 12 * 3 ^ 46

public lemma constant_one : 1 ≤ profileConstant := by norm_num [profileConstant]

@[expose] public def decay (f : Section v) : Prop :=
  ∀ x w y d, 0 < x.mass →
    ‖f x w y d‖ ≤ profileConstant * (1 + (x.mass : ℝ)) ^ 46 *
      rootQ v ^ (gauge v x y - ((x.mass / 960 + 1 : ℕ) : ℤ))

end TruthMines.Results.TripleProductBasic
