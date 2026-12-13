-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Comparison

/-!
# Logarithmic approximation on compact subsets of the spectrum
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.TensorRate

open Tensor
open TruthMines.Core.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Uniform density on any compact subset. -/
def CompactApprox : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (s : Set (Point K S)), IsCompact s →
    ∀ (f : s → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
      ∃ (x y : Obj K S) (m : ℕ), x ≠ 0 ∧ y ≠ 0 ∧ 0 < m ∧
        ∀ φ : s, |(Real.log (φ.val x) - Real.log (φ.val y)) / m - f φ| ≤ ε

end TruthMines.Core.NumberTheory.Transcendence.TensorRate
