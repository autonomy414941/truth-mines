-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Moved the existing constructor from Arith/Scale/Basic without changing its definition.
module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.ExpScale

/-! # Exponential scales induced by natural-number sequences -/

@[expose] public section
noncomputable section

open Filter TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.Arith

variable (u : Ultrafilter ℕ) {h : ℕ → ℕ} (t : Tendsto h u atTop)

/-- Exponential scale with real parameter the sequence of naturals. -/
def natScale (_t : Tendsto h u atTop) : ExpScale ℕ :=
  ⟨u, _, tendsto_natCast_atTop_atTop.comp _t⟩

lemma natScale_B (n) : (natScale u t).B n = h n := rfl

end TruthMines.Core.NumberTheory.Arith
