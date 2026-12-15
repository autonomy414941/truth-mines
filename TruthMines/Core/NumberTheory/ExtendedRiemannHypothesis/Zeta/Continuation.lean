-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Uniqueness
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Dedekind zeta continuation and reflection of strip zeros

Assembly of the trivial-character case from Hecke L-function theory.
-/

open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

/-- For every number field, the entire pole-removed continuation
exists and its strip zeros are symmetric about the point `1/2`. -/
public theorem existsContinuation : ExistsContinuation := by
  let := Thesis.assemblyStepLTheory.{0}
  intro K _ _
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  refine ⟨g, hg, ?_⟩
  intro s hs hs' hz
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  have h1' : 1 - s ≠ 1 := by simpa using h0
  rw [← meromorphicZeta_zero_iff h1, hg.meromorphicZeta_eq_L] at hz
  rw [← meromorphicZeta_zero_iff h1', hg.meromorphicZeta_eq_L]
  simpa only [inv_one] using hecke_reflect (1 : Hecke K) hs hs' hz

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
