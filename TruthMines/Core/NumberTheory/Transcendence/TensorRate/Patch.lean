-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Basic
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Width

/-!
# Theorem 4.2

Also the whole-flat specialization on TensorPrice prices.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.TensorRate

open Tensor
open TruthMines.Core.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- In any ordinary system, on an isometrically embedded convex region,
width equals normalized Gaussian width. -/
def FlatLaw : Prop :=
  ∀ {K S E : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E]
    (p : Rates K S)
    (C : Set E), Convex ℝ C →
    ∀ (f : C → S), (∀ x y, p.d (f x) (f y) = dist x y) →
    ∀ {I : Type} [Fintype I] (g : I → C),
      p.width (f ∘ g) = W (Finset.univ.image (fun i => (g i : E)))

class Patch : Prop where
  width {K E I : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E] [Fintype I]
    (p : Price K E) (h : p.d = dist) (g : I → E) :
    p.width g = W (Finset.univ.image g)

end TruthMines.Core.NumberTheory.Transcendence.TensorRate
