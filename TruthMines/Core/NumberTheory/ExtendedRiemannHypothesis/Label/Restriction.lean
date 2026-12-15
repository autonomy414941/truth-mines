-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push

/-!
# Context prices under field restriction
-/

@[expose] public section
noncomputable section
namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open TruthMines.Core.NumberTheory.Transcendence.Tensor

variable {S K A E : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ} [Finite E]

lemma Price.restrict_cost (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) (T : E → K) :
    (p.restrict i h).cost V T = p.cost V (i ∘ T) := by
  simp only [cost, restrict_val, View.expand_hom]

lemma Price.restrict_center [Zero S] (p : Price W v) (i : K →+* A) (h : ∀ x, v (i x) = w x)
    (V : View S E) :
    (p.restrict i h).center V = p.center V := by
  rw [center, center, restrict_cost, show i ∘ (1 : E → K) = 1 from funext fun _ => map_one i]

lemma ColdPrice.restrict_cost (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) (T : E → K) :
    (p.restrict i).cost V T = p.cost V (i ∘ T) := by
  simp only [ColdPrice.restrict, Price.restrict_cost]

lemma ColdPrice.restrict_center (p : ColdPrice A) (i : K →+* A)
    (V : View Plane E) :
    (p.restrict i).center V = p.center V := by
  simp only [ColdPrice.restrict, Price.restrict_center]

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
