-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Group definitions with their basic lemmas.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price.View.Expansion

/-!
# Price of tensors presented by views
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price

variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]

/-- Price of the corresponding tensor. -/
def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  p.val V.layout (V.expand T)

/-- Price with the full central label, coefficients all one. A real number
when X nonempty; we use the dummy real value 0 if X empty.
We center automatically even if not done in the view argument. -/
def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0

variable {V : View S X}

theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  p.val_eq_bot

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Price
