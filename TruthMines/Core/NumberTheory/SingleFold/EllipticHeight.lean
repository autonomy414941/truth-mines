-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Moved imports and namespaces by subject, narrowed dependencies and used Lean modules.
-- Reused the approximate parallelogram law now available in Mathlib.
module

public import TruthMines.Core.NumberTheory.SingleFold.LocalDescent

public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

namespace TruthMines.Core.NumberTheory

namespace SingleFold.CurveHeight

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

abbrev E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -25, 0⟩

instance : E.IsElliptic := by
  constructor
  norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma E_equation {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 25*x := by
  simpa [WeierstrassCurve.Affine.equation_iff, E, sub_eq_add_neg] using h.1

noncomputable abbrev naiveHeight (P : E.Point) : ℝ := P.naiveHeight

theorem approximate_parallelogram :
    ∃ C : ℝ, ∀ P Q : E.Point,
      |naiveHeight (P+Q) + naiveHeight (P-Q) -
        2*(naiveHeight P+naiveHeight Q)| ≤ C := by
  exact WeierstrassCurve.Affine.approx_parallelogram_law E

end SingleFold.CurveHeight

end TruthMines.Core.NumberTheory
