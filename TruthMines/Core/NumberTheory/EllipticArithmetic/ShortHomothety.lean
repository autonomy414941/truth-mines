-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange

/-! # Pure homotheties of short Weierstrass curves

The exact previously verified scaling of the short Weierstrass equation and
the induced additive equivalence of its actual Mathlib affine-point group.
This is a specialization of the shared variable-change equivalence. -/

@[expose] public noncomputable section

open WeierstrassCurve

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

theorem shortHomothety_smul {F : Type*} [Field F] {A B A_s B_s : F} (u : Fˣ)
    (hA : A_s = (u : F) ^ 4 * A) (hB : B_s = (u : F) ^ 6 * B) :
    (⟨u⁻¹, 0, 0, 0⟩ : VariableChange F) • shortWeierstrassCurve A B =
      shortWeierstrassCurve A_s B_s := by
  ext <;>
    simp [shortWeierstrassCurve, WeierstrassCurve.variableChange_a₁,
      WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆, hA, hB]

/-- Pure homothety group isomorphism `(x_s, y_s) ↦ (u⁻² x_s, u⁻³ y_s)` from
`shortWeierstrassCurve (u⁴ A) (u⁶ B)` to `shortWeierstrassCurve A B`. -/
def shortHomothetyEquiv {F : Type*} [Field F] [DecidableEq F] (u : Fˣ) {A B A_s B_s : F}
    (hA : A_s = (u : F) ^ 4 * A) (hB : B_s = (u : F) ^ 6 * B) :
    (shortWeierstrassCurve A_s B_s).toAffine.Point ≃+
      (shortWeierstrassCurve A B).toAffine.Point :=
  (affineCurveEqPointEquiv (congrArg WeierstrassCurve.toAffine
    (shortHomothety_smul u hA hB).symm)).trans
    (variableChangePointEquiv (⟨u⁻¹, 0, 0, 0⟩ : VariableChange F) (shortWeierstrassCurve A B))

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
