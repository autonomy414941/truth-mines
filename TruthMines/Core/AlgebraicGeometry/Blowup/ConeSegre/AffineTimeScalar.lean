/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.AffineTimeMarkedChart
/-! # Global section of the affine time coordinate in the Rees chart -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
private theorem coordinate_in_square {T Y W H : Scheme.{u}} (a : T ⟶ Y) (b : Y ⟶ H)
    (c : T ⟶ W) (d : W ⟶ H) (eq : a ≫ b = c ≫ d)
    (v : Γ(Y,⊤)) (w : Γ(W,⊤)) (s : Γ(H,⊤)) (hv : v = b.appTop s)
    (hw : d.appTop s = w) : a.appTop v = c.appTop w := by
  subst v; subst w
  exact congrArg (fun f : T ⟶ H ↦ f.appTop s) eq
variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
set_option quotPrecheck false
local notation "K" => I.map (axisZero X)
local notation "L" => center (I.ideal U)
theorem timeOnBlowup_affine_coordinate :
    (affineTimeReesChart I U).appTop (timeOnAffineBlowup I) =
      (blowupProjection L).appTop ((Scheme.ΓSpecIso (.of (Polynomial Γ(X,U.val)))).inv Polynomial.X) :=
  @coordinate_in_square (overAffine L) (scheme K) (Spec (.of (Polynomial Γ(X,U.val))))
    _ (affineTimeReesChart I U) (projection K) (blowupProjection L) (ambientTimeChart U)
    (affineTimeReesChart_over I U) (timeOnAffineBlowup I)
    ((Scheme.ΓSpecIso (.of (Polynomial Γ(X,U.val)))).inv Polynomial.X) (localTimeCoordinate X)
    rfl (ambientTimeChart_coordinate U)
end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
