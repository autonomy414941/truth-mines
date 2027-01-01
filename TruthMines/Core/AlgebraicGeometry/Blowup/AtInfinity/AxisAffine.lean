/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.AxisCenter
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.TimeChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffinePolynomialCoordinate

/-! # Polynomial coordinates for the closed centre on the time-axis

The zero section is the spectrum of evaluation at zero. This links
the canonical relative axis to the native polynomial ideal calculations. -/

@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry Polynomial
open scoped Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable (R : Type u) [CommRing R]

theorem axisZero_affine :
    axisZero (Spec (.of R)) ≫ (nativeAffineIso R PUnit.{u+1}).hom =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) := by
  apply (cancel_mono (nativeAffineIso R PUnit.{u+1}).inv).mp
  rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  apply AffineSpace.hom_ext
  · rw [axisZero_over,Category.assoc,nativeAffineIso_inv_over,← Spec.map_comp,← CommRingCat.ofHom_comp]
    change 𝟙 _ = Spec.map (CommRingCat.ofHom ((evalRingHom (0 : R)).comp C))
    rw [show (evalRingHom (0 : R)).comp C = RingHom.id R from RingHom.ext (fun x ↦ eval_C ..)]
    exact (Spec.map_id _).symm
  · intro i
    rw [axisZero_coordinate,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,nativeAffineIso_inv_coord]
    let φ := CommRingCat.ofHom (evalRingHom (0 : R))
    have h : (Scheme.ΓSpecIso (.of R)).inv (φ X) =
        (Spec.map φ).appTop ((Scheme.ΓSpecIso (.of R[X])).inv X) :=
      congr($(Scheme.ΓSpecIso_inv_naturality φ).hom X)
    rw [←h]
    change 0 = (Scheme.ΓSpecIso (.of R)).inv (X.eval (0 : R))
    simp

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
