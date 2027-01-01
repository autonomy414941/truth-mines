/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Polynomial coordinates for the relative affine line over an affine base
The native scheme isomorphism and the formula for its projection work
over every commutative ring, not only over a coefficient field. -/
open _root_.AlgebraicGeometry CategoryTheory
open scoped Polynomial
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable (K : Type u) [CommRing K] (n : Type u) [Unique n]

def nativeAffineIso : 𝔸(n; Spec (.of K)) ≅ Spec (.of K[X]) :=
  AffineSpace.SpecIso n (.of K) ≪≫
    Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv K n).symm.toRingEquiv.toCommRingCatIso.op

theorem nativeAffineIso_inv_over :
    (nativeAffineIso K n).inv ≫ (𝔸(n; Spec (.of K)) ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X])) := by
  rw [nativeAffineIso,Iso.trans_inv,Category.assoc,AffineSpace.SpecIso_inv_over]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv K n).toRingHom) ≫
    Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun h : K →+* K[X] ↦ Spec.map (CommRingCat.ofHom h))
  apply RingHom.ext
  intro x
  exact (MvPolynomial.uniqueAlgEquiv K n).commutes x

/-- The singleton affine coordinate corresponds to the ordinary polynomial variable. -/
theorem nativeAffineIso_inv_coord (i : n) :
    (nativeAffineIso K n).inv.appTop (AffineSpace.coord (Spec (.of K)) i) =
      (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv Polynomial.X := by
  let φ := CommRingCat.ofHom (MvPolynomial.uniqueAlgEquiv K n).toRingHom
  change ((Spec.map φ) ≫ (AffineSpace.SpecIso n (.of K)).inv).appTop _ = _
  rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,AffineSpace.SpecIso_inv_appTop_coord]
  have h := congr($(Scheme.ΓSpecIso_inv_naturality φ).hom (MvPolynomial.X i))
  refine h.symm.trans ?_
  apply congrArg (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv
  change MvPolynomial.eval₂ Polynomial.C (fun _ : n ↦ Polynomial.X) (MvPolynomial.X i) = _
  exact MvPolynomial.eval₂_X ..

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush.ProjectiveLine
end
