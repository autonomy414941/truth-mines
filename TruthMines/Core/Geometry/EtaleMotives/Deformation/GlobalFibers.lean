/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GlobalTime

/-! # Fibres of the global deformation in the affine atlas -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} {k : Type u} [CommRing k] (s : X ⟶ Spec (CommRingCat.of k))
  (I : X.IdealSheafData)

/-- The origin used in the scheme pullback is the ordinary rational zero point. -/
def originBaseIso (k : Type u) [CommRing k] : originPoint k ≅ Spec (CommRingCat.of k) := by
  let e : (Polynomial k ⧸ originIdeal k) ≃+* k :=
    (Ideal.quotEquivOfEq (show originIdeal k = Ideal.span {Polynomial.X - Polynomial.C (0:k)} by
      simp [originIdeal])).trans (Polynomial.quotientSpanXSubCAlgEquiv (0:k)).toRingEquiv
  exact Scheme.Spec.mapIso e.symm.toCommRingCatIso.op

/-- The zero fibre, as an actual base change of the global flat morphism. -/
abbrev globalZeroFiber := pullback (globalTime s I) (originInclusion k)

/-- The affine open charts of the zero fibre are the normal cones of the
original affine charts, with the Rees quotient retaining nilpotents. -/
def zeroFiberChartIso (U : X.affineOpens) :
    (((gluing I).cover.pullback₂ (pullback.fst (globalTime s I) (originInclusion k))).X U) ≅
      Spec (CommRingCat.of (reesAlgebra (I.ideal U) ⧸
        (I.ideal U).map (algebraMap (Γ(X,U.1)) (reesAlgebra (I.ideal U))))) := by
  let _ := (scalarRestriction s U).toAlgebra
  exact pullbackRightPullbackFstIso _ _ _ ≪≫
    pullback.congrHom (chart_globalTime s I U) rfl ≪≫ zeroFiberIso k (I.ideal U)

/-- The actual punctured chart in the global deformation, not the closed fibre
viewed as a reduced scheme. -/
def puncturedChartIso (U : X.affineOpens) :
    (((gluing I).cover.f U ≫ globalTime s I) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k)).toScheme ≅
      Spec (CommRingCat.of (LaurentPolynomial (Γ(X,U.1)))) := by
  let _ := (scalarRestriction s U).toAlgebra
  have h : ((gluing I).cover.f U ≫ globalTime s I) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial k) =
        PrimeSpectrum.basicOpen (parameter (I.ideal U)) := by
    rw [chart_globalTime]
    exact punctured_is_parameter_preimage k (I.ideal U)
  exact (deformationScheme (I.ideal U)).isoOfEq h ≪≫ puncturedSchemeIso (I.ideal U)

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
