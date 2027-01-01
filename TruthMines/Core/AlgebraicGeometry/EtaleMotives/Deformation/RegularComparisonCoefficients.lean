/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeCoordinateMap
public import TruthMines.Core.Algebra.PolynomialCoordinates
public import Mathlib.Algebra.MvPolynomial.Equiv
/-! # The canonical degree-one comparison on a regular chart
The actual ring map is surjective and respects the coefficient ring of the centre.
Regular coordinates on both sides identify it with a surjective substitution on
a finite-variable polynomial algebra; the choice of frame is not presumed to
send one preselected polynomial generator to another. -/
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace SymmetricAlgebra
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (localBasis)
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open VectorTotalSpace.Universal Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c) (U : X.affineOpens)
local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)
variable (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c)
abbrev baseRead := affineChartReadIso (I.subschemeCover.f U) (centerOpen I U) (I.opensRange_subschemeCover_map U)

theorem baseRead_ambient (r : Γ(X,U.val)) :
    (baseRead I U).hom (I.subschemeι.app U.val r) = Ideal.Quotient.mk (I.ideal U) r := by
  have w : I.subschemeCover.f U ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.property.fromSpec :=
    I.subschemeCover_map_subschemeι U
  have eq := affineChartRead_over I.subschemeι (I.subschemeCover.f U) U.property.fromSpec U.val
    (I.opensRange_subschemeCover_map U) U.property.opensRange_fromSpec _ w
  rw [affineChartRead_fromSpec,Category.id_comp] at eq
  exact congrArg (fun t ↦ t r) eq

theorem comparison_commutes_base (r : Γ(I.subscheme,centerOpen I U)) :
    comparisonRing I c h U b (algebraMap _ _ r) =
      normalOverCenter (I.ideal U) ((baseRead I U).hom r) := by
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective ((baseRead I U).hom r)
  have hr : I.subschemeι.app U.val x = r :=
    (ConcreteCategory.bijective_of_isIso (baseRead I U).hom).injective ((baseRead_ambient I U x).trans hx)
  rw [← hr,baseRead_ambient]
  exact comparison_on_scalar I c h U b x

abbrev centerRingEquiv := (baseRead I U).commRingCatIsoToRingEquiv
abbrev algSource := SymmetricAlgebra Γ(I.subscheme,centerOpen I U) Γ(conormalModule I,centerOpen I U)
abbrev polySource := MvPolynomial (Fin c) (Γ(X,U.val) ⧸ I.ideal U)
def sourcePolynomial : polySource I c U ≃+* algSource I U :=
  (MvPolynomial.mapEquiv (Fin c) (centerRingEquiv I U).symm).trans
   (equivMvPolynomial ((localBasis (conormalModule I) c (U:=frameU I c U b) (le_refl _)).reindex Equiv.ulift)).symm.toRingEquiv

theorem sourcePolynomial_C (r : Γ(X,U.val) ⧸ I.ideal U) :
    sourcePolynomial I c U b (MvPolynomial.C r) =
      algebraMap _ _ ((centerRingEquiv I U).symm r) := by
  change (equivMvPolynomial _).symm (MvPolynomial.map _ (MvPolynomial.C r)) = _
  rw [MvPolynomial.map_C]
  exact (equivMvPolynomial _).symm.commutes _

/-- On a chart with a regular generating sequence, the map of the two concrete
rings of functions is invertible. Abstract isomorphisms of those two rings
alone would not identify the canonical geometric map. -/
theorem comparisonRing_bijective (coords : NormalCoordinates (I.ideal U) c) :
    Function.Bijective (comparisonRing I c h U b) := by
  let P := polySource I c U
  let j := sourcePolynomial I c U b
  let q := comparisonRing I c h U b
  let e := coords.equiv
  let t : P →+* P := e.symm.toRingHom.comp (q.hom.comp j.toRingHom)
  let L : P →ₐ[Γ(X,U.val) ⧸ I.ideal U] P :=
    { t with
      commutes' := fun r ↦ by
        apply e.injective
        change (e (e.symm (q (j (MvPolynomial.C r))))) = e (MvPolynomial.C r)
        rw [RingEquiv.apply_symm_apply,sourcePolynomial_C,comparison_commutes_base,coords.map_C]
        exact congrArg (normalOverCenter _) ((centerRingEquiv I U).apply_symm_apply r) }
  have s : Function.Surjective L := e.symm.surjective.comp ((comparisonRing_surjective I c h U b).comp j.surjective)
  have i := TruthMines.Core.Algebra.PolynomialCoordinates.polynomial_end_injective L s
  refine ⟨?_,comparisonRing_surjective I c h U b⟩
  intro x y eq
  obtain ⟨u,rfl⟩ := j.surjective x
  obtain ⟨v,rfl⟩ := j.surjective y
  exact congrArg j (i (congrArg e.symm eq))
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
