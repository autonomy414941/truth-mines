/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.CartesianFamily

/-! # Deformation to the normal cone of a closed subscheme

We glue the genuine extended Rees algebras on all affine opens.  Compatibility
on intersections uses flat base change for the algebras, not separatedness
or an assumption that arbitrary affine open inclusions are principal. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

def affineRestriction {U V : X.affineOpens} (h : U ≤ V) : Γ(X,V.1) ⟶ Γ(X,U.1) :=
  X.presheaf.map (homOfLE (show U.1 ≤ V.1 from h)).op

def chartMap {U V : X.affineOpens} (h : U ≤ V) : deformationScheme (I.ideal U) ⟶
    deformationScheme (I.ideal V) :=
  morphism (affineRestriction h).hom (I.ideal V) (I.ideal U) (I.map_ideal h).le

set_option maxHeartbeats 600000 in
def chartFunctor : X.directedAffineCover.I₀ ⥤ Scheme.{u} where
  obj U := deformationScheme (I.ideal U)
  map h := chartMap I (leOfHom h)
  map_id U := by
    change chartMap I (le_refl _) = 𝟙 _
    unfold chartMap morphism
    rw [← Spec.map_id]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun z ↦ Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)))
    change (map (affineRestriction (le_refl U)).hom _ _ (I.map_ideal (le_refl U)).le z).val.coeff i = z.val.coeff i
    rw [map_coeff]
    change (X.presheaf.map (𝟙 _)).hom _ = _
    rw [X.presheaf.map_id]; rfl
  map_comp {U V W} h g := by
    change chartMap I _ = chartMap I _ ≫ chartMap I _
    unfold chartMap morphism
    rw [← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun z ↦ Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)))
    let a : U ≤ V := leOfHom h
    let b : V ≤ W := leOfHom g
    change (map (affineRestriction (a.trans b)).hom _ _ (I.map_ideal (a.trans b)).le z).val.coeff i =
      (map (affineRestriction a).hom _ _ (I.map_ideal a).le
        (map (affineRestriction b).hom _ _ (I.map_ideal b).le z)).val.coeff i
    simp only [map_coeff]
    exact congrArg (fun f : Γ(X,W.1) ⟶ Γ(X,U.1) ↦ f.hom (z.val.coeff i))
      (X.presheaf.map_comp (homOfLE (show V.1 ≤ W.1 from leOfHom g)).op
        (homOfLE (show U.1 ≤ V.1 from leOfHom h)).op)

private theorem chart_base_naturality {U V : X.affineOpens} (h : U ≤ V) :
    Spec.map (affineRestriction h) ≫ V.2.isoSpec.inv =
      U.2.isoSpec.inv ≫ X.homOfLE h := by
  rw [← cancel_epi U.2.isoSpec.hom]
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
  change (U.1.toSpecΓ ≫ Spec.map (X.presheaf.map _)) ≫ V.2.isoSpec.inv = _
  rw [Scheme.Opens.toSpecΓ_SpecMap_presheaf_map,Category.assoc,IsAffineOpen.toSpecΓ_isoSpec_inv,Category.comp_id]

theorem chartMap_projection {U V : X.affineOpens} (a : U ≤ V) :
    chartMap I a ≫ (toOriginal (I.ideal V) ≫ V.2.isoSpec.inv) =
      (toOriginal (I.ideal U) ≫ U.2.isoSpec.inv) ≫ X.homOfLE (show U.1 ≤ V.1 from a) := by
  unfold chartMap
  rw [morphism_toOriginal_assoc,Category.assoc]
  exact congrArg (fun f ↦ toOriginal (I.ideal U) ≫ f) (chart_base_naturality a)

def chartProjection : chartFunctor I ⟶ X.directedAffineCover.functorOfLocallyDirected where
  app U := toOriginal (I.ideal U) ≫ U.2.isoSpec.inv
  naturality {U V} h := chartMap_projection I (leOfHom h)

private theorem flat_restriction {U V : X.affineOpens} (h : U ≤ V) :
    (affineRestriction h).hom.Flat := by
  have hh := Scheme.Hom.flat_appLE (𝟙 X) V.property U.property (show U.val ≤ (𝟙 X) ⁻¹ᵁ V.val from h)
  simpa [Scheme.Hom.appLE,affineRestriction] using hh

private theorem affineCartesian_of_eq {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (I : Ideal R) (J : Ideal S)
    (e : I.map (algebraMap R S) = J) :
    IsPullback (toOriginal J) (morphism (algebraMap R S) I J e.le)
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) (toOriginal I) := by
  subst J; exact affineCartesian I

theorem chartProjection_equifibered : (chartProjection I).Equifibered := by
  intro U V h
  let f := (X.presheaf.map (homOfLE (show U.1 ≤ V.1 from leOfHom h)).op).hom
  let _ := f.toAlgebra
  have _ : Module.Flat (Γ(X,V.1)) (Γ(X,U.1)) := flat_restriction (leOfHom h)
  have eqI : (I.ideal V).map f = I.ideal U := I.map_ideal (leOfHom h)
  have H : IsPullback (toOriginal (I.ideal U))
      (morphism f (I.ideal V) (I.ideal U) eqI.le) (Spec.map (CommRingCat.ofHom f))
      (toOriginal (I.ideal V)) := by
    exact affineCartesian_of_eq (I.ideal V) (I.ideal U) eqI
  apply H.flip.of_iso (Iso.refl _) (Iso.refl _) U.2.isoSpec.symm V.2.isoSpec.symm
  · simp; rfl
  · simp; rfl
  · simp; rfl
  · exact chart_base_naturality (leOfHom h)

def gluing : Scheme.Cover.RelativeGluingData X.directedAffineCover where
  functor := chartFunctor I
  natTrans := chartProjection I
  equifibered := chartProjection_equifibered I

/-- The global deformation scheme of a closed subscheme, defined without any
regularity or separation assumption on the ambient scheme. -/
abbrev globalDeformation := (gluing I).glued

def globalToOriginal : globalDeformation I ⟶ X := (gluing I).toBase

/-- Every affine open chart of the ambient scheme pulls the global construction
back to the spectrum of its actual extended Rees algebra. -/
theorem chartIsPullback (U : X.affineOpens) :
    IsPullback (toOriginal (I.ideal U) ≫ U.2.isoSpec.inv)
      ((gluing I).cover.f U) U.val.ι (globalToOriginal I) :=
  (gluing I).isPullback_natTrans_ι_toBase U

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
