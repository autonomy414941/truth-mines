/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.Deformation.GlobalConormalLinear
public import TruthMines.Core.Geometry.EtaleMotives.ModuleSectionPullback
/-! # The affine coordinate homomorphism of the conormal comparison
On every affine where the conormal is framed, the actual scheme morphism
sends pullbacks of ideal sections to their degree-one initial forms. Together
with the structural scalars, these generate the full associated graded
algebra, so the specific coordinate map is surjective. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace SymmetricAlgebra
namespace TruthMines.Core.Geometry.EtaleMotives
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Projectivization Projectivization.Relative
namespace VectorTotalSpace.Universal
variable {X Y : Scheme.{u}} {E : X.Modules} {d : ℕ} (he : HasLocalFrames E d)
variable {f : Y ⟶ X} {g : Y ⟶ total E d he} (hg : g ≫ projection E d he = f)
theorem restrictForm_on (U : FramedAffine E d) (v : sectionModule E d U) (W : Y.Opens) (hW : W ≤ f ⁻¹ᵁ U.val.val) :
    Y.presheaf.map (homOfLE hW).op ((restrictForm he g hg).app U.val.val v) =
    g.appLE (chartDomain E d he U) W
      (show W ≤ g ⁻¹ᵁ chartDomain E d he U from by change W ≤ (g ≫ projection E d he) ⁻¹ᵁ U.val.val; rwa [hg])
      (generatorOn E d he U v) := by
  subst f
  change Y.presheaf.map (homOfLE hW).op (g.app _ ((universalForm E d he).app _ v)) = _
  rw [universalForm_app]
  rfl
end VectorTotalSpace.Universal
namespace NormalDeformation
open VectorTotalSpace.Universal
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)
theorem conormalInitialForm_unit (U : X.affineOpens) (z : Γ(ambientIdealModule I,U.val)) :
    (conormalInitialForm I).app (I.subschemeι ⁻¹ᵁ U.val)
      (pullModuleSection I.subschemeι (ambientIdealModule I) U.val z) = initialComponent I U z := by
  have e := congrArg (fun t ↦ t.app U.val z) (conormalInitialForm_adjoint I)
  rw [Adjunction.homEquiv_unit] at e
  exact e.trans (congrArg (fun t ↦ t z) (ambientInitialForm_app I U))

abbrev centerOpen (U : X.affineOpens) := I.subschemeι ⁻¹ᵁ U.val
theorem centerOpen_affine (U : X.affineOpens) : IsAffineOpen (centerOpen I U) := by
  change IsAffineOpen (I.subschemeι ⁻¹ᵁ U.val)
  rw [← I.opensRange_subschemeCover_map U]
  exact isAffineOpen_opensRange (I.subschemeCover.f U)
abbrev centerAffine (U : X.affineOpens) : I.subscheme.affineOpens := ⟨_,centerOpen_affine I U⟩
abbrev centerFramed (c : ℕ) (U : X.affineOpens) (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c) :
    FramedAffine (conormalModule I) c := ⟨centerAffine I U,_,le_refl _,⟨b⟩⟩
variable (c : ℕ) (h : LocallyRegularSequence I c) (U : X.affineOpens)
abbrev he := locallyFree_conormal I c h
variable (b : OpenVectorFrame (conormalModule I) (centerOpen I U) c)
abbrev frameU := centerFramed I c U b
abbrev bundleProjection := VectorTotalSpace.projection (conormalModule I) c (he I c h)
theorem compare_le : coneVertical I U ≤ regularConeMap I c h ⁻¹ᵁ chartDomain (conormalModule I) c (he I c h) (frameU I c U b) := by
  change (normalConeToCenter I) ⁻¹ᵁ centerOpen I U ≤ (regularConeMap I c h ≫ bundleProjection I c h) ⁻¹ᵁ centerOpen I U
  rw [regularConeMap_over]

/-- The affine homomorphism induced by the specific global cone morphism, not an arbitrary isomorphism of its source and target. -/
abbrev comparisonRing :=
  (chartRead (conormalModule I) c (he I c h) (frameU I c U b)).inv ≫
    (regularConeMap I c h).appLE _ _ (compare_le I c h U b) ≫ (read I U).hom

theorem comparison_on_initial (z : Γ(ambientIdealModule I,U.val)) :
    comparisonRing I c h U b
        (ι _ _ (pullModuleSection I.subschemeι (ambientIdealModule I) U.val z)) =
      normalLinearInitial (I.ideal U) (idealVal I U z) := by
  let v := pullModuleSection I.subschemeι (ambientIdealModule I) U.val z
  have t := restrictForm_on (he I c h) (regularConeMap_over I c h) (frameU I c U b) v (coneVertical I U) (le_refl _)
  have ee : restrictForm (he I c h) (regularConeMap I c h) (regularConeMap_over I c h) = conormalInitialForm I :=
    regularConeMap_form I c h
  rw [ee] at t
  change (globalNormalCone I).presheaf.map (𝟙 _) ((conormalInitialForm I).app (centerOpen I U) v) = _ at t
  rw [(globalNormalCone I).presheaf.map_id] at t
  change (read I U).hom ((regularConeMap I c h).appLE _ _ _ (generatorOn (conormalModule I) c (he I c h) (frameU I c U b) v)) = _
  rw [← t]
  exact (congrArg (fun x ↦ (read I U).hom x) (conormalInitialForm_unit I U z)).trans (read_initial I U z)
theorem comparison_on_scalar (r : Γ(X,U.val)) :
    comparisonRing I c h U b
      (algebraMap Γ(I.subscheme,centerOpen I U) _
        (I.subschemeι.app U.val r)) = algebraMap Γ(X,U.val) (normalRing (I.ideal U)) r := by
  let π := bundleProjection I c h
  let G := regularConeMap I c h
  let W := centerOpen I U
  let D := chartDomain (conormalModule I) c (he I c h) (frameU I c U b)
  have sc := chartRead_scalars (conormalModule I) c (he I c h) (frameU I c U b)
  have gen : (chartRead _ _ (he I c h) (frameU I c U b)).inv (algebraMap Γ(I.subscheme,W) _ (I.subschemeι.app U.val r)) =
        π.app W (I.subschemeι.app U.val r) := by
    apply (ConcreteCategory.bijective_of_isIso (chartRead _ _ (he I c h) (frameU I c U b)).hom).injective
    exact (congrArg (fun t ↦ t (algebraMap Γ(I.subscheme,W) _ (I.subschemeι.app U.val r))) (chartRead _ _ (he I c h) (frameU I c U b)).inv_hom_id).trans
      (congrArg (fun t ↦ t (I.subschemeι.app U.val r)) sc).symm
  change (read I U).hom (G.appLE D (coneVertical I U) _ ((chartRead _ _ _ _).inv _)) = _
  rw [gen]
  let p := π ≫ I.subschemeι
  have hg : G ≫ p = toAmbient I := by rw [←Category.assoc]; exact congrArg (· ≫ I.subschemeι) (regularConeMap_over I c h)
  have hh := Scheme.Hom.appLE_comp_appLE G p U.val D (coneVertical I U) (le_refl _) (compare_le I c h U b)
  have taut {P Q : Scheme.{u}} (u : P ⟶ Q) (V : Q.Opens) :
      u.appLE V (u ⁻¹ᵁ V) (le_refl _) = u.app V := by simp [Scheme.Hom.appLE]
  have lp : p.appLE U.val D (le_refl _) = p.app U.val := taut p U.val
  rw [lp] at hh
  have l (q q' : globalNormalCone I ⟶ X) (e : q = q') (h1 : coneVertical I U ≤ q ⁻¹ᵁ U.val) (h2 : coneVertical I U ≤ q' ⁻¹ᵁ U.val) :
      q.appLE U.val (coneVertical I U) h1 = q'.appLE U.val (coneVertical I U) h2 := by subst q';rfl
  have hh' := hh.trans (l _ _ hg _ (le_refl _))
  have lp2 : (toAmbient I).appLE U.val (coneVertical I U) (le_refl _) = (toAmbient I).app U.val := taut _ _
  rw [lp2] at hh'
  exact (congrArg (fun t ↦ (read I U).hom (t r)) hh').trans (congrArg (fun t ↦ t r) (read_scalars I U))

set_option maxHeartbeats 700000 in
/-- All affine functions on the cone are generated by the scalars and degree-one
images of actual ambient ideal sections, even on a nonreduced base. -/
theorem comparisonRing_surjective : Function.Surjective (comparisonRing I c h U b) := by
  intro z
  obtain ⟨x,rfl⟩ := normalSymmetricPresentation_surjective (I.ideal U) z
  induction x using SymmetricAlgebra.induction with
  | algebraMap a =>
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [(normalSymmetricPresentation (I.ideal U)).commutes]
    exact ⟨_,comparison_on_scalar I c h U b r⟩
  | ι v =>
    obtain ⟨a,rfl⟩ := (I.ideal U).toCotangent_surjective v
    let y : Γ(ambientIdealModule I,U.val) := (idealModuleOnAffine I U).inv a
    have eq : idealVal I U y = a := congrArg (fun (l : ModuleCat.of Γ(X,U.val) (I.ideal U) ⟶ ModuleCat.of Γ(X,U.val) (I.ideal U)) ↦ l a)
      (idealModuleOnAffine I U).inv_hom_id
    refine ⟨_,(comparison_on_initial I c h U b y).trans ?_⟩
    rw [eq,normalSymmetricPresentation_generator,normalLinearInitial_eq]
  | mul x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b',hb⟩ := hy
    exact ⟨a*b',by rw [map_mul,ha,hb,map_mul]⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b',hb⟩ := hy
    exact ⟨a+b',by rw [map_add,ha,hb,map_add]⟩

end NormalDeformation
end
end TruthMines.Core.Geometry.EtaleMotives
