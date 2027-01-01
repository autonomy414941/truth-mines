/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceUniversal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularConormalBundle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RegularNormalGeometry
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.NormalInitialNaturality
/-! # The global degree-one morphism of the normal cone
The maps from the ideal to the degree-one part of its associated graded
commute with restrictions and the scalar action. Via the actual pullback of
the ideal module they produce the canonical conormal linear form. For a
regular immersion this gives a morphism to its genuine normal vector bundle. -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.SchemeModuleSections VectorTotalSpace.Universal
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local instance : Quiver.IsThin (gluing I).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)
abbrev toAmbient := normalConeToCenter I ≫ I.subschemeι
abbrev coneVertical (U : X.affineOpens) := toAmbient I ⁻¹ᵁ U.val
abbrev coneIn (U : X.affineOpens) := (coneGluing I).cover.f U
theorem coneRange (U : X.affineOpens) : (coneIn I U).opensRange = coneVertical I U := by
  have h1 := ((coneGluing I).toBase_preimage_eq_opensRange_ι (show (gluing I).cover.I₀ from U)).symm
  have h2 := ((gluing I).toBase_preimage_eq_opensRange_ι U).symm
  change (coneIn I U).opensRange = globalConeInclusion I ⁻¹ᵁ ((gluing I).cover.f U).opensRange at h1
  change ((gluing I).cover.f U).opensRange = globalToOriginal I ⁻¹ᵁ U.val.ι.opensRange at h2
  rw [Scheme.Opens.opensRange_ι] at h2
  rw [h1,h2,←Scheme.Hom.comp_preimage,←normalConeToCenter_ambient]
abbrev read (U : X.affineOpens) := affineChartReadIso (coneIn I U) _ (coneRange I U)

theorem read_scalars (U : X.affineOpens) :
    (toAmbient I).app U.val ≫ (read I U).hom =
      CommRingCat.ofHom (algebraMap Γ(X,U.val) (normalRing (I.ideal U))) := by
  have eq : coneIn I U ≫ toAmbient I =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X,U.val) (normalRing (I.ideal U)))) ≫ U.property.fromSpec := by
    rw [show coneIn I U ≫ toAmbient I = coneChartCenter I U ≫ I.subschemeι from chart_normalConeToCenter_assoc I U _]
    rw [coneChartCenter,Category.assoc,I.subschemeCover_map_subschemeι,Scheme.IdealSheafData.glueDataObjι,
      ←Category.assoc,←Category.assoc,←Spec.map_comp]
    rfl
  exact (affineChartRead_over (toAmbient I) _ _ U.val (coneRange I U) U.property.opensRange_fromSpec _
    eq).trans (by rw [affineChartRead_fromSpec,Category.id_comp])

theorem read_restrict {U V : X.affineOpens} (h : V ≤ U) :
    (globalNormalCone I).presheaf.map (homOfLE (show coneVertical I V ≤ coneVertical I U from
      (Opens.map (toAmbient I).base).monotone h)).op ≫ (read I V).hom =
      (read I U).hom ≫ CommRingCat.ofHom (normalMap (affineRestriction h).hom (I.ideal U) (I.ideal V) (I.map_ideal h).le) :=
  affineChartRead_restrict _ _ (coneRange I U) _ (coneRange I V) _ _
    ((coneGluing I).cover.trans_map (show V ⟶ U from homOfLE h))

abbrev idealVal (U : X.affineOpens) (z : Γ(ambientIdealModule I,U.val)) : I.ideal U :=
  (idealModuleOnAffine I U).hom z

theorem idealVal_restrict {U V : X.affineOpens} (h : V ≤ U) (z : Γ(ambientIdealModule I,U.val)) :
    ((idealVal I V ((ambientIdealModule I).presheaf.map (homOfLE (show V.val ≤ U.val from h)).op z)).val : Γ(X,V.val)) =
      affineRestriction h (idealVal I U z).val := by
  have v := congrArg (fun l ↦ l ((ambientIdealModule I).presheaf.map (homOfLE (show V.val ≤ U.val from h)).op z))
    (idealModuleOnAffine_ι I V)
  have u := congrArg (fun l ↦ l z) (idealModuleOnAffine_ι I U)
  change (idealVal I V _).val = (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).val.app (op V.val) _ at v
  change (idealVal I U z).val = (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).val.app (op U.val) z at u
  rw [v,u]
  exact PresheafOfModules.naturality_apply (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)).val (homOfLE (show V.val ≤ U.val from h)).op z

def initialComponent (U : X.affineOpens) :
    Γ(ambientIdealModule I,U.val) ⟶ AddCommGrpCat.of Γ(globalNormalCone I,coneVertical I U) :=
  AddCommGrpCat.ofHom ((read I U).inv.hom.toAddMonoidHom.comp ((normalLinearInitial (I.ideal U)).toAddMonoidHom.comp
    (idealModuleOnAffine I U).hom.hom.toAddMonoidHom))

theorem read_initial (U : X.affineOpens) (z : Γ(ambientIdealModule I,U.val)) :
    (read I U).hom (initialComponent I U z) = normalLinearInitial (I.ideal U) (idealVal I U z) :=
  congrArg (fun (a : _ ⟶ CommRingCat.of (normalRing (I.ideal U))) ↦ a (normalLinearInitial (I.ideal U) (idealVal I U z))) (read I U).inv_hom_id

theorem initial_smul (U : X.affineOpens) (r : Γ(X,U.val)) (z : Γ(ambientIdealModule I,U.val)) :
    initialComponent I U (r • z) = (toAmbient I).app U.val r * initialComponent I U z := by
  apply (ConcreteCategory.bijective_of_isIso (read I U).hom).injective
  rw [map_mul,read_initial,read_initial]
  have sc := congrArg (fun (l : _ ⟶ CommRingCat.of (normalRing (I.ideal U))) ↦ l r) (read_scalars I U)
  change (read I U).hom ((toAmbient I).app U.val r) = algebraMap _ _ r at sc
  rw [sc,show idealVal I U (r • z) = r • idealVal I U z from (idealModuleOnAffine I U).hom.hom.map_smul r z,map_smul]
  exact Algebra.smul_def r (normalLinearInitial (I.ideal U) (idealVal I U z))

theorem initial_restrict {U V : X.affineOpens} (h : V ≤ U) (z : Γ(ambientIdealModule I,U.val)) :
    (globalNormalCone I).presheaf.map ((Opens.map (toAmbient I).base).map (homOfLE (show V.val ≤ U.val from h))).op
      (initialComponent I U z) = initialComponent I V ((ambientIdealModule I).presheaf.map (homOfLE (show V.val ≤ U.val from h)).op z) := by
  apply (ConcreteCategory.bijective_of_isIso (read I V).hom).injective
  rw [read_initial]
  have eq := congrArg (fun (φ : _ ⟶ CommRingCat.of (normalRing (I.ideal V))) ↦ φ (initialComponent I U z)) (read_restrict I h)
  refine eq.trans ((congrArg (normalMap (affineRestriction h).hom (I.ideal U) (I.ideal V) (I.map_ideal h).le) (read_initial I U z)).trans ?_)
  rw [normalLinearInitial_eq,normalLinearInitial_eq,normalMap_monomial]
  congr 1
  exact Subtype.ext (idealVal_restrict I h z).symm

abbrev affOpen (U : X.affineOpens) : X.Opens := U.val
def initialTransformation :
    (inducedFunctor (affOpen (X := X))).op ⋙ (ambientIdealModule I).presheaf ⟶
    (inducedFunctor (affOpen (X := X))).op ⋙ (directStructure (toAmbient I)).presheaf where
  app U := initialComponent I U.unop
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro v
    exact (initial_restrict I (U := U.unop) (V := V.unop) (leOfHom f.unop.hom) v).symm

def ambientInitialForm : ambientIdealModule I ⟶ directStructure (toAmbient I) :=
  ChartDescent.moduleMapOfBasis affOpen (by simpa [affOpen] using X.isBasis_affineOpens)
    _ _ (initialTransformation I) (initial_smul I)

theorem ambientInitialForm_app (U : X.affineOpens) :
    (ambientInitialForm I).app U.val = initialComponent I U :=
  ChartDescent.moduleMapOfBasis_app affOpen (by simpa [affOpen] using X.isBasis_affineOpens)
    _ _ (initialTransformation I) (initial_smul I) U

/-- The conormal sheaf maps into functions of degree one on the embedded normal cone. -/
def conormalInitialForm : conormalModule I ⟶ directStructure (normalConeToCenter I) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).homEquiv _ _).symm
    (ambientInitialForm I ≫ (Scheme.Modules.pushforwardComp (normalConeToCenter I) I.subschemeι).inv.app _)
theorem conormalInitialForm_adjoint :
    (Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).homEquiv _ _ (conormalInitialForm I) =
    ambientInitialForm I ≫ (Scheme.Modules.pushforwardComp (normalConeToCenter I) I.subschemeι).inv.app _ :=
  Equiv.apply_symm_apply _ _

/-- From the normal cone to the normal vector bundle V(I/I²), over the actual centre. -/
def regularConeMap (c : ℕ) (h : LocallyRegularSequence I c) :
    globalNormalCone I ⟶ VectorTotalSpace.total (conormalModule I) c (locallyFree_conormal I c h) :=
  VectorTotalSpace.Universal.lift (conormalInitialForm I) (locallyFree_conormal I c h)

@[reassoc] theorem regularConeMap_over (c : ℕ) (h : LocallyRegularSequence I c) :
    regularConeMap I c h ≫ VectorTotalSpace.projection (conormalModule I) c (locallyFree_conormal I c h) =
      normalConeToCenter I :=
  VectorTotalSpace.Universal.lift_over _ _

theorem regularConeMap_form (c : ℕ) (h : LocallyRegularSequence I c) :
    VectorTotalSpace.Universal.homOverEquiv (locallyFree_conormal I c h)
      ⟨regularConeMap I c h,regularConeMap_over I c h⟩ = conormalInitialForm I :=
  (VectorTotalSpace.Universal.homOverEquiv _).apply_symm_apply _

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
