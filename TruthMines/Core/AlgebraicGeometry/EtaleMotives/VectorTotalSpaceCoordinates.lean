/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpaceLift
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BasisModuleHom
/-! # Coordinates and the universal linear form on an abelian cone
The sections on the inverse image of a framed affine open are identified with
the actual symmetric algebra. Its degree-one functions glue, independently
of the frame, to a morphism from the given sheaf to the direct image of the
structure sheaf of its total space. -/

open CategoryTheory Opposite _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionRing sectionModule chartGraded chart_generator res)
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    (U : X.Opens) (hj : j.opensRange = U)
include hj in
theorem preimChart : (⊤ : (Spec R).Opens) ≤ j ⁻¹ᵁ U := by
  intro x _
  have : j x ∈ j.opensRange := ⟨x,rfl⟩
  exact hj ▸ this
abbrev affineChartRead := j.appLE U ⊤ (preimChart j U hj) ≫ (Scheme.ΓSpecIso R).hom

private theorem topLE_isIso : IsIso (j.appLE U ⊤ (preimChart j U hj)) := by
  have E : j ''ᵁ (⊤ : (Spec R).Opens) = U := j.image_top_eq_opensRange.trans hj
  suffices ∀ (V : X.Opens) (e : j ''ᵁ (⊤ : (Spec R).Opens) = V) (hle : ⊤ ≤ j ⁻¹ᵁ V), IsIso (j.appLE V ⊤ hle) by
    exact this U E (preimChart j U hj)
  intro V e hle
  subst V
  rw [← Scheme.Hom.appIso_hom']
  infer_instance

instance affineChartRead_isIso : IsIso (affineChartRead j U hj) := by
  have := topLE_isIso j U hj
  unfold affineChartRead
  infer_instance

def affineChartReadIso := asIso (affineChartRead j U hj)

theorem affineChartRead_restrict {S : CommRingCat.{u}} (i : Spec S ⟶ X) [IsOpenImmersion i]
    {V : X.Opens} (hi : i.opensRange = V) (h : V ≤ U) (φ : R ⟶ S)
    (c : Spec.map φ ≫ j = i) :
    X.presheaf.map (homOfLE h).op ≫ affineChartRead i V hi =
      affineChartRead j U hj ≫ φ := by
  subst i
  unfold affineChartRead
  rw [←Category.assoc,Scheme.Hom.map_appLE,Category.assoc,←Scheme.ΓSpecIso_naturality,
    ←Category.assoc]
  apply congrArg (· ≫ (Scheme.ΓSpecIso S).hom)
  have z := Scheme.Hom.appLE_comp_appLE (Spec.map φ) j U ⊤ ⊤ (preimChart j U hj)
    (show (⊤ : (Spec S).Opens) ≤ (Spec.map φ) ⁻¹ᵁ (⊤ : (Spec R).Opens) by simp)
  exact z.symm
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
open CategoryTheory Opposite _root_.AlgebraicGeometry SymmetricAlgebra
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
private theorem appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (e : f = g)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (k : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V h = g.appLE U V k := by subst g; rfl

theorem affineChartRead_overLE {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
    (p : Y ⟶ X) (i : Spec S ⟶ Y) [IsOpenImmersion i] (j : Spec R ⟶ X) [IsOpenImmersion j]
    (U : X.Opens) (V : Y.Opens) (h : V ≤ p ⁻¹ᵁ U)
    (hi : i.opensRange = V) (hj : j.opensRange = U) (φ : R ⟶ S)
    (e : i ≫ p = Spec.map φ ≫ j) :
    p.appLE U V h ≫ affineChartRead i V hi = affineChartRead j U hj ≫ φ := by
  unfold affineChartRead
  rw [Category.assoc,←Scheme.ΓSpecIso_naturality,←Category.assoc,←Category.assoc]
  apply congrArg (· ≫ (Scheme.ΓSpecIso S).hom)
  have left := Scheme.Hom.appLE_comp_appLE i p U V ⊤ h (preimChart i _ hi)
  have right := Scheme.Hom.appLE_comp_appLE (Spec.map φ) j U ⊤ ⊤ (preimChart j U hj)
    (show (⊤ : (Spec S).Opens) ≤ (Spec.map φ) ⁻¹ᵁ (⊤ : (Spec R).Opens) by simp)
  exact left.trans ((appLE_congr e U ⊤ _ _).trans right.symm)

theorem affineChartRead_over {X Y : Scheme.{u}} {R S : CommRingCat.{u}}
    (p : Y ⟶ X) (i : Spec S ⟶ Y) [IsOpenImmersion i] (j : Spec R ⟶ X) [IsOpenImmersion j]
    (U : X.Opens) (hi : i.opensRange = p ⁻¹ᵁ U) (hj : j.opensRange = U) (φ : R ⟶ S)
    (e : i ≫ p = Spec.map φ ≫ j) :
    p.app U ≫ affineChartRead i (p ⁻¹ᵁ U) hi = affineChartRead j U hj ≫ φ := by
  have eq := affineChartRead_overLE p i j U _ (le_refl _) hi hj φ e
  have l0 : p.appLE U (p ⁻¹ᵁ U) (le_refl _) = p.app U := by simp [Scheme.Hom.appLE]
  rwa [l0] at eq

theorem affineChartRead_fromSpec {X : Scheme.{u}} (U : X.Opens) (h : IsAffineOpen U) :
    affineChartRead h.fromSpec U h.opensRange_fromSpec = 𝟙 _ := by
  unfold affineChartRead Scheme.Hom.appLE
  rw [h.fromSpec_app_self]
  simp only [Category.assoc,←Functor.map_comp_assoc]
  simp

namespace VectorTotalSpace.Universal
open Projectivization
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
abbrev chartIn (U : FramedAffine E d) := (VectorTotalSpace.gluing E d he).cover.f U
abbrev chartDomain (U : FramedAffine E d) := VectorTotalSpace.projection E d he ⁻¹ᵁ U.val.val
theorem chartRange (U : FramedAffine E d) :
    (chartIn E d he U).opensRange = chartDomain E d he U :=
  ((VectorTotalSpace.gluing E d he).toBase_preimage_eq_opensRange_ι U).symm.trans
    (congrArg (fun W : X.Opens ↦ VectorTotalSpace.projection E d he ⁻¹ᵁ W) (Scheme.Opens.opensRange_ι U.val.val))
abbrev chartRead (U : FramedAffine E d) := affineChartReadIso (chartIn E d he U) _ (chartRange E d he U)
theorem chartRead_scalars (U : FramedAffine E d) :
    (VectorTotalSpace.projection E d he).app U.val.val ≫ (chartRead E d he U).hom =
      CommRingCat.ofHom (algebraMap (sectionRing E d U) (SymmetricAlgebra _ (sectionModule E d U))) := by
  let p := VectorTotalSpace.projection E d he
  have eq : chartIn E d he U ≫ p = VectorTotalSpace.affineProjection (R := sectionRing E d U)
      (M := sectionModule E d U) ≫ U.val.property.fromSpec :=
    (VectorTotalSpace.affineChart_isPullback E d he U).w.symm.trans (Category.assoc _ _ _)
  exact (affineChartRead_over p _ _ U.val.val (chartRange E d he U) U.val.property.opensRange_fromSpec _
      eq).trans (by rw [affineChartRead_fromSpec,Category.id_comp])
theorem chartRead_restrict {U V : FramedAffine E d} (h : V ≤ U) :
    (VectorTotalSpace.total E d he).presheaf.map (homOfLE (show chartDomain E d he V ≤ chartDomain E d he U from
      (TopologicalSpace.Opens.map (VectorTotalSpace.projection E d he).base).monotone h)).op ≫ (chartRead E d he V).hom =
      (chartRead E d he U).hom ≫ CommRingCat.ofHom (chartGraded E d h).toRingHom :=
  affineChartRead_restrict _ _ (chartRange E d he U) _ (chartRange E d he V) _ _
    ((VectorTotalSpace.gluing E d he).cover.trans_map (show V ⟶ U from homOfLE h))
end VectorTotalSpace.Universal
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives


namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SymmetricAlgebra
open Projectivization
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)

def generatorOn (U : FramedAffine E d) :
    sectionModule E d U ⟶ AddCommGrpCat.of Γ(VectorTotalSpace.total E d he,chartDomain E d he U) :=
  AddCommGrpCat.ofHom ((chartRead E d he U).inv.hom.toAddMonoidHom.comp
    (ι (sectionRing E d U) (sectionModule E d U)).toAddMonoidHom)

theorem chartRead_generator (U : FramedAffine E d) (v : sectionModule E d U) :
    (chartRead E d he U).hom (generatorOn E d he U v) = ι _ _ v := by
  exact congrArg (fun (a : _ ⟶ CommRingCat.of (SymmetricAlgebra (sectionRing E d U) (sectionModule E d U))) ↦
    a (ι _ _ v)) (chartRead E d he U).inv_hom_id

theorem generatorOn_smul (U : FramedAffine E d) (r : sectionRing E d U) (v : sectionModule E d U) :
    generatorOn E d he U (r • v) = (VectorTotalSpace.projection E d he).app U.val.val r * generatorOn E d he U v := by
  apply (ConcreteCategory.bijective_of_isIso (chartRead E d he U).hom).injective
  rw [chartRead_generator,map_mul,chartRead_generator]
  have sc := congrArg (fun (φ : _ ⟶ CommRingCat.of (SymmetricAlgebra (sectionRing E d U) (sectionModule E d U))) ↦ φ r) (chartRead_scalars E d he U)
  change (chartRead E d he U).hom ((VectorTotalSpace.projection E d he).app U.val.val r) = algebraMap _ _ r at sc
  rw [sc,map_smul,Algebra.smul_def]

theorem generatorOn_restrict {U V : FramedAffine E d} (h : V ≤ U) (v : sectionModule E d U) :
    (VectorTotalSpace.total E d he).presheaf.map ((Opens.map (VectorTotalSpace.projection E d he).base).map
      (homOfLE (show V.val.val ≤ U.val.val from h))).op (generatorOn E d he U v) =
      generatorOn E d he V (res E d h v) := by
  apply (ConcreteCategory.bijective_of_isIso (chartRead E d he V).hom).injective
  rw [chartRead_generator]
  have eq := congrArg (fun (φ : _ ⟶ CommRingCat.of (SymmetricAlgebra (sectionRing E d V) (sectionModule E d V))) ↦
    φ (generatorOn E d he U v)) (chartRead_restrict E d he h)
  exact eq.trans ((congrArg (fun x ↦ (chartGraded E d h) x) (chartRead_generator E d he U v)).trans
    (chart_generator E d h v))

abbrev frameOpen (U : FramedAffine E d) : X.Opens := U.val.val
def coordinateTransformation :
    (inducedFunctor (frameOpen E d)).op ⋙ E.presheaf ⟶
    (inducedFunctor (frameOpen E d)).op ⋙ (directStructure (VectorTotalSpace.projection E d he)).presheaf where
  app U := generatorOn E d he U.unop
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro v
    exact (generatorOn_restrict E d he (U := U.unop) (V := V.unop) (leOfHom f.unop.hom) v).symm

/-- The tautological linear form of the relative spectrum, as an adjoint on the base. -/
def universalForm : E ⟶ directStructure (VectorTotalSpace.projection E d he) :=
  ChartDescent.moduleMapOfBasis (frameOpen E d) (isBasis_framedAffines E d he) E _
    (coordinateTransformation E d he) (generatorOn_smul E d he)

theorem universalForm_app (U : FramedAffine E d) :
    (universalForm E d he).app U.val.val = generatorOn E d he U :=
  ChartDescent.moduleMapOfBasis_app (frameOpen E d) (isBasis_framedAffines E d he) E _
    (coordinateTransformation E d he) (generatorOn_smul E d he) U
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
