module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSiteObjectCohomology
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
public import TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
/-!
# Higher direct images on the small étale site

For an arbitrary scheme morphism and an abelian sheaf, the ordinary
right-derived direct image is the sheafification of the presheaf of
étale cohomology of the base-changed schemes, in all nonnegative
degrees. This is the sheaf-coefficient statement of Stacks Project,
Lemma 59.51.6 (03Q8). The comparison is natural in the coefficient
and the étale object. The local cohomology groups are computed using
the same injective resolution restricted along the actual étale map,
and the geometric stalk is the filtered colimit of the local groups.

The construction uses Mathlib's native representable cohomology
presheaf, actual small étale base change, and native right-derived
functors. No unbounded total right-derived image is asserted here.
-/
@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Limits Opposite Abelian
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleGlobalSupportExt
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleExtensionByZero
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.CategoryTheory.RepresentedRightDerived
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
abbrev EtaleAbelianSheaves (X : Scheme.{u}) := Sheaf X.smallEtaleTopology Ab.{u}

def freeAbelianRepresentable (X : Scheme.{u}) : X.Etale ⥤ EtaleAbelianSheaves X :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙ presheafToSheaf _ _

abbrev etaleSectionsAt {X : Scheme.{u}} (V : X.Etale) : EtaleAbelianSheaves X ⥤ Ab.{u} :=
  (sheafSections X.smallEtaleTopology Ab.{u}).obj (op V)

def freeRepHomEquiv {X : Scheme.{u}} (V : X.Etale) (F : EtaleAbelianSheaves X) :
    ((freeAbelianRepresentable X).obj V ⟶ F) ≃ (etaleSectionsAt V).obj F :=
  (freeAbSheafHomEquiv (yoneda.obj V) F).trans yonedaEquiv

theorem freeRepHomEquiv_natural {X : Scheme.{u}} (V : X.Etale) {F G : EtaleAbelianSheaves X}
    (f : (freeAbelianRepresentable X).obj V ⟶ F) (g : F ⟶ G) :
    freeRepHomEquiv V G (f ≫ g) = (etaleSectionsAt V).map g (freeRepHomEquiv V F f) := by
  simp only [freeRepHomEquiv, Equiv.trans_apply]
  rfl

def freeRepHomAddEquiv {X : Scheme.{u}} (V : X.Etale) (F : EtaleAbelianSheaves X) :
    ((freeAbelianRepresentable X).obj V ⟶ F) ≃+ (etaleSectionsAt V).obj F where
  toEquiv := freeRepHomEquiv V F
  map_add' f g := by
    let P := (freeAbelianRepresentable X).obj V
    let x := freeRepHomEquiv V P (𝟙 P)
    have hf (h : P ⟶ F) : freeRepHomEquiv V F h = (etaleSectionsAt V).map h x := by
      rw [← freeRepHomEquiv_natural, Category.id_comp]
    change freeRepHomEquiv V F (f+g) = freeRepHomEquiv V F f + freeRepHomEquiv V F g
    rw [hf, hf, hf]
    rfl

theorem freeRepHomAddEquiv_natural {X : Scheme.{u}} (V : X.Etale) {F G : EtaleAbelianSheaves X}
    (f : F ⟶ G) (g : (freeAbelianRepresentable X).obj V ⟶ F) :
    freeRepHomAddEquiv V G (g ≫ f) = (etaleSectionsAt V).map f (freeRepHomAddEquiv V F g) :=
  freeRepHomEquiv_natural V g f

theorem freeRepHomAddEquiv_change {X : Scheme.{u}} {U V : X.Etale} (v : U ⟶ V)
    (F : EtaleAbelianSheaves X) (g : (freeAbelianRepresentable X).obj V ⟶ F) :
    freeRepHomAddEquiv U F ((freeAbelianRepresentable X).map v ≫ g) =
      F.obj.map v.op (freeRepHomAddEquiv V F g) := by
  change yonedaEquiv (freeAbSheafHomEquiv (yoneda.obj U) F ((freeAbelianRepresentable X).map v ≫ g)) =
    F.obj.map v.op (yonedaEquiv (freeAbSheafHomEquiv (yoneda.obj V) F g))
  simp only [freeAbSheafHomEquiv, Equiv.trans_apply, freeAbelianRepresentable, Functor.comp_map]
  let m := ((Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj AddCommGrpCat.free).map (yoneda.map v)
  have h₁ := (sheafificationAdjunction X.smallEtaleTopology Ab.{u}).homEquiv_naturality_left m g
  erw [h₁]
  have h₂ := ((AddCommGrpCat.adj : AddCommGrpCat.free ⊣ forget Ab.{u}).whiskerRight X.Etaleᵒᵖ).homEquiv_naturality_left
    (yoneda.map v) ((sheafificationAdjunction X.smallEtaleTopology Ab.{u}).homEquiv _ _ g)
  erw [h₂]
  exact (yonedaEquiv_naturality _ v).symm

variable {X U : Scheme.{u}} (j : U ⟶ X) [Etale j]

def etaleExtensionInverseAdjunction : etaleExtensionByZero j ⊣ etaleInverseImage j Ab.{u} :=
  (etaleExtensionAdjunction j).ofNatIsoRight (etaleInverseRestrictionIso j Ab.{u}).symm

def postTerminalIso : (postcomposeEtale j).obj (terminalEtale U) ≅ Scheme.Etale.mk j :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by simp [postcomposeEtale])

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
open TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
abbrev directImagePresheaf := etaleDirectImage (C := Ab.{u}) f ⋙ sheafToPresheaf Y.smallEtaleTopology Ab.{u}
abbrev presheafEvaluation (V : Y.Etaleᵒᵖ) := (evaluation Y.Etaleᵒᵖ Ab.{u}).obj V
local instance dirAdditive : (etaleDirectImage (C := Ab.{u}) f).Additive := Functor.additive_of_preserves_binary_products _
local instance preDirAdditive : (directImagePresheaf f).Additive := Functor.additive_of_preserves_binary_products _
local instance sectionsAdditive (V : X.Etale) : (etaleSectionsAt V).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance sectionsLeftExact (V : X.Etale) : PreservesFiniteLimits (etaleSectionsAt V) :=
  inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)))

/-- Mathlib's native local cohomology presheaf restricted to actual étale base change. -/
def higherDirectImagePresheaf (n : ℕ) : EtaleAbelianSheaves X ⥤ (Y.Etaleᵒᵖ ⥤ Ab.{u}) :=
  Sheaf.cohomologyPresheafFunctor X.smallEtaleTopology n ⋙ (Functor.whiskeringLeft _ _ _).obj (etaleBase f).op

/-- The evaluation of the derived presheaf-valued image is the actual object cohomology. -/
def higherDirectImageEvaluationIso (V : Y.Etaleᵒᵖ) (n : ℕ) :
    (directImagePresheaf f).rightDerived n ⋙ presheafEvaluation V ≅ (higherDirectImagePresheaf f n) ⋙ presheafEvaluation V :=
  (rightDerivedExactPostcompIso (directImagePresheaf f) (presheafEvaluation V) n).symm ≪≫
    rightDerivedRepresentedIso ((freeAbelianRepresentable X).obj ((etaleBase f).obj V.unop))
      (etaleSectionsAt ((etaleBase f).obj V.unop)) (freeRepHomAddEquiv _)
      (fun g h => freeRepHomAddEquiv_natural _ g h) n


/-- The local comparison commutes with the actual restriction along an étale morphism. -/
theorem higherDirectImageEvaluationIso_change {U V : Y.Etaleᵒᵖ} (v : U ⟶ V) (F : EtaleAbelianSheaves X) (n : ℕ) :
    (((directImagePresheaf f).rightDerived n).obj F).map v ≫ (higherDirectImageEvaluationIso f V n).hom.app F =
      (higherDirectImageEvaluationIso f U n).hom.app F ≫ ((higherDirectImagePresheaf f n).obj F).map v := by
  let β := (evaluation Y.Etaleᵒᵖ Ab.{u}).map v
  let aU := rightDerivedExactPostcompIso (directImagePresheaf f) (presheafEvaluation U) n
  let aV := rightDerivedExactPostcompIso (directImagePresheaf f) (presheafEvaluation V) n
  let P := (freeAbelianRepresentable X).obj ((etaleBase f).obj U.unop)
  let Q := (freeAbelianRepresentable X).obj ((etaleBase f).obj V.unop)
  let α := (freeAbelianRepresentable X).map ((etaleBase f).map v.unop)
  let τ := (sheafSections X.smallEtaleTopology Ab.{u}).map ((etaleBase f).map v.unop).op
  have h := rightDerivedExactPostcompIso_change (directImagePresheaf f) (presheafEvaluation U) (presheafEvaluation V) β F n
  have hβ : β.app (((directImagePresheaf f).rightDerived n).obj F) ≫ aV.inv.app F =
      aU.inv.app F ≫ (τ.rightDerived n).app F := by
    apply (cancel_mono (aV.hom.app F)).1
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Category.assoc]
    change β.app (((directImagePresheaf f).rightDerived n).obj F) =
      aU.inv.app F ≫ ((Functor.whiskerLeft (directImagePresheaf f) β).rightDerived n).app F ≫ aV.hom.app F
    erw [h, Iso.inv_hom_id_app_assoc]
  have h' := rightDerivedRepresented_change P (etaleSectionsAt ((etaleBase f).obj U.unop))
    (freeRepHomAddEquiv _) (fun g h => freeRepHomAddEquiv_natural _ g h) Q
    (etaleSectionsAt ((etaleBase f).obj V.unop)) (freeRepHomAddEquiv _)
    (fun g h => freeRepHomAddEquiv_natural _ g h) α τ
    (fun M g => freeRepHomAddEquiv_change ((etaleBase f).map v.unop) M g) (F := F) n
  change β.app (((directImagePresheaf f).rightDerived n).obj F) ≫ aV.inv.app F ≫
      (rightDerivedRepresentedIso Q (etaleSectionsAt ((etaleBase f).obj V.unop))
        (freeRepHomAddEquiv _) (fun g h => freeRepHomAddEquiv_natural _ g h) n).hom.app F =
    (aU.inv.app F ≫ (rightDerivedRepresentedIso P (etaleSectionsAt ((etaleBase f).obj U.unop))
        (freeRepHomAddEquiv _) (fun g h => freeRepHomAddEquiv_natural _ g h) n).hom.app F) ≫
      ((extFunctor n).map α.op).app F
  erw [← Category.assoc, hβ, Category.assoc, h', Category.assoc]

/-- A natural isomorphism of presheaves, not just a family of isomorphisms of groups. -/
def higherDirectImagePresheafIso (n : ℕ) :
    (directImagePresheaf f).rightDerived n ≅ higherDirectImagePresheaf f n :=
  NatIso.ofComponents (fun F =>
    NatIso.ofComponents (fun V => (higherDirectImageEvaluationIso f V n).app F) (fun v => higherDirectImageEvaluationIso_change f v F n))
    (fun g => by
      apply NatTrans.ext
      funext V
      exact (higherDirectImageEvaluationIso f V n).hom.naturality g)

local instance sheafifyAdditive : (presheafToSheaf Y.smallEtaleTopology Ab.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

def directImagePresheafSheafifyIso : directImagePresheaf f ⋙ presheafToSheaf Y.smallEtaleTopology Ab.{u} ≅ etaleDirectImage (C := Ab.{u}) f :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (asIso (sheafificationAdjunction Y.smallEtaleTopology Ab.{u}).counit) ≪≫
      Functor.rightUnitor _

/-- Stacks 59.51.6 (03Q8), sheaf case: the derived direct image is the associated sheaf of local cohomology. -/
def higherDirectImageIso (n : ℕ) :
    (etaleDirectImage (C := Ab.{u}) f).rightDerived n ≅ higherDirectImagePresheaf f n ⋙ presheafToSheaf Y.smallEtaleTopology Ab.{u} :=
  (rightDerivedMapIso (directImagePresheafSheafifyIso f) n).symm ≪≫
    rightDerivedExactPostcompIso (directImagePresheaf f) (presheafToSheaf Y.smallEtaleTopology Ab.{u}) n ≪≫
      Functor.isoWhiskerRight (higherDirectImagePresheafIso f n) _

/-- The geometric stalk of the higher direct image is the native presheaf fiber (a filtered colimit). -/
def higherDirectImageStalkIso {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) (n : ℕ) :
    (etaleDirectImage (C := Ab.{u}) f).rightDerived n ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      higherDirectImagePresheaf f n ⋙ (Scheme.pointSmallEtale s).presheafFiber :=
  Functor.isoWhiskerRight (higherDirectImageIso f n) _ ≪≫
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Scheme.pointSmallEtale s).presheafToSheafCompSheafFiberIso Ab.{u})

open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport HomologicalComplex
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution

variable {Z U : Scheme.{u}} (j : U ⟶ Z) [Etale j]

local instance restrictionPreservesInjectives :
    (etaleInverseImage j Ab.{u}).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (etaleExtensionInverseAdjunction j)

def etaleRestrictionSectionsIso :
    etaleInverseImage j Ab.{u} ⋙ globalSections U ≅ etaleSectionsAt (Scheme.Etale.mk j) :=
  NatIso.ofComponents (fun F =>
    (globalSections U).mapIso ((etaleInverseRestrictionIso j Ab.{u}).app F) ≪≫
      F.obj.mapIso (postTerminalIso j).op.symm) (fun {F G} g => by
      let R := etaleInverseImage j Ab.{u}
      let Γ := globalSections U
      let e := etaleInverseRestrictionIso j Ab.{u}
      let k := (postTerminalIso j).op.symm.hom
      have h := congrArg (fun a => Γ.map a) (e.hom.naturality g)
      simp only [Functor.map_comp] at h
      change Γ.map (R.map g) ≫ Γ.map (e.hom.app G) ≫ G.obj.map k =
        (Γ.map (e.hom.app F) ≫ F.obj.map k) ≫ g.hom.app (op (Scheme.Etale.mk j))
      erw [reassoc_of% h, Category.assoc]
      exact congrArg (fun a => Γ.map (e.hom.app F) ≫ a) (g.hom.naturality k).symm)

def etaleObjectResolutionSectionsIso {F : EtaleAbelianSheaves Z} (I : InjectiveResolution F) :
    ((etaleSectionsAt (Scheme.Etale.mk j)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex ≅
      resolutionSections (T := terminalEtale U)
        (mapInjectiveResolution (etaleInverseImage j Ab.{u}) I).cocomplex :=
  ((Functor.mapHomologicalComplexCompIso (etaleRestrictionSectionsIso j) (.up ℕ)).app I.cocomplex).symm

/-- Restriction of an actual injective resolution computes the genuine étale cohomology of the object. -/
def etaleObjectResolutionCohomologyIso {F : EtaleAbelianSheaves Z} (I : InjectiveResolution F) (n : ℕ) :
    (((etaleSectionsAt (Scheme.Etale.mk j)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology n ≅
      AddCommGrpCat.of (etaleH U ((etaleInverseImage j Ab.{u}).obj F) n) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (etaleObjectResolutionSectionsIso j I) ≪≫
    injectiveResolutionSectionsHIso (mapInjectiveResolution (etaleInverseImage j Ab.{u}) I)
      (isTerminalEtale U) n

/-- The right-derived sections on an étale object are the ordinary cohomology of the actual inverse-image sheaf. -/
def derivedEtaleSectionsIso (n : ℕ) :
    (etaleSectionsAt (Scheme.Etale.mk j)).rightDerived n ≅
      etaleInverseImage j Ab.{u} ⋙ Sheaf.functorH U.smallEtaleTopology n :=
  NatIso.ofComponents (fun F => (injectiveResolution F).isoRightDerivedObj (etaleSectionsAt (Scheme.Etale.mk j)) n ≪≫
    etaleObjectResolutionCohomologyIso j (injectiveResolution F) n) (fun {F G} g => by
    let I := injectiveResolution F
    let J := injectiveResolution G
    let φ := InjectiveResolution.desc g J I
    let R := etaleInverseImage j Ab.{u}
    let S := etaleSectionsAt (Scheme.Etale.mk j)
    let Γ := globalSections U
    let I' := mapInjectiveResolution R I
    let J' := mapInjectiveResolution R J
    let ψ := (R.mapHomologicalComplex (.up ℕ)).map φ
    let H := HomologicalComplex.homologyFunctor Ab.{u} (.up ℕ) n
    have hφ := InjectiveResolution.desc_commutes g J I
    have h₀ : I.ι.f 0 ≫ φ.f 0 = g ≫ J.ι.f 0 := by
      simpa only [CochainComplex.single₀_map_f_zero] using InjectiveResolution.desc_commutes_zero g J I
    have h₁ := InjectiveResolution.isoRightDerivedObj_hom_naturality g I J φ h₀ S n
    have h₂ : (S.mapHomologicalComplex (.up ℕ)).map φ ≫ (etaleObjectResolutionSectionsIso j J).hom =
        (etaleObjectResolutionSectionsIso j I).hom ≫ (Γ.mapHomologicalComplex (.up ℕ)).map ψ :=
      (Functor.mapHomologicalComplexCompIso (etaleRestrictionSectionsIso j) (.up ℕ)).inv.naturality φ
    have hh₂ := congrArg (fun a => H.map a) h₂
    simp only [Functor.map_comp] at hh₂
    have h₃ := injectiveResolutionSectionsHIso_natural I' J' (isTerminalEtale U) (R.map g) ψ
      (mapInjectiveResolution_commutes_zero R I J g φ hφ) n
    change (S.rightDerived n).map g ≫
      (J.isoRightDerivedObj S n ≪≫ H.mapIso (etaleObjectResolutionSectionsIso j J) ≪≫
        injectiveResolutionSectionsHIso J' (isTerminalEtale U) n).hom =
      (I.isoRightDerivedObj S n ≪≫ H.mapIso (etaleObjectResolutionSectionsIso j I) ≪≫
        injectiveResolutionSectionsHIso I' (isTerminalEtale U) n).hom ≫
        (Sheaf.functorH U.smallEtaleTopology n).map (R.map g)
    simp only [Iso.trans_hom]
    erw [reassoc_of% h₁, reassoc_of% hh₂]
    erw [Functor.map_comp]
    simp only [Category.assoc]
    exact congrArg (fun a => (I.isoRightDerivedObj S n).hom ≫ H.map (etaleObjectResolutionSectionsIso j I).hom ≫ a) h₃)


/-- Mathlib's native representable cohomology equals ordinary étale cohomology on the represented scheme. -/
def etaleObjectCohomologyIso (n : ℕ) :
    extFunctorObj ((freeAbelianRepresentable Z).obj (Scheme.Etale.mk j)) n ≅
      etaleInverseImage j Ab.{u} ⋙ Sheaf.functorH U.smallEtaleTopology n :=
  (rightDerivedRepresentedIso _ (etaleSectionsAt (Scheme.Etale.mk j))
    (freeRepHomAddEquiv _) (fun g h => freeRepHomAddEquiv_natural _ g h) n).symm ≪≫
      derivedEtaleSectionsIso j n

/-- The value on V is genuine cohomology on the fiber product with V, with the actual restricted coefficients. -/
def higherDirectImageLocalCohomNatIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Etale) (n : ℕ) :
    higherDirectImagePresheaf f n ⋙ presheafEvaluation (op V) ≅
      etaleInverseImage ((etaleBase f).obj V).hom Ab.{u} ⋙
        Sheaf.functorH ((etaleBase f).obj V).left.smallEtaleTopology n := by
  let W := (etaleBase f).obj V
  let : Etale W.hom := W.prop
  exact etaleObjectCohomologyIso W.hom n

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHigherDirectImage
