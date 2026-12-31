module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.JetGradedNaturality
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexSchemeCharacteristic
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexAugmentationNaturality
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ExteriorRowExact
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricFirstPrincipalSequence
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Derived Jet Atiyah

The short exact principal-parts sequence of an arbitrary unbounded coefficient complex defines its Atiyah class. Naturality descends it to the ordinary derived category. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory _root_.AlgebraicGeometry GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

section UnboundedJetClass
section General
variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}

abbrev totalShortRows (K : HomologicalComplex (ShortComplex C) c) :
    ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (((ShortComplex.π₁Toπ₂ (C := C)).mapHomologicalComplex c).app K)
    (((ShortComplex.π₂Toπ₃ (C := C)).mapHomologicalComplex c).app K) (by
      ext n; exact (K.X n).zero)

theorem totalShortRows_shortExact (K : HomologicalComplex (ShortComplex C) c)
    (hK : ∀ n, (K.X n).ShortExact) : (totalShortRows K).ShortExact :=
  shortExact_of_degreewise_shortExact _ (fun n => hK n)

end General
variable {X S : Scheme.{u}} (f : X ⟶ S)

abbrev complexJetSequence (M : CochainComplex X.Modules ℤ) :=
  (totalShortRows (((standardJetsFunctor f).mapHomologicalComplex upZ).obj
    (complexChartCoefficient M))).map ((ordinaryModuleSheafification X).mapHomologicalComplex upZ)

theorem complexJetSequence_shortExact (M : CochainComplex X.Modules ℤ) :
    (complexJetSequence f M).ShortExact := by
  let J := ((standardJetsFunctor f).mapHomologicalComplex upZ).obj (complexChartCoefficient M)
  have h : (totalShortRows J).ShortExact :=
    totalShortRows_shortExact J (fun n => standardJets_shortExact f _)
  exact h.map_of_exact _

/-- Boundary of the actual short exact principal-parts sequence, with
the source the original object of the ordinary derived category. -/
def sheafComplexAtiyah (M : CochainComplex X.Modules ℤ) :
    Q.obj M ⟶ (Q.obj (complexJetSequence f M).X₁)⟦(1 : ℤ)⟧ :=
  Q.map (complexChartCounit M).inv ≫ triangleOfSESδ (complexJetSequence_shortExact f M)
end UnboundedJetClass

section ComplexJetNaturality
def totalShortRowsMap {C : Type*} [Category* C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ShortComplex C) c} (t : K ⟶ L) : totalShortRows K ⟶ totalShortRows L :=
  ShortComplex.homMk ((ShortComplex.π₁.mapHomologicalComplex c).map t)
    ((ShortComplex.π₂.mapHomologicalComplex c).map t) ((ShortComplex.π₃.mapHomologicalComplex c).map t)
    ((ShortComplex.π₁Toπ₂.mapHomologicalComplex c).naturality t)
    ((ShortComplex.π₂Toπ₃.mapHomologicalComplex c).naturality t)

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable {M N : CochainComplex X.Modules ℤ} (g : M ⟶ N)

def complexJetMap : complexJetSequence f M ⟶ complexJetSequence f N :=
  ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).mapShortComplex.map
    (totalShortRowsMap (((standardJetsFunctor f).mapHomologicalComplex upZ).map
      (((ordinaryChartSections X).mapHomologicalComplex upZ).map g)))

theorem sheafComplexAtiyah_naturality :
    sheafComplexAtiyah f M ≫ (Q.map (complexJetMap f g).τ₁)⟦(1 : ℤ)⟧' = Q.map g ≫ sheafComplexAtiyah f N := by
  let j := complexJetMap f g
  have hc : (complexChartCounit M).inv ≫ j.τ₃ = g ≫ (complexChartCounit N).inv := by
    apply (cancel_mono (complexChartCounit N).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h : j.τ₃ ≫ (complexChartCounit N).hom = (complexChartCounit M).hom ≫ g :=
      complexChartCounit_naturality g
    rw [h, Iso.inv_hom_id_assoc]
  simp only [sheafComplexAtiyah, Category.assoc]
  rw [triangleOfSESδ_naturality (complexJetSequence_shortExact f M) (complexJetSequence_shortExact f N) j,
    ← Category.assoc, ← Q.map_comp, hc, Q.map_comp, Category.assoc]
end ComplexJetNaturality

section DerivedJetAtiyah
open CategoryTheory.Functor MonoidalCategory
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

instance ordinaryExteriorAction_additive (q : ℕ) : (ordinaryExteriorAction f q).Additive :=
  (ordinaryExteriorAction f q).additive_of_preserves_binary_products

def ordinaryCotangentIdentification : sectionTensorAction (siteDifferentials f) ≅ ordinaryExteriorAction f 1 := by
  let E := ordinaryModuleEquiv X
  let P := formsZariskiSheaf f 1
  let i : siteDifferentials f ≅ siteFormsPresheaf f 1 :=
    basisDifferentialSections f ≪≫ ((SheafOfModules.forget (siteRingSheaf X)).mapIso (E.unitIso.app P)).symm
  exact isoWhiskerLeft (ordinaryChartSections X) (isoWhiskerRight ((curriedTensor _).mapIso i) (ordinaryModuleSheafification X))

def cochainCotangentBoundary :
    Q ⟶ (sectionTensorAction (siteDifferentials f)).mapHomologicalComplex upZ ⋙ Q ⋙ shiftFunctor _ (1 : ℤ) where
  app := sheafComplexAtiyah f
  naturality _ _ g := (sheafComplexAtiyah_naturality f g).symm

def cochainAtiyahWithForms : Q ⟶ ((ordinaryExteriorAction f 1).mapHomologicalComplex upZ ⋙ Q) ⋙ shiftFunctor _ (1 : ℤ) :=
  cochainCotangentBoundary f ≫
    whiskerRight ((ordinaryCotangentIdentification f).hom.mapHomologicalComplex upZ) (Q ⋙ shiftFunctor _ (1 : ℤ))

/-- The genuine functorial Atiyah class, with target computed by the
exact tensor functor on ordinary sheaves. -/
def derivedJetAtiyah : 𝟭 (DerivedCategory X.Modules) ⟶ (ordinaryExteriorAction f 1).mapDerivedCategory ⋙ shiftFunctor _ (1 : ℤ) :=
  Localization.liftNatTrans Q (HomologicalComplex.quasiIso X.Modules upZ) Q _ (𝟭 _) _ (cochainAtiyahWithForms f)
end DerivedJetAtiyah

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
