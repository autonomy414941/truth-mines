module
public import TruthMines.Core.CategoryTheory.DerivedExactAdjunction
public import TruthMines.Core.CategoryTheory.DerivedPointwiseFractions
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedLocalization
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Closed-support derived category equivalence

[Stacks Lemma 59.79.5 (0AEG)](https://stacks.math.columbia.edu/tag/0AEG).
For any closed immersion of schemes, exact small etale direct image
identifies the actual unbounded derived category of the closed scheme
with the full triangulated subcategory of the ambient derived category
whose cohomology sheaves are supported on the closed subset.
The actual inverse image is the quasi-inverse, agreeing with derived
sections with support on that entire supported domain: a pointwise
right-derived computation via left fractions works in arbitrary
degrees and does not require a global construction of unbounded
injective resolutions. On the bounded-below domain this is also a
natural comparison with Mathlib's actual total right-derived functor.
-/

@[expose] public section
open CategoryTheory Limits HomologicalComplex DerivedCategory ZeroObject _root_.AlgebraicGeometry
open TruthMines.Core.CategoryTheory.DerivedExactAdjunction
open TruthMines.Core.CategoryTheory
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedLocalization
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleInverseImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleClosedSupport
open TruthMines.Core.CategoryTheory.DerivedLocalization
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedClosedEquivalence
universe u
attribute [local instance] HasDerivedCategory.standard
variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
abbrev Coeff (S : Scheme.{u}) := Sheaf S.smallEtaleTopology Ab.{u}
abbrev derivedClosedAdj := exactDerivedAdjunction (etaleInverseAdjunction i Ab.{u})

/-- The intrinsic full subcategory of complexes whose actual cohomology sheaves are in the closed direct-image essential image. -/
def closedSupportProperty : ObjectProperty (DerivedCategory (Coeff X)) := fun K =>
  ∀ n : ℤ, (closedDirectImage i).essImage ((DerivedCategory.homologyFunctor (Coeff X) n).obj K)

theorem derivedImageSupported (L : DerivedCategory (Coeff Z)) :
    closedSupportProperty i ((closedDirectImage i).mapDerivedCategory.obj L) := by
  intro n
  exact ⟨_, ⟨((exactDerivedHomologyIso (closedDirectImage i) n).app L).symm⟩⟩

theorem derivedUnitSupportedIso (K : DerivedCategory (Coeff X)) (hK : closedSupportProperty i K) :
    IsIso ((derivedClosedAdj i).unit.app K) := by
  let := (directImageFullyFaithful i Ab.{u}).full
  let := (directImageFullyFaithful i Ab.{u}).faithful
  apply exactDerivedUnitIso_of_homology
  intro n
  exact (etaleInverseAdjunction i Ab.{u}).isIso_unit_app_iff_mem_essImage.mpr (hK n)

def closedDerivedEmbedding : DerivedCategory (Coeff Z) ⥤ (closedSupportProperty i).FullSubcategory :=
  (closedSupportProperty i).lift (closedDirectImage i).mapDerivedCategory (derivedImageSupported i)

def closedDerivedInverse : (closedSupportProperty i).FullSubcategory ⥤ DerivedCategory (Coeff Z) :=
  (closedSupportProperty i).ι ⋙ (etaleInverseImage i Ab.{u}).mapDerivedCategory

def closedRestrictionAdj : closedDerivedInverse i ⊣ closedDerivedEmbedding i where
  unit :=
    { app K := ObjectProperty.homMk ((derivedClosedAdj i).unit.app K.obj)
      naturality := by
        intro K L f
        apply ObjectProperty.hom_ext
        exact (derivedClosedAdj i).unit.naturality f.hom }
  counit :=
    { app K := (derivedClosedAdj i).counit.app K
      naturality := by
        intro K L f
        exact (derivedClosedAdj i).counit.naturality f }
  left_triangle_components K := (derivedClosedAdj i).left_triangle_components K.obj
  right_triangle_components L := by
    apply ObjectProperty.hom_ext
    exact (derivedClosedAdj i).right_triangle_components L

instance closedRestrictionUnitIso (K : (closedSupportProperty i).FullSubcategory) :
    IsIso ((closedRestrictionAdj i).unit.app K) :=
  (ObjectProperty.isIso_hom_iff _).1 (derivedUnitSupportedIso i K.obj K.property)

instance closedRestrictionCounitIso (L : DerivedCategory (Coeff Z)) :
    IsIso ((closedRestrictionAdj i).counit.app L) :=
  exactDerivedCounitIso_app (etaleInverseAdjunction i Ab.{u}) L

/-- The exact direct image is an equivalence onto the genuine supported unbounded derived category, with actual inverse image as quasi-inverse. -/
def closedDerivedEquivalence : DerivedCategory (Coeff Z) ≌ (closedSupportProperty i).FullSubcategory :=
  (closedRestrictionAdj i).toEquivalence.symm

theorem closedSupported_iff_openHomologyZero (K : DerivedCategory (Coeff X)) :
    closedSupportProperty i K ↔ ∀ n : ℤ, IsZero
      ((DerivedCategory.homologyFunctor _ n).obj ((openRestriction i).mapDerivedCategory.obj K)) := by
  constructor
  · intro h n
    exact ((closedImageAbelianRestriction i _).1 (h n)).of_iso
      ((exactDerivedHomologyIso (openRestriction i) n).app K)
  · intro h n
    exact (closedImageAbelianRestriction i _).2 ((h n).of_iso
      ((exactDerivedHomologyIso (openRestriction i) n).app K).symm)


/-- The cohomological support condition equals the kernel of the genuine derived open restriction. -/
theorem closedSupportProperty_eq_kernel :
    closedSupportProperty i = (openRestriction i).mapDerivedCategory.kernel := by
  ext K
  exact (closedSupported_iff_openHomologyZero i K).trans
    (derivedZero_iff_homologyZero _).symm

open Pretriangulated in
private theorem zeroPropertyTriangulated (C : Type*) [Category C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] :
    ObjectProperty.IsTriangulated (fun X : C => IsZero X) where
  toContainsZero := inferInstance
  toIsStableUnderShift :=
    ⟨fun n => ⟨fun _ h => Functor.map_isZero (shiftFunctor C n) h⟩⟩
  toIsTriangulatedClosed₂ := ⟨fun T hT h₁ h₃ =>
    ⟨_, T.isZero₂_of_isZero₁₃ hT h₁ h₃, ⟨Iso.refl _⟩⟩⟩

instance closedSupportTriangulated : (closedSupportProperty i).IsTriangulated := by
  rw [closedSupportProperty_eq_kernel]
  let : ObjectProperty.IsTriangulated (fun K : DerivedCategory (Coeff (openComplement i).toScheme) => IsZero K) := zeroPropertyTriangulated _
  let : ObjectProperty.IsClosedUnderIsomorphisms (fun K : DerivedCategory (Coeff (openComplement i).toScheme) => IsZero K) := ⟨fun e h => h.of_iso e.symm⟩
  infer_instance

instance closedSupportIsoClosed : (closedSupportProperty i).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [closedSupportProperty_eq_kernel] at h ⊢
    exact h.of_iso ((openRestriction i).mapDerivedCategory.mapIso e).symm

def supportAfterClosedAmbientIso :
    (closedDirectImage i).rightDerivedFunctorPlus ⋙ (supportSheaf i).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι := by
  let R := closedDirectImage i
  let H := supportSheaf i
  let e := supportDirectImageIso i
  let eD : (R ⋙ H).rightDerivedFunctorPlus ≅ (𝟭 (Coeff Z)).rightDerivedFunctorPlus :=
    { hom := e.hom.rightDerivedFunctorPlus
      inv := e.inv.rightDerivedFunctorPlus
      hom_inv_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id]
      inv_hom_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id] }
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedCompIso R H).symm _ ≪≫
    Functor.isoWhiskerRight eD _ ≪≫ rightDerivedIdAmbientIso

def plusRoundtripAmbientIso :
    (etaleInverseImage i Ab.{u}).rightDerivedFunctorPlus ⋙ (closedDirectImage i).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι ⋙
      (etaleInverseImage i Ab.{u}).mapDerivedCategory ⋙ (closedDirectImage i).mapDerivedCategory :=
  Functor.isoWhiskerLeft _ (rightDerivedExactAmbientIso (closedDirectImage i)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (rightDerivedExactAmbientIso (etaleInverseImage i Ab.{u})) _ ≪≫
    Functor.associator _ _ _

def plusSupportedProperty : ObjectProperty (DerivedCategory.Plus (Coeff X)) :=
  (closedSupportProperty i).inverseImage DerivedCategory.Plus.ι

def plusSupportedUnitAmbientIso :
    (plusSupportedProperty i).ι ⋙ DerivedCategory.Plus.ι ≅
      (plusSupportedProperty i).ι ⋙
      (etaleInverseImage i Ab.{u}).rightDerivedFunctorPlus ⋙ (closedDirectImage i).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι := by
  let t : (plusSupportedProperty i).ι ⋙ DerivedCategory.Plus.ι ⟶
      (plusSupportedProperty i).ι ⋙ DerivedCategory.Plus.ι ⋙
      (etaleInverseImage i Ab.{u}).mapDerivedCategory ⋙ (closedDirectImage i).mapDerivedCategory :=
    { app := fun K => (derivedClosedAdj i).unit.app (DerivedCategory.Plus.ι.obj K.obj)
      naturality := fun _ _ f => (derivedClosedAdj i).unit.naturality (DerivedCategory.Plus.ι.map f.hom) }
  let e : (plusSupportedProperty i).ι ⋙ DerivedCategory.Plus.ι ≅
      (plusSupportedProperty i).ι ⋙ DerivedCategory.Plus.ι ⋙
      (etaleInverseImage i Ab.{u}).mapDerivedCategory ⋙ (closedDirectImage i).mapDerivedCategory :=
    NatIso.ofComponents (fun K => by
      have : IsIso (t.app K) := derivedUnitSupportedIso i (DerivedCategory.Plus.ι.obj K.obj) K.property
      exact asIso (t.app K)) (fun f => by
      change _ ≫ t.app _ = t.app _ ≫ _
      exact t.naturality f)
  exact e ≪≫ Functor.isoWhiskerLeft _ (plusRoundtripAmbientIso i).symm

def plusSupportedRoundtripIso :
    (plusSupportedProperty i).ι ≅ (plusSupportedProperty i).ι ⋙
      (etaleInverseImage i Ab.{u}).rightDerivedFunctorPlus ⋙ (closedDirectImage i).rightDerivedFunctorPlus :=
  NatIso.ofComponents (fun K =>
    (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).preimageIso
      ((plusSupportedUnitAmbientIso i).app K)) (fun f => by
        apply DerivedCategory.Plus.ι.map_injective
        rw [Functor.map_comp, Functor.map_comp]
        simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
        exact (plusSupportedUnitAmbientIso i).hom.naturality f)

def plusSupportInverseAmbientIso :
    (plusSupportedProperty i).ι ⋙ (supportSheaf i).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅
      (plusSupportedProperty i).ι ⋙ (etaleInverseImage i Ab.{u}).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι :=
  Functor.isoWhiskerRight (plusSupportedRoundtripIso i)
      ((supportSheaf i).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (supportAfterClosedAmbientIso i))

/-- On the bounded-below supported category the actual total right-derived support functor agrees naturally with the actual exact inverse image. -/
def plusSupportInverseIso :
    (plusSupportedProperty i).ι ⋙ (supportSheaf i).rightDerivedFunctorPlus ≅
      (plusSupportedProperty i).ι ⋙ (etaleInverseImage i Ab.{u}).rightDerivedFunctorPlus :=
  NatIso.ofComponents (fun K =>
    (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι).preimageIso
      ((plusSupportInverseAmbientIso i).app K)) (fun f => by
        apply DerivedCategory.Plus.ι.map_injective
        rw [Functor.map_comp, Functor.map_comp]
        simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
        exact (plusSupportInverseAmbientIso i).hom.naturality f)


omit [IsClosedImmersion i] in
theorem closedDirectMapKInjective (J : CochainComplex (Coeff Z) ℤ) [J.IsKInjective] :
    CochainComplex.IsKInjective (((closedDirectImage i).mapHomologicalComplex (.up ℤ)).obj J) :=
  exactRightAdjointMapKInjective (etaleInverseAdjunction i Ab.{u}) J

def supportAfterClosedComplexIso :
    (closedDirectImage i).mapHomologicalComplex (.up ℤ) ⋙
      (supportSheaf i).mapHomologicalComplex (.up ℤ) ≅ 𝟭 _ := by
  let R := closedDirectImage i
  let H := supportSheaf i
  let e := supportDirectImageIso i
  let c := ComplexShape.up ℤ
  let eC : (R ⋙ H).mapHomologicalComplex c ≅ (𝟭 (Coeff Z)).mapHomologicalComplex c :=
    { hom := e.hom.mapHomologicalComplex c
      inv := e.inv.mapHomologicalComplex c
      hom_inv_id := by ext J : 2; apply HomologicalComplex.hom_ext; intro n; simp [R,H]
      inv_hom_id := by ext J : 2; apply HomologicalComplex.hom_ext; intro n; simp [R,H] }
  exact Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ H)) c ≪≫ eC ≪≫
    Functor.mapHomologicalComplexIdIso (Coeff Z) c

def supportOnClosedComplexDerivedIso (J : CochainComplex (Coeff Z) ℤ) :
    DerivedCategory.Q.obj (((supportSheaf i).mapHomologicalComplex (.up ℤ)).obj
      (((closedDirectImage i).mapHomologicalComplex (.up ℤ)).obj J)) ≅ DerivedCategory.Q.obj J :=
  DerivedCategory.Q.mapIso ((supportAfterClosedComplexIso i).app J)


def supportToInverse : supportSheaf i ⟶ etaleInverseImage i Ab.{u} :=
  Functor.whiskerRight (supportInclusion i) (etaleInverseImage i Ab.{u})

instance supportToInverse_closedIso (G : Coeff Z) :
    IsIso ((supportToInverse i).app ((closedDirectImage i).obj G)) := by
  have h := morphismFromClosed_support i ((closedDirectImage i).obj G) G (𝟙 _)
  simp only [Category.id_comp] at h
  have hi : IsIso (kernel.ι (supportUnit i ((closedDirectImage i).obj G))) := by
    rw [h]
    infer_instance
  change IsIso ((etaleInverseImage i Ab.{u}).map
    (kernel.ι (supportUnit i ((closedDirectImage i).obj G))))
  infer_instance

abbrev closedHomotopy := (closedDirectImage i).mapHomotopyCategory (.up ℤ)
abbrev supportHomotopyDerived := (supportSheaf i).mapHomotopyCategory (.up ℤ) ⋙
  DerivedCategory.Qh (C := Coeff Z)
abbrev inverseDerived := (etaleInverseImage i Ab.{u}).mapDerivedCategory

/-- The ordinary support-to-inverse map induces a natural transformation from the actual homotopy-category support functor followed by localization to the exact derived inverse image. -/
def supportDerivedComparison :
    supportHomotopyDerived i ⟶ DerivedCategory.Qh ⋙ inverseDerived i :=
  Functor.whiskerRight ((supportToInverse i).mapHomotopyCategory (.up ℤ)) _ ≫
    (etaleInverseImage i Ab.{u}).mapDerivedCategoryFactorsh.inv

theorem supportComparison_on_closed (J : HomotopyCategory (Coeff Z) (.up ℤ)) :
    IsIso ((supportDerivedComparison i).app ((closedHomotopy i).obj J)) := by
  obtain ⟨K,rfl⟩ := HomotopyCategory.quotient_obj_surjective J
  let I := ((closedDirectImage i).mapHomologicalComplex (.up ℤ)).obj K
  let g := ((supportToInverse i).mapHomologicalComplex (.up ℤ)).app I
  have hi : IsIso g := by
    let : ∀ n, IsIso (g.f n) := fun n => by
      change IsIso ((supportToInverse i).app ((closedDirectImage i).obj (K.X n)))
      infer_instance
    exact HomologicalComplex.Hom.isIso_of_components _
  have hg : IsIso ((HomotopyCategory.quotient (Coeff Z) (.up ℤ)).map g) :=
    (HomotopyCategory.quotient (Coeff Z) (.up ℤ)).map_isIso g
  have hg' : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient (Coeff Z) (.up ℤ)).map g)) :=
    DerivedCategory.Qh.map_isIso _
  change IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient (Coeff Z) (.up ℤ)).map g) ≫
      (etaleInverseImage i Ab.{u}).mapDerivedCategoryFactorsh.inv.app _)
  exact IsIso.comp_isIso' hg' (NatIso.inv_app_isIso _ _)

theorem supportComparison_essImage (B : HomotopyCategory (Coeff X) (.up ℤ))
    (hB : (closedHomotopy i).essImage B) : IsIso ((supportDerivedComparison i).app B) := by
  obtain ⟨J,⟨e⟩⟩ := hB
  have := supportComparison_on_closed i J
  have h : IsIso ((supportHomotopyDerived i).map e.hom ≫ (supportDerivedComparison i).app B) := by
    rw [(supportDerivedComparison i).naturality]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 h

theorem closedHomotopyDerivedSupported (J : HomotopyCategory (Coeff Z) (.up ℤ)) :
    closedSupportProperty i (DerivedCategory.Qh.obj ((closedHomotopy i).obj J)) :=
  (closedSupportProperty i).prop_of_iso ((closedDirectImage i).mapDerivedCategoryFactorsh.app J)
    (derivedImageSupported i (DerivedCategory.Qh.obj J))

/-- Any homotopy representative of a supported complex has an outgoing quasi-isomorphism to a termwise closed direct-image representative. -/
theorem supportedHomotopy_reflection (B : HomotopyCategory (Coeff X) (.up ℤ))
    (hB : closedSupportProperty i (DerivedCategory.Qh.obj B)) :
    ∃ C, ∃ v : B ⟶ C, (closedHomotopy i).essImage C ∧ IsIso (DerivedCategory.Qh.map v) := by
  obtain ⟨K,rfl⟩ := HomotopyCategory.quotient_obj_surjective B
  have hK : closedSupportProperty i (DerivedCategory.Q.obj K) :=
    (closedSupportProperty i).prop_of_iso ((DerivedCategory.quotientCompQhIso (Coeff X)).app K) hB
  let := (directImageFullyFaithful i Ab.{u}).full
  let := (directImageFullyFaithful i Ab.{u}).faithful
  let adj := etaleInverseAdjunction i Ab.{u}
  have hc (n : ℤ) : IsIso (adj.unit.app (K.homology n)) := by
    let e := (DerivedCategory.homologyFunctorFactors (Coeff X) n).app K
    obtain ⟨A,⟨a⟩⟩ := hK n
    exact adj.isIso_unit_app_iff_mem_essImage.mpr ⟨A, ⟨a ≪≫ e⟩⟩
  let J := ((etaleInverseImage i Ab.{u}).mapHomologicalComplex (.up ℤ)).obj K
  let f := (chainAdjunction adj (.up ℤ)).unit.app K
  have hq := chainUnit_quasiIso adj K hc
  let v := (HomotopyCategory.quotient (Coeff X) (.up ℤ)).map f
  refine ⟨(closedHomotopy i).obj ((HomotopyCategory.quotient (Coeff Z) (.up ℤ)).obj J), v,
    ⟨_,⟨Iso.refl _⟩⟩, ?_⟩
  exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (Coeff X)) f).2 inferInstance

def supportPointwiseOnClosed (J : HomotopyCategory (Coeff Z) (.up ℤ)) :
    (Functor.LeftExtension.mk (inverseDerived i) (supportDerivedComparison i)).IsPointwiseLeftKanExtensionAt
      (DerivedCategory.Qh.obj ((closedHomotopy i).obj J)) :=
  DerivedPointwiseFractions.pointwiseAt DerivedCategory.Qh (HomotopyCategory.quasiIso (Coeff X) (.up ℤ))
    (supportHomotopyDerived i) (inverseDerived i) (supportDerivedComparison i)
    (closedHomotopy i).essImage (supportComparison_essImage i)
    ((closedHomotopy i).obj J) ⟨_,⟨Iso.refl _⟩⟩
    (fun B ⟨e⟩ => supportedHomotopy_reflection i B
      ((closedSupportProperty i).prop_of_iso e (closedHomotopyDerivedSupported i J)))

/-- The true unbounded pointwise right-derived value of the support functor at every cohomologically supported object is the exact inverse image. This constructs the universal colimit cocone without assuming arbitrary unbounded K-injective replacements. -/
def supportPointwiseOnSupported (K : DerivedCategory (Coeff X)) (hK : closedSupportProperty i K) :
    (Functor.LeftExtension.mk (inverseDerived i) (supportDerivedComparison i)).IsPointwiseLeftKanExtensionAt K := by
  let L := (inverseDerived i).obj K
  let J := (DerivedCategory.Qh (C := Coeff Z)).objPreimage L
  let eL := (DerivedCategory.Qh (C := Coeff Z)).objObjPreimageIso L
  letI := derivedUnitSupportedIso i K hK
  let e : DerivedCategory.Qh.obj ((closedHomotopy i).obj J) ≅ K :=
    ((closedDirectImage i).mapDerivedCategoryFactorsh.app J).symm ≪≫
      (closedDirectImage i).mapDerivedCategory.mapIso eL ≪≫
      (asIso ((derivedClosedAdj i).unit.app K)).symm
  exact (Functor.LeftExtension.mk _ (supportDerivedComparison i)).isPointwiseLeftKanExtensionAtOfIso'
    (supportPointwiseOnClosed i J) e


theorem supportHasPointwiseRightDerivedAt (B : HomotopyCategory (Coeff X) (.up ℤ))
    (hB : closedSupportProperty i (DerivedCategory.Qh.obj B)) :
    (supportHomotopyDerived i).HasPointwiseRightDerivedFunctorAt
      (HomotopyCategory.quasiIso (Coeff X) (.up ℤ)) B :=
  ((supportHomotopyDerived i).hasPointwiseRightDerivedFunctorAt_iff DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Coeff X) (.up ℤ)) B).2
    (supportPointwiseOnSupported i _ hB).hasPointwiseLeftKanExtensionAt

def supportPointwiseValueIso (K : DerivedCategory (Coeff X)) (hK : closedSupportProperty i K)
    (E : Functor.LeftExtension (DerivedCategory.Qh (C := Coeff X)) (supportHomotopyDerived i))
    (hE : E.IsPointwiseLeftKanExtensionAt K) :
    (inverseDerived i).obj K ≅ E.right.obj K :=
  (supportPointwiseOnSupported i K hK).coconePointUniqueUpToIso hE

theorem closedSupportProperty_iff_stalks (K : DerivedCategory (Coeff X)) :
    closedSupportProperty i K ↔ ∀ (n : ℤ) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ X), s default ∉ Set.range i →
      IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj ((DerivedCategory.homologyFunctor (Coeff X) n).obj K)) :=
  ⟨fun h n => (closedImageAbelianSupport i _).1 (h n),
    fun h n => (closedImageAbelianSupport i _).2 (h n)⟩

/-- The derived support condition depends only on the underlying closed subset, not the chosen closed scheme structure. -/
theorem closedSupportProperty_sameClosedSet {Z' : Scheme.{u}} (i' : Z' ⟶ X)
    [IsClosedImmersion i'] (h : Set.range i = Set.range i') :
    closedSupportProperty i = closedSupportProperty i' := by
  ext K
  rw [closedSupportProperty_iff_stalks, closedSupportProperty_iff_stalks, h]

instance closedSupportStableRetracts : (closedSupportProperty i).IsStableUnderRetracts where
  of_retract r h := by
    rw [closedSupportProperty_eq_kernel] at h ⊢
    let r' := r.map (openRestriction i).mapDerivedCategory
    exact IsZero.of_epi r'.r h

def closedDirectDerivedFullyFaithful :
    (closedDirectImage i).mapDerivedCategory.FullyFaithful := by
  let adj := derivedClosedAdj i
  letI : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  exact adj.fullyFaithfulROfIsIsoCounit


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleDerivedClosedEquivalence
