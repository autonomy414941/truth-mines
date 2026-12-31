module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ComplexSchemeCharacteristic
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SchemeAtiyahCharacter
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KernelUnitRow

/-! # Single Scheme Characteristic

The unique surviving coefficient column identifies the unbounded two-ended diagonal bar unit with the existing ordinary-sheaf characteristic, before HKR or trace. Both legs are compared on complexes. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits HomologicalComplex _root_.AlgebraicGeometry DerivedCategory MonoidalCategory GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

section SingleCoefficientKernel
universe v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
variable (K : HomologicalComplex₂ C upZ upZ) (hK : ∀ j : ℤ, j ≠ 0 → ∀ i, IsZero ((K.X i).X j))

def singleColumnInclusion : K.flip.X 0 ≅ K.total upZ :=
  zeroRowTotalIso K.flip hK ≪≫ K.totalFlipIso upZ

theorem singleColumnInclusion_f (i : ℤ) :
    (singleColumnInclusion K hK).hom.f i = K.ιTotal upZ i 0 i (show i + 0 = i from add_zero i) := by
  change K.flip.ιTotal upZ 0 i i (zeroPlusDegree i) ≫ (K.totalFlipIso upZ).hom.f i = _
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  change (i * 0).negOnePow • _ = _
  simp

variable {X S : Scheme.{u}} (f : X ⟶ S) (P : X.Modules)

abbrev sheafInZero := (single X.Modules upZ 0).obj P
abbrev singleSite := complexChartCoefficient (sheafInZero P)
abbrev atZeroCoeffIso : (singleSite P).X 0 ≅ (ordinaryChartSections X).obj P :=
  (ordinaryChartSections X).mapIso (singleObjXSelf upZ 0 P)

variable (F : PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤
    PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f) ⥤
      PresheafOfModulesOfCommRing.{u} (siteRings X))
  [F.PreservesZeroMorphisms] [∀ A, (F.obj A).PreservesZeroMorphisms]
  [∀ B, (F.flip.obj B).PreservesZeroMorphisms]
variable (T : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) ℤ)

abbrev singleKernelDouble := ((F.flip.mapBifunctorHomologicalComplex upZ upZ).obj T).obj (singleSite P)

theorem singleKernel_columnOnly (j : ℤ) (hj : j ≠ 0) (i : ℤ) :
    IsZero (((singleKernelDouble f P F T).X i).X j) :=
  (F.flip.obj (T.X i)).map_isZero ((ordinaryChartSections X).map_isZero (isZero_single_obj_X upZ 0 P j hj))

def kernelAtSingleIso :
    ((F.obj ((ordinaryChartSections X).obj P)).mapHomologicalComplex upZ).obj T ≅
      (singleKernelDouble f P F T).total upZ :=
  (NatIso.mapHomologicalComplex (F.mapIso (atZeroCoeffIso P).symm) upZ).app T ≪≫
    singleColumnInclusion _ (singleKernel_columnOnly f P F T)

theorem kernelAtSingleIso_hom_f (i : ℤ) :
    (kernelAtSingleIso f P F T).hom.f i = (F.map (atZeroCoeffIso P).inv).app (T.X i) ≫
      (singleKernelDouble f P F T).ιTotal upZ i 0 i (show i+0=i from add_zero i) := by
  change (F.map (atZeroCoeffIso P).inv).app (T.X i) ≫
    (singleColumnInclusion (singleKernelDouble f P F T) (singleKernel_columnOnly f P F T)).hom.f i = _
  rw [singleColumnInclusion_f]
end SingleCoefficientKernel

section SingleCoefficientUnit
variable {X S : Scheme.{u}} (f : X ⟶ S) (P : X.Modules)

abbrev unreducedKernelF := coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)
abbrev reducedKernelF := reducedActionBifunctor (siteFoldRings f)
abbrev fixedDiagonalUnit := coefficientDiagonalUnit (siteEnvelopeLeft f) (siteEnvelopeRight f)
  (siteFoldRings f) (envelopeLeft_fold f) (envelopeRight_fold f) ((ordinaryChartSections X).obj P)

theorem singleCoefficient_diagonalUnit
    (T : CochainComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) ℤ) :
    (kernelAtSingleIso f P (unreducedKernelF f) T).hom ≫
        coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ T (singleSite P) =
      ((fixedDiagonalUnit f P).mapHomologicalComplex upZ).app T ≫
        (kernelAtSingleIso f P (reducedKernelF f) T).hom := by
  ext i : 1
  simp only [HomologicalComplex.comp_f, kernelAtSingleIso_hom_f, coefficientTotalUnit,
    Category.assoc, HomologicalComplex₂.ιTotal_map, NatTrans.mapHomologicalComplex_app_f]
  have hn := coefficientDiagonalUnit_natural_coefficient _ _ _ (envelopeLeft_fold f)
    (envelopeRight_fold f) (atZeroCoeffIso P).inv (T.X i)
  exact (reassoc_of% hn) _

/-- Extension by zero commutes with a transformation of additive functors;
this is naturality in the functor rather than the chain complex. -/
theorem pointedExtendNat {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (t : F ⟶ G) (B : ChainComplex C ℕ) :
    (t.mapHomologicalComplex upZ).app (B.extend ComplexShape.embeddingDownNat) ≫
        (ResolvedCap.mapExtendIso G ComplexShape.embeddingDownNat B).hom =
      (ResolvedCap.mapExtendIso F ComplexShape.embeddingDownNat B).hom ≫
        extendMap ((t.mapHomologicalComplex (.down ℕ)).app B) ComplexShape.embeddingDownNat := by
  let e := ComplexShape.embeddingDownNat
  ext j : 1
  by_cases hj : ∃ n, e.f n = j
  · obtain ⟨n,hn⟩ := hj
    change t.app _ ≫ (ResolvedCap.mapExtendIso G e B).hom.f j =
      (ResolvedCap.mapExtendIso F e B).hom.f j ≫ (extendMap _ e).f j
    rw [ResolvedCap.mapExtendIso_at G e B hn, ResolvedCap.mapExtendIso_at F e B hn, extendMap_f _ e hn]
    simp only [Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
      NatTrans.mapHomologicalComplex_app_f]
    have ht := (t.naturality (B.extendXIso e hn).hom).symm
    exact (reassoc_of% ht) _
  · exact (F.map_isZero (B.isZero_extend_X e j (fun n h => hj ⟨n,h⟩))).eq_of_src _ _

variable (F : PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤
    PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f) ⥤
      PresheafOfModulesOfCommRing.{u} (siteRings X))
  [F.PreservesZeroMorphisms] [∀ A, (F.obj A).Additive] [∀ B, (F.flip.obj B).PreservesZeroMorphisms]

/-- On the scheme, the single-supported total of a kernel is the extension
of the old single-sheaf coefficient action, via the actual surviving column. -/
def singleSheafKernelIso (B : ChainComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) ℕ) :
    (((F.obj ((ordinaryChartSections X).obj P) ⋙ ordinaryModuleSheafification X).mapHomologicalComplex
      (.down ℕ)).obj B).extend ComplexShape.embeddingDownNat ≅
      ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).obj
        ((singleKernelDouble f P F (B.extend ComplexShape.embeddingDownNat)).total upZ) :=
  (ResolvedCap.mapExtendIso (F.obj ((ordinaryChartSections X).obj P) ⋙ ordinaryModuleSheafification X)
    ComplexShape.embeddingDownNat B).symm ≪≫
      ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).mapIso
        (kernelAtSingleIso f P F (B.extend ComplexShape.embeddingDownNat))
end SingleCoefficientUnit

section SingleSchemeCharacteristic
variable {X S : Scheme.{u}} (f : X ⟶ S) (P : X.Modules)

local instance (A : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    ((unreducedKernelF f).obj A).Additive := diagramCoefficientKernel_additive _ _ A
local instance (A : PresheafOfModulesOfCommRing.{u} (siteRings X)) :
    ((reducedKernelF f).obj A).Additive :=
  inferInstanceAs (diagramExtension (siteFoldRings f) ⋙ tensorRight A).Additive

abbrev oldBarToTotal := singleSheafKernelIso f P (unreducedKernelF f) (diagramBarComplex (siteChartDiagram f))
abbrev oldHochschildToTotal := singleSheafKernelIso f P (reducedKernelF f) (diagramBarComplex (siteChartDiagram f))
abbrev oldSheafDiagonalUnit := extendMap (((ordinaryModuleSheafification X).mapHomologicalComplex (.down ℕ)).map
    (coefficientBarToHochschild f (chartM P))) ComplexShape.embeddingDownNat
abbrev newSheafDiagonalUnit := ((ordinaryModuleSheafification X).mapHomologicalComplex upZ).map
    (coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) (singleSite P))

set_option maxHeartbeats 1200000 in
theorem singleSheaf_diagonalSquare :
    (oldBarToTotal f P).hom ≫ newSheafDiagonalUnit f P =
      oldSheafDiagonalUnit f P ≫ (oldHochschildToTotal f P).hom := by
  let V := ordinaryModuleSheafification X
  let H := V.mapHomologicalComplex upZ
  let T := diagramBarComplex (siteChartDiagram f)
  let e := ComplexShape.embeddingDownNat
  let a := ResolvedCap.mapExtendIso ((unreducedKernelF f).obj (chartM P) ⋙ V) e T
  let b := ResolvedCap.mapExtendIso ((reducedKernelF f).obj (chartM P) ⋙ V) e T
  let k := (kernelAtSingleIso f P (unreducedKernelF f) (siteBarKernel f)).hom
  let l := (kernelAtSingleIso f P (reducedKernelF f) (siteBarKernel f)).hom
  let z := ((fixedDiagonalUnit f P).mapHomologicalComplex upZ).app (siteBarKernel f)
  let u := coefficientTotalUnit _ _ _ (envelopeLeft_fold f) (envelopeRight_fold f) upZ (siteBarKernel f) (singleSite P)
  have he : H.map z ≫ b.hom = a.hom ≫ oldSheafDiagonalUnit f P :=
    pointedExtendNat (F := (unreducedKernelF f).obj (chartM P) ⋙ V)
      (G := (reducedKernelF f).obj (chartM P) ⋙ V) (Functor.whiskerRight (fixedDiagonalUnit f P) V) T
  have hb : H.map z = a.hom ≫ oldSheafDiagonalUnit f P ≫ b.inv := by
    rw [← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hu : H.map k ≫ H.map u = H.map z ≫ H.map l := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (singleCoefficient_diagonalUnit f P (siteBarKernel f))
  change (a.inv ≫ H.map k) ≫ H.map u = oldSheafDiagonalUnit f P ≫ b.inv ≫ H.map l
  rw [Category.assoc, hu, hb]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

abbrev oldSchemeAugmentation := extendedAugmentation (geometricCoefficientBar f P)
  (mappedAugmentation (ordinaryModuleSheafification X) (coefficientBarToSingle f (chartM P)) ≫
    (ChainComplex.single₀ _).map (ordinarySectionCounit P).hom)

private abbrev epsilonZeroWord := (barRowIso f 0).hom ≫ (diagramBarEpsilon (siteChartDiagram f)).f 0

private theorem singleRawAugmentation :
    (kernelAtSingleIso f P (unreducedKernelF f) (siteBarKernel f)).hom.f 0 ≫
        (rawSourceAugmentation f (singleSite P)).f 0 =
      (siteUnreduced f (chartM P)).map (epsilonZeroWord f) ≫
        (coefficientAugmentedUnit f (chartM P)).hom ≫ (atZeroCoeffIso P).inv := by
  let h := (atZeroCoeffIso P).inv
  let U := unreducedKernelF f
  let E := (diagramBimoduleAugmented (siteChartDiagram f)).right
  have hn := (U.map h).naturality (epsilonZeroWord f)
  have hu : (U.map h).app E ≫ (coefficientAugmentedUnit f ((singleSite P).X 0)).hom =
      (coefficientAugmentedUnit f (chartM P)).hom ≫ h := (pointKernelCoeffUnit f).hom.naturality h
  rw [kernelAtSingleIso_hom_f, Category.assoc, rawAugmentation_zero]
  change (U.map h).app _ ≫ (U.obj _).map (epsilonZeroWord f) ≫ _ = _
  rw [← Category.assoc, ← hn, Category.assoc]
  exact congrArg ((U.obj (chartM P)).map (epsilonZeroWord f) ≫ ·) hu

private theorem sheafCounit_atSingle :
    (ordinaryModuleSheafification X).map (atZeroCoeffIso P).inv ≫
      (complexChartCounit (sheafInZero P)).hom.f 0 ≫ (singleObjXSelf upZ 0 P).hom =
        (ordinarySectionCounit P).hom := by
  let j := singleObjXSelf upZ 0 P
  let V := ordinaryModuleSheafification X
  let E := ordinaryModuleEquiv X
  let h := j.inv
  have a := ordinaryAlreadySheafIso_naturality (E.inverse.map h)
  have b := E.counitIso.hom.naturality h
  simp only [Functor.comp_map, Functor.id_map] at b
  change V.map (E.inverse.map h).val ≫ ((ordinaryAlreadySheafIso _).hom ≫ E.counitIso.hom.app _) ≫ j.hom = _
  simp only [Category.assoc]
  rw [reassoc_of% a]
  change (ordinaryAlreadySheafIso _).hom ≫ E.functor.map (E.inverse.map h) ≫
    E.counitIso.hom.app _ ≫ j.hom = _
  rw [reassoc_of% b]
  simp only [h, Iso.inv_hom_id, Category.comp_id]
  rfl

private abbrev rawFixedExtendIso := ResolvedCap.mapExtendIso
  ((unreducedKernelF f).obj (chartM P) ⋙ ordinaryModuleSheafification X)
    ComplexShape.embeddingDownNat (diagramBarComplex (siteChartDiagram f))

private theorem oldSchemeAugmentation_zero :
    ((rawFixedExtendIso f P).hom ≫ oldSchemeAugmentation f P).f 0 ≫ (singleObjXSelf upZ 0 P).hom =
      (ordinaryModuleSheafification X).map ((siteUnreduced f (chartM P)).map (epsilonZeroWord f) ≫
        (coefficientAugmentedUnit f (chartM P)).hom) ≫ (ordinarySectionCounit P).hom := by
  let e := ComplexShape.embeddingDownNat
  let he : e.f (0 : ℕ) = (0 : ℤ) := rfl
  let U := (unreducedKernelF f).obj (chartM P)
  let V := ordinaryModuleSheafification X
  let B := diagramBarComplex (siteChartDiagram f)
  let ε := mappedAugmentation V (coefficientBarToSingle f (chartM P)) ≫
    (ChainComplex.single₀ _).map (ordinarySectionCounit P).hom
  change ((ResolvedCap.mapExtendIso (U ⋙ V) e B).hom.f 0 ≫ (extendMap ε e).f 0 ≫
    (extendSingleIso e P 0 0 he).hom.f 0) ≫ (singleObjXSelf upZ 0 P).hom = _
  rw [ResolvedCap.mapExtendIso_at (U ⋙ V) e B he, extendMap_f ε e he, extendSingleIso_hom_f]
  simp only [ε, mappedAugmentation, coefficientBarToSingle, HomologicalComplex.comp_f, singleMapHomologicalComplex_hom_app_self,
    Functor.mapHomologicalComplex_map_f, single_map_f_self, Functor.comp_map, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_map_assoc, epsilonZeroWord]
  let s := (((U ⋙ V).mapHomologicalComplex (.down ℕ)).obj B).extendXIso e he
  let A : PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f) := (diagramBimoduleAugmented (siteChartDiagram f)).right
  let t : B.X 0 ⟶ A := (diagramBarEpsilon (siteChartDiagram f)).f 0
  let v := (coefficientAugmentedUnit f (chartM P)).hom
  change V.map (U.map (barRowIso f 0).hom) ≫ s.inv ≫ s.hom ≫ V.map (U.map t) ≫
    V.map (U.map (𝟙 A)) ≫ V.map v ≫ (ordinarySectionCounit P).hom = _
  rw [s.inv_hom_id_assoc]
  have hi : V.map (U.map (𝟙 A)) = 𝟙 _ := (congrArg (fun z : U.obj A ⟶ U.obj A => V.map z)
    (U.map_id A)).trans (V.map_id _)
  refine (congrArg (fun z : V.obj (U.obj A) ⟶ V.obj (U.obj A) =>
    V.map (U.map (barRowIso f 0).hom) ≫ V.map (U.map t) ≫ z ≫ V.map v ≫ (ordinarySectionCounit P).hom) hi).trans ?_
  rw [Category.id_comp]
  rfl

theorem singleSheaf_augmentationSquare :
    (oldBarToTotal f P).hom ≫ complexSchemeAugmentation f (sheafInZero P) = oldSchemeAugmentation f P := by
  let a := rawFixedExtendIso f P
  let V := ordinaryModuleSheafification X
  let H := V.mapHomologicalComplex upZ
  let k := (kernelAtSingleIso f P (unreducedKernelF f) (siteBarKernel f)).hom
  let d := rawSourceAugmentation f (singleSite P)
  have ha : complexSchemeAugmentation f (sheafInZero P) = H.map d ≫ (complexChartCounit _).hom := by
    simp only [complexSchemeAugmentation, d, rawSourceAugmentation, H, V, singleSite, Functor.map_comp, Category.assoc]
  apply (cancel_epi a.hom).mp
  change a.hom ≫ (a.inv ≫ H.map k) ≫ _ = _
  rw [← Category.assoc a.hom, Iso.hom_inv_id_assoc, ha]
  apply HomologicalComplex.to_single_hom_ext
  apply (cancel_mono (singleObjXSelf upZ 0 P).hom).mp
  rw [oldSchemeAugmentation_zero]
  change (V.map (k.f 0) ≫ V.map (d.f 0) ≫ (complexChartCounit _).hom.f 0) ≫ _ = _
  rw [← Category.assoc (V.map _), ← V.map_comp, singleRawAugmentation]
  simp only [V, Functor.map_comp, Category.assoc]
  rw [sheafCounit_atSingle]

set_option maxHeartbeats 1200000 in
/-- Before taking any HKR component or trace, restriction to a sheaf in
degree zero is exactly the previously constructed geometric characteristic,
under the canonical inclusion of the unique surviving column. -/
theorem complexSchemeCharacteristic_atSingle :
    complexSchemeCharacteristic f (sheafInZero P) =
      geometricCharacteristic f P ≫ Q.map (oldHochschildToTotal f P).hom := by
  let a := Q.map (complexSchemeAugmentation f (sheafInZero P))
  let x := Q.map (oldBarToTotal f P).hom
  let b := geometricCoefficientBarIso f P
  have hb : x ≫ a = b.hom := by
    change Q.map _ ≫ Q.map _ = _
    rw [← Q.map_comp, singleSheaf_augmentationSquare]
    let V := ordinaryModuleSheafification X
    let g := (ordinarySectionCounit P).hom
    let ε := mappedAugmentation V (coefficientBarToSingle f (chartM P))
    let k := extendMap (ε ≫ (ChainComplex.single₀ _).map g) ComplexShape.embeddingDownNat
    let i := extendSingleIso ComplexShape.embeddingDownNat P 0 0 rfl
    change Q.map (k ≫ i.hom) = (Q.map k ≫ Q.map i.hom) ≫ 𝟙 _
    rw [Q.map_comp, Category.comp_id]
  have hu : x ≫ Q.map (newSheafDiagonalUnit f P) =
      Q.map (oldSheafDiagonalUnit f P) ≫ Q.map (oldHochschildToTotal f P).hom := by
    rw [← Q.map_comp, singleSheaf_diagonalSquare, Q.map_comp]
  apply (cancel_epi b.hom).mp
  change b.hom ≫ inv a ≫ _ = b.hom ≫ (b.inv ≫ _) ≫ _
  calc b.hom ≫ inv a ≫ _ = x ≫ Q.map (newSheafDiagonalUnit f P) := by
         rw [← hb, Category.assoc, IsIso.hom_inv_id_assoc]
       _ = _ := hu.trans (by simp only [Category.assoc, b.hom_inv_id_assoc])

variable [Fact (IsField (baseGlobalSections S))] [CharZero (baseGlobalSections S)] [IsAffine S] [Smooth f]

/-- Under the old HKR coordinates (which include the symmetry placing the
coefficient on the left), the unbounded unit recovers the native sheaf
Ext component used by the bundle trace in every degree. -/
theorem singleCharacteristic_inBundleCoordinates (n : ℕ) :
    complexSchemeCharacteristic f (sheafInZero P) ≫ (Q.mapIso (oldHochschildToTotal f P)).inv ≫
      geometricHKRProjection f P n = (geometricCharacterComponent f P n).hom := by
  rw [complexSchemeCharacteristic_atSingle, Category.assoc]
  let e := Q.mapIso (oldHochschildToTotal f P)
  change geometricCharacteristic f P ≫ e.hom ≫ e.inv ≫ _ = _
  rw [e.hom_inv_id_assoc]
  exact (CategoryTheory.Abelian.Ext.homEquiv.apply_symm_apply _).symm
end SingleSchemeCharacteristic

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
