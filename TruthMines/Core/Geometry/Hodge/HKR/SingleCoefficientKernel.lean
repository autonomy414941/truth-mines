module

public import TruthMines.Core.Geometry.Hodge.HKR.ComplexSchemeCharacteristic
public import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-! # Kernels acting on a sheaf placed in degree zero

Restricting the coefficient to degree zero leaves precisely the ordinary
coefficient action on the kernel. The comparison uses Mathlib's signed
transpose: on the surviving column its sign is +1 in every degree. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry DerivedCategory MonoidalCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
