module

public import TruthMines.Core.Geometry.Hodge.HKR.UnboundedJetClass
public import TruthMines.Core.Geometry.Hodge.HKR.ComplexAugmentationNaturality

/-! # Naturality of the genuine unbounded principal-parts boundary -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory AlgebraicGeometry
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
open GlobalHKR ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
