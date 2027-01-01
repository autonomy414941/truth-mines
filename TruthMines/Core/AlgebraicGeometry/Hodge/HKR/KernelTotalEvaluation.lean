module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.BicomplexKernelAction
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Evaluation of the signed unbounded total complex

A chart contraction for the bar rows alone does not justify passing a
quasi-isomorphism through an unbounded total complex. Instead commute
evaluation with the direct-sum total, keeping both differential signs. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
universe u v u' v'
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{0} D]
variable (F : C ⥤ D) [F.Additive]
abbrev upZ := ComplexShape.up ℤ
abbrev doubleImage (K : HomologicalComplex₂ C upZ upZ) : HomologicalComplex₂ D upZ upZ :=
  ((F.mapHomologicalComplex upZ).mapHomologicalComplex upZ).obj K
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : HomologicalComplex₂ C upZ upZ)

def totalImageDegree (n : ℤ) : ((doubleImage F K).total upZ).X n ⟶ F.obj ((K.total upZ).X n) :=
  sigmaComparison F (K.toGradedObject.mapObjFun (ComplexShape.π upZ upZ upZ) n)

@[reassoc]
theorem ι_totalImageDegree (p q n : ℤ) (h : ComplexShape.π upZ upZ upZ (p,q) = n) :
    (doubleImage F K).ιTotal upZ p q n h ≫ totalImageDegree F K n = F.map (K.ιTotal upZ p q n h) := by
  exact ι_comp_sigmaComparison F (K.toGradedObject.mapObjFun (ComplexShape.π upZ upZ upZ) n) ⟨(p,q),h⟩

/-- The canonical comparison goes from the direct sum of the images to
the image of the direct sum, without assuming continuity of F. -/
def totalImageMap : (doubleImage F K).total upZ ⟶ (F.mapHomologicalComplex upZ).obj (K.total upZ) where
  f := totalImageDegree F K
  comm' i j hij := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    have h₁ : ComplexShape.π upZ upZ upZ (p+1,q) = j := by
      change p+q=i at h
      change i+1=j at hij
      change p+1+q=j
      omega
    have h₂ : ComplexShape.π upZ upZ upZ (p,q+1) = j := by
      change p+q=i at h
      change i+1=j at hij
      change p+(q+1)=j
      omega
    let K' : HomologicalComplex₂ D upZ upZ := doubleImage F K
    change K'.ιTotal _ p q i h ≫ totalImageDegree F K i ≫ F.map ((K.total upZ).d i j) =
      K'.ιTotal _ p q i h ≫ (K'.total upZ).d i j ≫ totalImageDegree F K j
    rw [ι_totalImageDegree_assoc, ← F.map_comp, HomologicalComplex₂.total_d, comp_add,
      HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
      K.d₁_eq upZ (i₁' := p+1) rfl q j h₁, K.d₂_eq upZ p (i₂' := q+1) rfl j h₂]
    simp only [Functor.map_add, Functor.map_units_smul, Functor.map_comp, HomologicalComplex₂.total_d,
      add_comp, comp_add, HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      K'.d₁_eq upZ (i₁' := p+1) rfl q j h₁, K'.d₂_eq upZ p (i₂' := q+1) rfl j h₂,
      Linear.units_smul_comp, Category.assoc, K', ι_totalImageDegree]
    rfl

/-- An additive coproduct-preserving evaluation commutes with the
entire unbounded total, not just its homogeneous terms. -/
def totalImageIso [PreservesColimitsOfSize.{0,0} F] :
    (doubleImage F K).total upZ ≅ (F.mapHomologicalComplex upZ).obj (K.total upZ) := by
  have (n : ℤ) : IsIso ((totalImageMap F K).f n) := inferInstanceAs
    (IsIso (sigmaComparison F (K.toGradedObject.mapObjFun (ComplexShape.π upZ upZ upZ) n)))
  have := HomologicalComplex.Hom.isIso_of_components (totalImageMap F K)
  exact asIso (totalImageMap F K)

theorem totalImageMap_naturality {L : HomologicalComplex₂ C upZ upZ} (t : K ⟶ L) :
    HomologicalComplex₂.total.map (((F.mapHomologicalComplex upZ).mapHomologicalComplex upZ).map t) upZ ≫
      totalImageMap F L = totalImageMap F K ≫ (F.mapHomologicalComplex upZ).map (HomologicalComplex₂.total.map t upZ) := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, HomologicalComplex₂.ιTotal_map_assoc]
  change F.map ((t.f p).f q) ≫ (doubleImage F L).ιTotal upZ p q n h ≫ totalImageDegree F L n =
    (doubleImage F K).ιTotal upZ p q n h ≫ totalImageDegree F K n ≫ F.map ((HomologicalComplex₂.total.map t upZ).f n)
  rw [ι_totalImageDegree, ι_totalImageDegree_assoc, ← F.map_comp (K.ιTotal upZ p q n h),
    HomologicalComplex₂.ιTotal_map, F.map_comp]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
