module

public import TruthMines.Core.Geometry.Hodge.HKR.CoproductJetTransgression
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! # The sign of a natural connecting morphism under cohomological shift

This sign relates the new principal-parts sequence of a shifted
coefficient to the tensor translates of its own degree-one class.
It is deduced from the genuine isomorphism of mapping cones. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory Pretriangulated
open CochainComplex CochainComplex.HomComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (S : ShortComplex (CochainComplex C ℤ)) (n : ℤ)

theorem shiftConeProjection :
    (mappingCone.shiftIso S.f n).inv ≫ (mappingCone.descShortComplex S)⟦n⟧' =
      mappingCone.descShortComplex (S.map (CategoryTheory.shiftFunctor _ n)) := by
  ext i : 1
  rw [mappingCone.ext_from_iff _ (i+1) i rfl]
  simp only [HomologicalComplex.comp_f, mappingCone.shiftIso, mappingCone.inl_v_desc_f_assoc,
    mappingCone.inr_f_desc_f_assoc, Cochain.units_smul_v, Cochain.shift_v',
    CochainComplex.shiftFunctor_map_f', Linear.units_smul_comp,
    mappingCone.inl_v_descShortComplex_f, mappingCone.inr_f_descShortComplex_f,
    smul_zero]
  let T := S.map (CategoryTheory.shiftFunctor _ n)
  exact ⟨(mappingCone.inl_v_descShortComplex_f T (i+1) i (by omega)).symm,
    (mappingCone.inr_f_descShortComplex_f T i).symm⟩

theorem shiftConeBoundary :
    (mappingCone.shiftIso S.f n).hom ≫ (mappingCone.triangle (S.f⟦n⟧')).mor₃ =
      n.negOnePow • ((mappingCone.triangle S.f).mor₃⟦n⟧' ≫
        (shiftFunctorComm (CochainComplex C ℤ) 1 n).hom.app S.X₁) := by
  have h := (mappingCone.shiftTriangleIso S.f n).hom.comm₃
  calc
    _ = ((Triangle.shiftFunctor _ n).obj (mappingCone.triangle S.f)).mor₃ := by
      simpa only [mappingCone.shiftTriangleIso, Triangle.isoMk_hom, Triangle.homMk_hom₁,
        Triangle.homMk_hom₃, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id] using h.symm
    _ = _ := by rfl

variable [HasDerivedCategory.{w} C]

/-- Before using any comparison with Hochschild chains, the connecting
class of the shifted jet has exactly the cohomological sign. -/
theorem shiftedBoundary_onConeRoof (hs : S.ShortExact) :
    Q.map ((mappingCone.descShortComplex S)⟦n⟧') ≫ triangleOfSESδ (hs.map_of_exact (CategoryTheory.shiftFunctor _ n)) =
      Q.map (n.negOnePow • ((mappingCone.triangle S.f).mor₃⟦n⟧' ≫
        (shiftFunctorComm (CochainComplex C ℤ) 1 n).hom.app S.X₁)) ≫
          (Q.commShiftIso (1 : ℤ)).hom.app (S.X₁⟦n⟧) := by
  have he : (mappingCone.descShortComplex S)⟦n⟧' =
      (mappingCone.shiftIso S.f n).hom ≫ mappingCone.descShortComplex (S.map (CategoryTheory.shiftFunctor _ n)) := by
    rw [← shiftConeProjection, Iso.hom_inv_id_assoc]
  rw [he, Q.map_comp, Category.assoc, descShortComplex_triangleOfSESδ,
    ← Q.map_comp_assoc]
  exact congrArg (fun k => Q.map k ≫ (Q.commShiftIso (1 : ℤ)).hom.app (S.X₁⟦n⟧))
    (shiftConeBoundary S n)

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
