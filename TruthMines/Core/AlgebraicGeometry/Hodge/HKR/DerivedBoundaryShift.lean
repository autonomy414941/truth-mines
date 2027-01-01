module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CoproductJetTransgression
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-! # Derived Boundary Shift

The mapping-cone model of the connecting morphism fixes the sign when a short exact sequence of complexes is shifted. Both projection and boundary legs are compared before localization. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory Pretriangulated CochainComplex
universe v u w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section SignedJetShift
open CochainComplex.HomComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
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
end SignedJetShift

section DerivedBoundaryShift
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private theorem boundaryShift_transport {A B : CochainComplex C ℤ} (b : A ⟶ B⟦(1 : ℤ)⟧) (n : ℤ) :
    Q.map (b⟦n⟧' ≫ (shiftFunctorComm (CochainComplex C ℤ) 1 n).hom.app B) ≫
      (Q.commShiftIso (1 : ℤ)).hom.app (B⟦n⟧) ≫ ((Q.commShiftIso n).hom.app B)⟦(1 : ℤ)⟧' =
    (Q.commShiftIso n).hom.app A ≫ (Q.map b ≫ (Q.commShiftIso (1 : ℤ)).hom.app B)⟦n⟧' ≫
      (shiftFunctorComm (DerivedCategory C) 1 n).hom.app (Q.obj B) := by
  rw [Q.map_comp, Q.map_shiftFunctorComm_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp]
  rw [Q.commShiftIso_hom_naturality_assoc]
  rw [← (CategoryTheory.shiftFunctor (DerivedCategory C) (1 : ℤ)).map_comp
    ((Q.commShiftIso n).inv.app B) ((Q.commShiftIso n).hom.app B), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id]
  simp only [CategoryTheory.Functor.comp_obj, Category.comp_id]

variable (S : ShortComplex (CochainComplex C ℤ)) (hs : S.ShortExact) (n : ℤ)

theorem signedDerivedBoundaryShift :
    triangleOfSESδ (hs.map_of_exact (CategoryTheory.shiftFunctor _ n)) ≫
      ((Q.commShiftIso n).hom.app S.X₁)⟦(1 : ℤ)⟧' =
    n.negOnePow • ((Q.commShiftIso n).hom.app S.X₃ ≫ (triangleOfSESδ hs)⟦n⟧' ≫
      (shiftFunctorComm (DerivedCategory C) 1 n).hom.app (Q.obj S.X₁)) := by
  let p := mappingCone.descShortComplex S
  have : QuasiIso p := mappingCone.quasiIso_descShortComplex hs
  apply (cancel_epi (Q.map (p⟦n⟧'))).mp
  rw [← Category.assoc, shiftedBoundary_onConeRoof S n hs, Linear.comp_units_smul,
    Q.commShiftIso_hom_naturality_assoc]
  simp only [Q.map_units_smul, Linear.units_smul_comp, Category.assoc]
  congr 1
  let b : mappingCone S.f ⟶ S.X₁⟦(1 : ℤ)⟧ := (mappingCone.triangle S.f).mor₃
  calc
    _ = (Q.commShiftIso n).hom.app (mappingCone S.f) ≫
        (Q.map b ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁)⟦n⟧' ≫
          (shiftFunctorComm (DerivedCategory C) 1 n).hom.app (Q.obj S.X₁) :=
      boundaryShift_transport (B := S.X₁) b n
    _ = _ := by
      rw [← (CategoryTheory.shiftFunctor _ n).map_comp_assoc (Q.map p) (triangleOfSESδ hs),
        descShortComplex_triangleOfSESδ hs]
end DerivedBoundaryShift

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
