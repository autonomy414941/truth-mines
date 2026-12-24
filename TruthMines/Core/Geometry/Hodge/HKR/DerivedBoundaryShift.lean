module

public import TruthMines.Core.Geometry.Hodge.HKR.SignedJetShift

/-! # A short exact boundary is a signed degree-one transformation

The transport formula takes place in the derived category itself.  In
particular it can be applied to a Yoneda word and not just to a map of
complexes representing a degree-zero derived arrow. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory Pretriangulated CochainComplex
namespace TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

end TruthMines.Core.Geometry.Hodge.Hochschild.KernelAction
