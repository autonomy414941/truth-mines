module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahOriginalCoefficient

/-! # The original coefficient square is the ordinary sheaf comparison in degree zero -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {X S : Scheme.{u}} (f : X ⟶ S)

def ordinaryCoefficientComplexIso (M : X.Modules) :=
  (singleMapHomologicalComplex (geometricEnvelopeSections f) (.up ℤ) 0).app ((envelopeRestriction f).obj M) ≪≫
    (CochainComplex.singleFunctor _ 0).mapIso ((geometricCoefficientSectionsIso f).app M) ≪≫
    ((singleMapHomologicalComplex (diagonalCoefficientSections f) (.up ℤ) 0).app M).symm

set_option maxHeartbeats 1700000 in
/-- The chosen descent comparison on the original coefficient is the
localization of its independently defined degree-zero sheaf map. -/
theorem originalCoefficientChange_hom (M : X.Modules) :
    (originalCoefficientChange f M).hom = Q.map (ordinaryCoefficientComplexIso f M).hom := by
  let F := envelopeRestriction f
  let G := geometricEnvelopeSections f
  let V := diagonalCoefficientSections f
  let e := ComplexShape.embeddingUpNat
  let L := CochainComplex.single₀ X.Modules
  let H := CochainComplex.single₀ (ringModules (diagonalEnvelopeSheaf f))
  let a₁ := extendSingleIso e (F.obj M) (0 : ℕ) (0 : ℤ) (by rfl)
  let a₂ := extendSingleIso e M (0 : ℕ) (0 : ℤ) (by rfl)
  let c := (G.mapHomologicalComplex (.up ℤ)).mapIso a₁.symm ≪≫ ResolvedCap.mapExtendIso G e (H.obj (F.obj M))
  let d := (V.mapHomologicalComplex (.up ℤ)).mapIso a₂.symm ≪≫ ResolvedCap.mapExtendIso V e (L.obj M)
  let s := ((singleMapHomologicalComplex F (.up ℕ) 0).app M).symm
  let b := (e.extendFunctor _).mapIso ((G.mapHomologicalComplex (.up ℕ)).mapIso s ≪≫
    (NatIso.mapHomologicalComplex (geometricCoefficientSectionsIso f) (.up ℕ)).app (L.obj M))
  let t := ordinaryCoefficientComplexIso f M
  change (Q.mapIso c).hom ≫ (Q.mapIso b).hom ≫ (Q.mapIso d).inv = Q.map t.hom
  apply (cancel_mono (Q.mapIso d).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change Q.map c.hom ≫ Q.map b.hom = Q.map t.hom ≫ Q.map d.hom
  rw [← Q.map_comp, ← Q.map_comp]
  apply congrArg (fun z => Q.map z)
  ext p : 1
  by_cases hp : p = 0
  · subst p
    change (c.hom.f 0) ≫ b.hom.f 0 = t.hom.f 0 ≫ d.hom.f 0
    have i0 : e.f 0 = (0 : ℤ) := rfl
    simp only [c, b, d, t, a₁, a₂, ordinaryCoefficientComplexIso, Iso.app_hom, Iso.trans_hom, Iso.symm_hom,
      ComplexShape.Embedding.extendFunctor_map, CochainComplex.singleFunctor, CochainComplex.singleFunctors,
      Functor.mapIso_hom, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      extendMap_f _ e i0, ResolvedCap.mapExtendIso_at _ e _ i0, extendSingleIso_inv_f,
      s, Iso.app_inv, singleMapHomologicalComplex_hom_app_self, singleMapHomologicalComplex_inv_app_self,
      NatIso.mapHomologicalComplex_hom_app_f, single_map_f_self, Category.assoc,
      Functor.map_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id]
    simp only [F, G, V, L, H, CochainComplex.single₀, Functor.comp_obj, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_map_assoc, Iso.hom_inv_id_map_assoc, Category.assoc]
    have hn := (geometricCoefficientSectionsIso f).hom.naturality ((singleObjXSelf (.up ℕ) 0 M).inv)
    simpa only [Functor.comp_map, Category.assoc, diagonalCoefficientSections, envelopeRestriction,
      CochainComplex.single₀, Functor.mapHomologicalComplex_obj_X, ComplexShape.Embedding.extendFunctor_obj] using
      congrArg (fun t => (geometricEnvelopeSections f).map
        (singleObjXSelf (.up ℤ) 0 ((envelopeRestriction f).obj M)).hom ≫ t ≫
        ((((diagonalCoefficientSections f).mapHomologicalComplex (.up ℕ)).obj
          ((CochainComplex.single₀ X.Modules).obj M)).extendXIso e i0).inv) hn
  · exact (G.map_isZero (isZero_single_obj_X (.up ℤ) 0 (F.obj M) p hp)).eq_of_src _ _

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
