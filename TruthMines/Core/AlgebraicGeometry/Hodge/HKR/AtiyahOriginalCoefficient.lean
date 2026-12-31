module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahDerivedAugmentation
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahRawDerivedAdjunction

/-! # Evaluation on the original integer-indexed coefficient complex -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

section General
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive]

/-- The original integer-indexed coefficient can be read as the extension
by zero of its degree-zero presentation on the nonnegative integers. -/
def rawCoefficientSingleCoordinate (M : C) :=
  let e := ComplexShape.embeddingUpNat
  let S := (CochainComplex.single₀ C).obj M
  let a := HomologicalComplex.extendSingleIso e M (0 : ℕ) (0 : ℤ) (by rfl)
  Q.mapIso (((G.mapHomologicalComplex (.up ℤ)).mapIso a.symm) ≪≫ ResolvedCap.mapExtendIso G e S)

/-- In these coordinates the raw augmentation is literally the image of
the standard map to the injective resolution. -/
theorem rawCoefficientSingleCoordinate_augmentation {M : C} (I : InjectiveResolution M) :
    (rawCoefficientSingleCoordinate G M).hom ≫ rawCoefficientAugmentation G I =
      Q.map ((G.mapHomologicalComplex (.up ℤ)).map I.ι') := by
  let e := ComplexShape.embeddingUpNat
  let S := (CochainComplex.single₀ C).obj M
  let a := HomologicalComplex.extendSingleIso e M (0 : ℕ) (0 : ℤ) (by rfl)
  let GZ := G.mapHomologicalComplex (.up ℤ)
  let GN := G.mapHomologicalComplex (.up ℕ)
  let p := ResolvedCap.mapExtendIso G e S
  let q := ResolvedCap.mapExtendIso G e I.cocomplex
  change Q.map (GZ.map a.inv ≫ p.hom) ≫ Q.map (extendMap (GN.map I.ι) e) ≫ Q.map q.inv =
    Q.map (GZ.map (a.inv ≫ extendMap I.ι e))
  simp only [← Functor.map_comp]
  apply congrArg (fun v => Q.map v)
  rw [GZ.map_comp, Category.assoc]
  apply congrArg (fun v => GZ.map a.inv ≫ v)
  have h := ResolvedCap.mapExtendIso_naturality G e I.ι
  change GZ.map (extendMap I.ι e) ≫ q.hom = p.hom ≫ extendMap (GN.map I.ι) e at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
end General

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The two *original* coefficient complexes are in the same coordinates
after applying the fixed section functors, before any injective choices. -/
def originalCoefficientChange (M : X.Modules) :=
  rawCoefficientSingleCoordinate (geometricEnvelopeSections f) ((envelopeRestriction f).obj M) ≪≫
    rawCoefficientChange f M ≪≫ (rawCoefficientSingleCoordinate (diagonalCoefficientSections f) M).symm

set_option maxHeartbeats 900000 in
theorem derivedCoefficientSectionIso_original (hk : IsField (Γ(S, ⊤))) (M : X.Modules)
    (I : InjectiveResolution M) (J : InjectiveResolution ((envelopeRestriction f).obj M)) :
    Q.map (((geometricEnvelopeSections f).mapHomologicalComplex (.up ℤ)).map J.ι') ≫
        (derivedCoefficientSectionIso f hk M I J).hom =
      (originalCoefficientChange f M).hom ≫
        Q.map (((diagonalCoefficientSections f).mapHomologicalComplex (.up ℤ)).map I.ι') := by
  rw [← rawCoefficientSingleCoordinate_augmentation, ← rawCoefficientSingleCoordinate_augmentation]
  simp only [originalCoefficientChange, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    derivedCoefficientSectionIso_augmentation]

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
