module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedCoefficientSectionNaturality

/-! # The two coefficient resolutions have the same original augmentation

The comparison between resolved chart sections is not obtained by
applying sections to an arbitrary quasi-isomorphism. Its action on a
cocycle valued in the original coefficient is determined by this square.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

/-- The original coefficient, presented on nonnegative cochains, maps to
the sections of the genuine injective resolution over integer degrees. -/
def rawCoefficientAugmentation {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (G : C ⥤ D) [G.Additive] {M : C} (I : InjectiveResolution M) :
    Q.obj ((ComplexShape.embeddingUpNat.extendFunctor D).obj
      ((G.mapHomologicalComplex (.up ℕ)).obj ((CochainComplex.single₀ C).obj M))) ⟶
      Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) :=
  Q.map ((ComplexShape.embeddingUpNat.extendFunctor D).map ((G.mapHomologicalComplex (.up ℕ)).map I.ι)) ≫
    (Q.mapIso (ResolvedCap.mapExtendIso G ComplexShape.embeddingUpNat I.cocomplex)).inv

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Before taking resolutions the two chart-section objects are canonically
isomorphic in each degree, from the ordinary coefficient square. -/
def rawCoefficientChange (M : X.Modules) :=
  let F := envelopeRestriction f
  let G := geometricEnvelopeSections f
  let C := CochainComplex.single₀ X.Modules
  let b := ((singleMapHomologicalComplex F (.up ℕ) 0).app M).symm
  Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
    ((G.mapHomologicalComplex (.up ℕ)).mapIso b ≪≫
      (NatIso.mapHomologicalComplex (geometricCoefficientSectionsIso f) (.up ℕ)).app (C.obj M)))

set_option maxHeartbeats 1200000 in
/-- The actual localization morphisms agree on the image of the original
coefficient. In particular no acyclicity of the original coefficient
module, or of its sections on arbitrary opens, is assumed. -/
theorem derivedCoefficientSectionIso_augmentation (hk : IsField (Γ(S, ⊤))) (M : X.Modules)
    (I : InjectiveResolution M) (J : InjectiveResolution ((envelopeRestriction f).obj M)) :
    rawCoefficientAugmentation (geometricEnvelopeSections f) J ≫ (derivedCoefficientSectionIso f hk M I J).hom =
      (rawCoefficientChange f M).hom ≫ rawCoefficientAugmentation (diagonalCoefficientSections f) I := by
  let F := envelopeRestriction f
  let G := geometricEnvelopeSections f
  let V := diagonalCoefficientSections f
  let GC := G.mapHomologicalComplex (.up ℕ)
  let FC := F.mapHomologicalComplex (.up ℕ)
  let VC := V.mapHomologicalComplex (.up ℕ)
  let e := ComplexShape.embeddingUpNat
  let D := PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)
  let E := e.extendFunctor D
  let s := ((singleMapHomologicalComplex F (.up ℕ) 0).app M).inv
  let b := s ≫ FC.map I.ι
  have : QuasiIso b := by dsimp [b,s,FC]; infer_instance
  let h := existsInjectiveResolutionComparison b J.ι
  let t := h.choose
  have : QuasiIso t := h.choose_spec.1
  have : QuasiIso (GC.map t) := geometricSectionsQuasiIsoOfResolution f hk _ _ t
  have : QuasiIso (E.map (GC.map t)) := inferInstanceAs (QuasiIso (extendMap (GC.map t) e))
  let A := NatIso.mapHomologicalComplex (geometricCoefficientSectionsIso f) (.up ℕ)
  let p := Q.mapIso (ResolvedCap.mapExtendIso G e J.cocomplex)
  let q := Q.mapIso (ResolvedCap.mapExtendIso V e I.cocomplex)
  let t' := asIso (Q.map (E.map (GC.map t)))
  have ht : Q.map (E.map (GC.map b)) ≫ t'.hom = Q.map (E.map (GC.map J.ι)) := by
    have ht' := Q_map_eq_of_homotopy D ((G.mapHomotopy h.choose_spec.2.some).extend e)
    change Q.map (E.map (GC.map (b ≫ t))) = Q.map (E.map (GC.map J.ι)) at ht'
    simpa only [Functor.map_comp, t', asIso_hom] using ht'
  change (Q.map (E.map (GC.map J.ι)) ≫ p.inv) ≫ p.hom ≫ t'.inv ≫
    Q.map (E.map (A.hom.app I.cocomplex)) ≫ q.inv =
    Q.map (E.map (GC.map s ≫ A.hom.app ((CochainComplex.single₀ X.Modules).obj M))) ≫
      Q.map (E.map (VC.map I.ι)) ≫ q.inv
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← ht, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [← Category.assoc]
  apply congrArg (fun a => a ≫ q.inv)
  simp only [← Functor.map_comp]
  apply congrArg (fun a => Q.map (E.map a))
  dsimp only [b]
  rw [GC.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun k => GC.map s ≫ k) (A.hom.naturality I.ι)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
