module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricCoefficientResolution
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricBarBaseChange
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GlobalSchemeHKR
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DerivedCoefficientHom

/-! # Coefficients on the derived affine-envelope resolution

Compare the two genuine coefficient resolutions after restriction to a
single common presheaf category. Their derived images agree without
evaluating a sheaf quasi-isomorphism on arbitrary opens.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex DerivedCategory

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

def ordinaryCoefficientSectionAdj (X : Scheme.{u}) :
    ordinaryModuleSheafification X ⊣ ordinaryChartSections X := by
  let a := (DenseModuleSite.moduleSheafifyAdj (siteCommRingSheaf X)).comp (ordinaryModuleEquiv X).toAdjunction
  apply a.ofNatIsoRight
  exact NatIso.ofComponents (fun _ => PresheafOfModules.isoMk
    (fun _ => ModuleCat.isoMk (Iso.refl _) (fun _ => by rfl)) (fun {_ _} _ => by rfl))
    (fun {_ _} _ => by rfl)

abbrev diagonalCoefficientExtension := diagramExtension (siteFoldRings f) ⋙ ordinaryModuleSheafification X
abbrev diagonalCoefficientSections := ordinaryChartSections X ⋙ restrictSiteFold f

def diagonalCoefficientAdj : diagonalCoefficientExtension f ⊣ diagonalCoefficientSections f :=
  (diagramExtensionAdjunction (siteFoldRings f)).comp (ordinaryCoefficientSectionAdj X)

instance : (diagonalCoefficientSections f).Additive := (diagonalCoefficientAdj f).right_adjoint_additive

attribute [local instance] HasDerivedCategory.standard

set_option maxHeartbeats 900000 in
/-- A genuine isomorphism in the derived category of affine-envelope
presheaves, for any two genuine injective resolutions of the given
ordinary module and its geometric restriction, respectively. -/
def derivedCoefficientSectionIso (hk : IsField (Γ(S, ⊤))) (M : X.Modules)
    (I : InjectiveResolution M) (J : InjectiveResolution ((envelopeRestriction f).obj M)) :
    Q.obj (((geometricEnvelopeSections f).mapHomologicalComplex (.up ℤ)).obj J.cochainComplex) ≅
      Q.obj (((diagonalCoefficientSections f).mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) := by
  let F := envelopeRestriction f
  let G := geometricEnvelopeSections f
  let V := diagonalCoefficientSections f
  let e := ComplexShape.embeddingUpNat
  let b := ((singleMapHomologicalComplex F (.up ℕ) 0).app M).inv ≫
    (F.mapHomologicalComplex (.up ℕ)).map I.ι
  have : QuasiIso b := by dsimp [b]; infer_instance
  have h := existsInjectiveResolutionComparison b J.ι
  let t := h.choose
  have : QuasiIso t := h.choose_spec.1
  let g := (G.mapHomologicalComplex (.up ℕ)).map t
  have : QuasiIso g := geometricSectionsQuasiIsoOfResolution f hk I.cocomplex J.cocomplex t
  let e₁ := ResolvedCap.mapExtendIso G e J.cocomplex
  let e₂ := (NatIso.mapHomologicalComplex (geometricCoefficientSectionsIso f) (.up ℕ)).app I.cocomplex
  let e₃ := ResolvedCap.mapExtendIso V e I.cocomplex
  exact Q.mapIso e₁ ≪≫ (asIso (Q.map (extendMap g e))).symm ≪≫
    Q.mapIso ((e.extendFunctor _).mapIso e₂) ≪≫ Q.mapIso e₃.symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
