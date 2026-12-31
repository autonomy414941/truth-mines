module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GroundCoefficientAcyclicity

/-! # Derived compatibility of the two diagonal coefficient resolutions

Affine sections do not preserve quasi-isomorphisms in general. For the
specific comparison used for the geometric diagonal, injectivity over the
common constant-field sheaf supplies an actual additive contracting homotopy.
No coherence assumption on the coefficient appears.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HomologicalComplex Opposite

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

private abbrev μ := envelopeToDiagonalGerms f ≫ inverseImageToStructure (pullback.diagonal f)

private def geometricRestrictionIso :
    envelopeRestriction f ≅ scalarRestrictionOverId (μ f) :=
  NatIso.ofComponents (fun _ => (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun _ => ModuleCat.isoMk (Iso.refl _) (fun _ => by rfl))
      (fun {_ _} _ => by rfl)) (fun {_ _} _ => by rfl)

instance : (envelopeRestriction f).Additive := { map_add := rfl }

instance : (envelopeRestriction f).PreservesHomology := by
  have : (scalarRestrictionOverId (μ f)).Additive := scalarRestrictionOverId_additive _
  have := scalarRestrictionOverId_exact (μ f)
  apply ((envelopeRestriction f).exact_tfae.out 2 3).mp
  intro K hK
  exact ShortComplex.exact_of_iso (K.mapNatIso (geometricRestrictionIso f).symm)
    (hK.map (scalarRestrictionOverId (μ f)))

private abbrev groundToEnvelope := groundStructure f ≫ sheafLeft f

private def underlyingGroundIso :
    envelopeRestriction f ⋙ scalarRestrictionOverId (groundToEnvelope f) ≅
      scalarRestrictionOverId (groundToEnvelope f ≫ μ f) :=
  NatIso.ofComponents (fun _ => (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun _ => ModuleCat.isoMk (Iso.refl _) (fun _ => by rfl))
      (fun {_ _} _ => by rfl)) (fun {_ _} _ => by rfl)

private abbrev groundChartSections :=
  let R := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat RingCat)).obj
    ((constantSheaf (Opens.grothendieckTopology X) CommRingCat).obj (Γ(S, ⊤)))
  SheafOfModules.forget.{u} R ⋙ PresheafOfModules.toPresheaf _ ⋙
    (Functor.whiskeringLeft _ _ Ab.{u}).obj (basisOpposite X)

set_option maxHeartbeats 800000 in
/-- A resolution comparison into envelope-injectives stays a quasi-isomorphism
on the affine-basis section diagrams whenever its source is the restriction
of a complex of injective ordinary modules. -/
theorem geometricSectionsQuasiIsoOfResolution
    (hk : IsField (Γ(S, ⊤))) (I : CochainComplex X.Modules ℕ)
    (J : CochainComplex (ringModules (diagonalEnvelopeSheaf f)) ℕ)
    [∀ n, Injective (I.X n)] [∀ n, Injective (J.X n)]
    (t : ((envelopeRestriction f).mapHomologicalComplex (.up ℕ)).obj I ⟶ J) [QuasiIso t] :
    QuasiIso (((geometricEnvelopeSections f).mapHomologicalComplex (.up ℕ)).map t) := by
  let G := scalarRestrictionOverId (groundToEnvelope f)
  have : G.Additive := scalarRestrictionOverId_additive _
  have : G.PreservesHomology := scalarRestrictionOverId_exact _
  have : G.PreservesInjectiveObjects := restrictToConstantField_preservesInjectives _ hk _
  have hO := restrictToConstantField_preservesInjectives _ hk (groundToEnvelope f ≫ μ f)
  have (n : ℕ) : Injective (((G.mapHomologicalComplex (.up ℕ)).obj
      (((envelopeRestriction f).mapHomologicalComplex (.up ℕ)).obj I)).X n) :=
    Injective.of_iso ((underlyingGroundIso f).symm.app (I.X n)) (Functor.injective_obj _ _)
  have (n : ℕ) : Injective (((G.mapHomologicalComplex (.up ℕ)).obj J).X n) :=
    G.injective_obj (J.X n)
  let g := (G.mapHomologicalComplex (.up ℕ)).map t
  have : QuasiIso g := quasiIso_map_of_preservesHomology t G
  have h := (CochainComplex.quasiIso_iff_of_injective g).mp this
  let V := groundChartSections (X := X) (S := S)
  have : V.Additive := { map_add := rfl }
  let W := PresheafOfModules.toPresheaf.{u} (siteTensorEnvelope f ⋙ forget₂ _ RingCat)
  have : W.Additive := { map_add := rfl }
  apply (quasiIso_map_iff_of_preservesHomology _ W).mp
  exact homotopyEquivalences_le_quasiIso _ _ _ (V.homotopyEquivalences_mapHomologicalComplex_map _ h)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
