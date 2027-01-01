module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.UnboundedExteriorCharacter
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahCharacterComparison

/-! # The acted-on principal-parts complex is the coefficient's own jet

The middle term, which contains the nilpotent conormal ideal, must be
compared as well as the endpoints. The inverse comparison commutes with
arbitrary coefficient maps and hence with the coefficient differential. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry MonoidalCategory Opposite
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open GlobalHKR GlobalHKR.DiagramExtension ZariskiHKR Atiyah
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (N : PresheafOfModulesOfCommRing.{u} (siteRings X))
variable {M M' : PresheafOfModulesOfCommRing.{u} (siteRings X)} (g : M ⟶ M')

theorem extendedJetMiddle_inv_natural :
    (siteJetCoefficient f).map (N ◁ g) ≫ (extendedJetMiddle f N M').inv =
      (extendedJetMiddle f N M).inv ≫
        ((siteJetCoefficient f).obj N ◁ (diagramExtension (siteEnvelopeRight f)).map g) := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let R := (siteRings X).obj U
  let J := (siteJetRings f).obj U
  let a := ((siteJetRightRings f).app U).hom
  let B := (ModuleCat.restrictScalars a).obj (ModuleCat.of J J)
  let L := ((siteJetCoefficient f).map (N ◁ g) ≫ (extendedJetMiddle f N M').inv).app U
  let H := ((extendedJetMiddle f N M).inv ≫ ((siteJetCoefficient f).obj N ◁
    (diagramExtension (siteEnvelopeRight f)).map g)).app U
  change L z = H z
  induction (show B ⊗[R] (N ⊗ M).obj U from z) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul j b =>
    induction (show N.obj U ⊗[R] M.obj U from b) using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul n m =>
      change ((extendedJetMiddle f N M').inv.app U) (((siteJetCoefficient f).map (N ◁ g)).app U
          (siteJetTmul f (N ⊗ M) U.unop j (n ⊗ₜ[R] m))) =
        (((siteJetCoefficient f).obj N ◁ (diagramExtension (siteEnvelopeRight f)).map g).app U)
          (((extendedJetMiddle f N M).inv.app U) (siteJetTmul f (N ⊗ M) U.unop j (n ⊗ₜ[R] m)))
      rw [siteJetTmul_map, extendedJetMiddle_inv]
      change ((extendedJetMiddle f N M').inv.app U)
          (siteJetTmul f (N ⊗ M') U.unop j (n ⊗ₜ[R] (g.app U m))) =
        (siteJetTmul f N U.unop j n) ⊗ₜ[(siteTensorEnvelope f).obj U]
          (unitTensor (siteEnvelopeRight f) M' U (g.app U m))
      exact extendedJetMiddle_inv f N M' U j n (g.app U m)

/-- The actual short exact sequence acted on by a varying coefficient,
as a functor with the same variance as principal parts. -/
def actedJetFunctor : PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤
    ShortComplex (PresheafOfModulesOfCommRing.{u} (siteRings X)) where
  obj := actJets f N
  map g := (siteCoefficientSequence f N).mapNatTrans
    ((coefficientActionBifunctor (siteEnvelopeLeft f) (siteEnvelopeRight f)).map g)
  map_id A := by
    apply ShortComplex.Hom.ext
    all_goals
      change ((coefficientActionBifunctor _ _).map (𝟙 A)).app _ = 𝟙 _
      rw [CategoryTheory.Functor.map_id]; rfl
  map_comp g h := by
    apply ShortComplex.Hom.ext
    all_goals
      change ((coefficientActionBifunctor _ _).map (g ≫ h)).app _ = _
      rw [Functor.map_comp]; rfl

instance : (actedJetFunctor f N).PreservesZeroMorphisms where
  map_zero A B := by
    apply ShortComplex.Hom.ext
    all_goals
      change ((coefficientActionBifunctor _ _).map (0 : A ⟶ B)).app _ = 0
      rw [Functor.map_zero]; rfl

theorem jetMap_ext_mid {T U : ShortComplex (PresheafOfModulesOfCommRing.{u} (siteRings X))}
    (a b : T ⟶ U) [Epi T.g] [Mono U.f] (h : a.τ₂ = b.τ₂) : a = b := by
  apply ShortComplex.Hom.ext
  · apply (cancel_mono U.f).mp
    rw [a.comm₁₂, b.comm₁₂, h]
  · exact h
  · apply (cancel_epi T.g).mp
    rw [← a.comm₂₃, ← b.comm₂₃, h]

/-- The natural isomorphism is on the full short sequence of complexes,
not a classification only by its end terms. -/
def jetsOfTensorNatIso : tensorLeft N ⋙ standardJetsFunctor f ≅ actedJetFunctor f N :=
  NatIso.ofComponents (fun A => (standardJetsIso f (N ⊗ A)).symm ≪≫ coefficientJetSequenceIso f N A)
    (fun {A B} g => by
      let T := standardJets f (N ⊗ A)
      let U := actJets f N B
      have : Epi T.g := (standardJets_shortExact f _).epi_g
      have : Mono U.f := (actJets_shortExact f N B).mono_f
      apply jetMap_ext_mid (T := T) (U := U)
      let L := PresheafOfModulesOfCommRing.restrictScalars (siteEnvelopeLeft f)
      change (((𝟙 _ ≫ L.map ((siteJetCoefficient f).map (N ◁ g)) ≫ 𝟙 _) ≫ 𝟙 _) ≫
        _) = _
      simp only [Category.comp_id, Category.id_comp, Category.assoc]
      change L.map ((siteJetCoefficient f).map (N ◁ g)) ≫ L.map (extendedJetMiddle f N B).inv =
        L.map (extendedJetMiddle f N A).inv ≫ L.map ((siteJetCoefficient f).obj N ◁ (diagramExtension (siteEnvelopeRight f)).map g)
      rw [← L.map_comp, ← L.map_comp, extendedJetMiddle_inv_natural])

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
