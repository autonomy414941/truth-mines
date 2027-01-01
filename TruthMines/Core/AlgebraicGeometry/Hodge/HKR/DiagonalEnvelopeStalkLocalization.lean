module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalProjectionChart
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalTensorLocalization

/-!
# Localization of the actual tensor-envelope comparison on stalks

In a genuine affine chart of the diagonal of a scheme over an affine base,
the geometric comparison itself, with both its structure maps, is
isomorphic to localization of the tensor of local rings at the diagonal prime.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open Algebra.TensorProduct TopCat.Presheaf
open scoped AlgebraicGeometry TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (R A : CommRingCat.{u}) [Algebra R A]
  (f : X ⟶ S) (e : Spec R ≅ S) (j : Spec A ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ e.hom)
  (p : PrimeSpectrum A)

local instance (Z : TopCat.{u}) : HasPushouts (TopCat.Sheaf CommRingCat.{u} Z) :=
  inferInstanceAs (HasPushouts (Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}))

local notation "Aₚ" => Localization.AtPrime p.asIdeal
private abbrev chartFiber (x : X) := TopCat.Sheaf.forget CommRingCat.{u} X ⋙ stalkFunctor CommRingCat.{u} x
local notation "Tₓ" => chartFiber (j p)
local notation "ιₗ" => (pushout.inl (groundStructure f) (groundStructure f))
local notation "ιᵣ" => (pushout.inr (groundStructure f) (groundStructure f))

include hj in
private theorem chartEnvelopePushout :
    IsPushout (CommRingCat.ofHom (algebraMap R Aₚ)) (CommRingCat.ofHom (algebraMap R Aₚ))
      ((chartSourceStalkIso A j p).inv ≫ (Tₓ).map ιₗ)
      ((chartSourceStalkIso A j p).inv ≫ (Tₓ).map ιᵣ) := by
  let e₀ := (chartBaseRingIso R e).symm ≪≫ constantRingStalkIso X (j p) (Γ(S, ⊤))
  let e₁ := (chartSourceStalkIso A j p).symm
  have g : e₀.hom ≫ (Tₓ).map (groundStructure f) =
      CommRingCat.ofHom (algebraMap R Aₚ) ≫ e₁.hom := by
    change ((chartBaseRingIso R e).inv ≫ (constantRingStalkIso X (j p) (Γ(S, ⊤))).hom) ≫ _ = _
    rw [Category.assoc]
    change (chartBaseRingIso R e).inv ≫ groundStructureStalk f (j p) =
      CommRingCat.ofHom (algebraMap R Aₚ) ≫ (chartSourceStalkIso A j p).inv
    apply (Iso.inv_comp_eq _).2
    rw [← Category.assoc]
    apply (Iso.eq_comp_inv _).2
    have h := chart_ground_square R A f e j hj p
    simpa only [Category.assoc, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq] using h
  exact (envelopeStalk_isPushout f (j p)).of_iso' e₀ e₁ e₁ (Iso.refl _) g g
    (by simp [e₁]) (by simp [e₁])

include hj in
/-- The actual envelope morphism, on this chart, is isomorphic as an
arrow to localization at the inverse image of the local maximal ideal.
In particular it is not a map defined by choosing unrelated stalk isomorphisms. -/
@[no_expose] def geometricEnvelopeArrowIso :
    Arrow.mk ((stalkFunctor CommRingCat.{u} (j p)).map (envelopeToDiagonalGerms f).hom) ≅
      Arrow.mk (CommRingCat.ofHom (chartEnvelopeToLocalRing R A p)) := by
  let V := (Tₓ).obj (diagonalEnvelopeSheaf f)
  let L : CommRingCat.of Aₚ ⟶ V := (chartSourceStalkIso A j p).inv ≫ (Tₓ).map ιₗ
  let U : CommRingCat.of Aₚ ⟶ V := (chartSourceStalkIso A j p).inv ≫ (Tₓ).map ιᵣ
  let d : R ⟶ CommRingCat.of Aₚ := CommRingCat.ofHom (algebraMap R Aₚ)
  have H : IsPushout d d L U := chartEnvelopePushout R A f e j hj p
  have H' := IsPushout.of_isColimit (CommRingCat.pushoutCoconeIsColimit R Aₚ Aₚ)
  let E := H.isoIsPushout _ _ H'
  let D := diagonalGermLocalRingIso f R A e j hj p
  refine Arrow.isoMk E D ?_
  symm
  change (Tₓ).map (envelopeToDiagonalGerms f) ≫ D.hom = E.hom ≫ _
  apply H.hom_ext
  · have g := affine_retraction_chart_stalk (pullback.diagonal f) (pullback.fst f f)
      (pullback.diagonal_fst f) j (diagonalSquareChart R A f e j hj)
      (CommRingCat.ofHom (S := Envelope R A) includeLeftRingHom) (diagonalSquareChart_fst R A f e j hj)
      (diagonalPrime R A p) p (diagonalPrime_comap_left R A p) (diagonalSquareChart_point R A f e j hj p).symm
    have hL : L ≫ E.hom = CommRingCat.ofHom (includeLeftRingHom : Aₚ →+* Envelope R Aₚ) :=
      H.isColimit.comp_coconePointUniqueUpToIso_hom H'.isColimit WalkingSpan.left
    have hL' : L ≫ (Tₓ).map (envelopeToDiagonalGerms f) = (chartSourceStalkIso A j p).inv ≫ (Tₓ).map
        (diagonalLeftGerm f) := by
      change (_ ≫ _) ≫ _ = _
      rw [Category.assoc, ← (Tₓ).map_comp, left_envelopeToDiagonalGerms]
    rw [← Category.assoc, hL', ← Category.assoc, hL]
    change ((_ ≫ (Tₓ).map (diagonalLeftGerm f)) ≫ D.hom) = _
    rw [Category.assoc]
    change (chartSourceStalkIso A j p).inv ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ = _
    refine (congrArg ((chartSourceStalkIso A j p).inv ≫ ·) g).trans ?_
    rw [Iso.inv_hom_id_assoc]
    exact congrArg CommRingCat.ofHom (chartEnvelopeToLocalRing_left R A p).symm
  · have g := affine_retraction_chart_stalk (pullback.diagonal f) (pullback.snd f f)
      (pullback.diagonal_snd f) j (diagonalSquareChart R A f e j hj)
      (CommRingCat.ofHom (R := A) (S := Envelope R A) includeRight.toRingHom)
      (diagonalSquareChart_snd R A f e j hj) (diagonalPrime R A p) p
      (diagonalPrime_comap_right R A p) (diagonalSquareChart_point R A f e j hj p).symm
    have hU : U ≫ E.hom = CommRingCat.ofHom (includeRight : Aₚ →ₐ[R] Envelope R Aₚ).toRingHom :=
      H.isColimit.comp_coconePointUniqueUpToIso_hom H'.isColimit WalkingSpan.right
    have hU' : U ≫ (Tₓ).map (envelopeToDiagonalGerms f) = (chartSourceStalkIso A j p).inv ≫ (Tₓ).map
        (diagonalRightGerm f) := by
      change (_ ≫ _) ≫ _ = _
      rw [Category.assoc, ← (Tₓ).map_comp, right_envelopeToDiagonalGerms]
    rw [← Category.assoc, hU', ← Category.assoc, hU]
    change ((_ ≫ (Tₓ).map (diagonalRightGerm f)) ≫ D.hom) = _
    rw [Category.assoc]
    change (chartSourceStalkIso A j p).inv ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ = _
    refine (congrArg ((chartSourceStalkIso A j p).inv ≫ ·) g).trans ?_
    rw [Iso.inv_hom_id_assoc]
    exact congrArg CommRingCat.ofHom (chartEnvelopeToLocalRing_right R A p).symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
