module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalEnvelopeMultiplication
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricBarBaseChange
public import Mathlib.CategoryTheory.Sites.Equivalence

/-! # The geometric tensor-envelope ring really is a sheafification

The ordinary-open presheaf coproduct is formed before imposing the sheaf
condition. Its sheafification, not its raw sections, is the geometric
coproduct over the constant sheaf. The comparison preserves both factors.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

local instance (Z : TopCat.{u}) : HasPushouts (TopCat.Sheaf CommRingCat.{u} Z) :=
  inferInstanceAs (HasPushouts (Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}))

abbrev ringSheafify (X : Scheme.{u}) :=
  presheafToSheaf (Opens.grothendieckTopology X) CommRingCat.{u}

abbrev ringSheafAdj (X : Scheme.{u}) :=
  sheafificationAdjunction (Opens.grothendieckTopology X) CommRingCat.{u}

/-- Ground scalars as a map out of the constant presheaf; the adjoint is
the true ground-cover map used by the geometric tensor envelope. -/
def ordinaryGroundPresheaf :
    (Functor.const (Opens X)ᵒᵖ).obj (Γ(S, ⊤)) ⟶ X.presheaf :=
  ((ringSheafAdj X).homEquiv _ _) (groundStructure f)

/-- At every open this is restriction of the original scheme morphism
on sections, including the empty open. -/
theorem ordinaryGroundPresheaf_app (U : Opens X) :
    (ordinaryGroundPresheaf f).app (op U) = f.appLE ⊤ U (by simp) := by
  let e : op (⊤ : Opens X) ⟶ op U := (homOfLE le_top).op
  have h := (ordinaryGroundPresheaf f).naturality e
  change 𝟙 _ ≫ _ = (ordinaryGroundPresheaf f).app (op ⊤) ≫ X.presheaf.map e at h
  rw [Category.id_comp] at h
  rw [h]
  have he : (ordinaryGroundPresheaf f).app (op ⊤) = f.appTop := by
    let J := Opens.grothendieckTopology X
    let t := isTerminalTop (α := Opens X)
    let k := Γ(S, ⊤)
    have hunit : (constantSheafAdj J CommRingCat.{u} t).unit.app k =
        (toSheafify J ((Functor.const (Opens X)ᵒᵖ).obj k)).app (op ⊤) := by
      change ((constantPresheafAdj CommRingCat t).comp (sheafificationAdjunction J CommRingCat)).unit.app _ = _
      simp [Adjunction.comp_unit_app]
    have ht := groundStructure_unit f
    rw [hunit] at ht
    rw [ordinaryGroundPresheaf, Adjunction.homEquiv_unit, NatTrans.comp_app]
    change (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj (Γ(S, ⊤)))).app (op ⊤) ≫
      (groundStructure f).hom.app (op ⊤) = f.appTop
    simpa only [J, k] using ht
  rw [he, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact f.appLE_map (U := ⊤) (V := ⊤) (by simp) e

abbrev ordinaryEnvelopePresheaf := pushout (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f)

abbrev structureCounit (X : Scheme.{u}) := (ringSheafAdj X).counit.app X.sheaf

theorem ordinaryGroundPresheaf_adj :
    (ringSheafify X).map (ordinaryGroundPresheaf f) ≫ structureCounit X = groundStructure f :=
  ((ringSheafAdj X).homEquiv _ _).symm_apply_apply _

/-- Sheafification turns the section-ring coproduct into the coproduct
over the constant sheaf, with the two true structure-sheaf inclusions. -/
theorem ordinaryEnvelopeSheafifiedPushout :
    IsPushout (groundStructure f) (groundStructure f)
      (inv (structureCounit X) ≫ (ringSheafify X).map (pushout.inl (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f)))
      (inv (structureCounit X) ≫ (ringSheafify X).map (pushout.inr (ordinaryGroundPresheaf f) (ordinaryGroundPresheaf f))) := by
  let g := ordinaryGroundPresheaf f
  let h := (IsPushout.of_hasPushout g g).map (ringSheafify X)
  apply h.of_iso (Iso.refl _) (asIso (structureCounit X)) (asIso (structureCounit X)) (Iso.refl _)
  · simpa only [asIso_hom, Iso.refl_hom, Category.id_comp] using ordinaryGroundPresheaf_adj f
  · simpa only [asIso_hom, Iso.refl_hom, Category.id_comp] using ordinaryGroundPresheaf_adj f
  · simp [g]
  · simp [g]

/-- Canonical comparison between sheafification and the geometric envelope. -/
def ordinaryEnvelopeRingIso :
    (ringSheafify X).obj (ordinaryEnvelopePresheaf f) ≅ diagonalEnvelopeSheaf f :=
  (ordinaryEnvelopeSheafifiedPushout f).isoPushout

/-- The raw presheaf comparison is locally bijective, not generally an
isomorphism on the section ring of every open. -/
def ordinaryEnvelopeUnit : ordinaryEnvelopePresheaf f ⟶ (diagonalEnvelopeSheaf f).obj :=
  ((ringSheafAdj X).homEquiv _ _) (ordinaryEnvelopeRingIso f).hom

theorem ordinaryEnvelopeUnit_local : (Opens.grothendieckTopology X).W (ordinaryEnvelopeUnit f) := by
  let J := Opens.grothendieckTopology X
  change J.W ((ringSheafAdj X).homEquiv _ _ (ordinaryEnvelopeRingIso f).hom)
  rw [Adjunction.homEquiv_unit]
  exact J.W.comp_mem _ _ (J.W_toSheafify _) (J.W.of_isIso _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
