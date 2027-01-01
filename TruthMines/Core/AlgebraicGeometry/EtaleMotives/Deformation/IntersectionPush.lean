/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperRefinedProduct
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.DiagonalChowIntersection

/-! # From intersections with supports to ordinary intersection
Pushing a refined intersection to its smooth ambient scheme gives the
intersection of the pushed classes. In particular the identity supports recover
ordinary intersection under their canonical fibre-product identification. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable (f : Y ⟶ X) (g : Z ⟶ X) [IsSeparated s]
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (pullback.diagonal s)
local notation "m" => pairTest s f g
local notation "w" => pullback.fst f g ≫ f
local notation "secBase" => pullback.fst f g ≫ f ≫ s
local notation "t" => pullback.fst (f ≫ s) (g ≫ s) ≫ f ≫ s
local notation "v" => pullback.fst s s ≫ s
local notation "C" => Scheme.IdealSheafData.comap (I) (m)
local notation "j" => Scheme.IdealSheafData.subschemeι (C)
local notation "e" => pairCenterIso s f g
local notation "l" => Iso.hom (e) ≫ (w) ≫ Scheme.Hom.toImage (δ)

private theorem pairCenter_diagonal : (e).hom ≫ (w) ≫ (δ) = (j) ≫ (m) := by
  apply pullback.hom_ext
  · simp only [Category.assoc,pullback.diagonal_fst,Category.comp_id,pairTest,pullback.map,pullback.lift_fst,pairCenterIso_fst_assoc]
  · simp only [Category.assoc,pullback.diagonal_snd,Category.comp_id,pairTest,pullback.map,pullback.lift_snd]
    rw [pullback.condition (f:=f) (g:=g),pairCenterIso_snd_assoc]

variable (d : ℕ) [SmoothOfRelativeDimension d s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [IsProper f] [IsProper g]
/-- The ordinary product of the two pushed classes is the direct image of
their intersection on the schematic fibre product. No transversality or
reducedness hypotheses are made. -/
theorem refinedIntersection_push_to_ambient (p q : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (v)
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField (g ≫ s)
    letI := noetherianOverField (secBase)
    ∀ (a : ChowGroup (.ofField (f ≫ s)) p) (b : ChowGroup (.ofField (g ≫ s)) q),
    properChowPushOver (w) s (secBase) (Category.assoc _ _ _) (p+q-d) (refinedIntersection s f g d p q a b) =
      intersection s d p q (properChowPush f s p a) (properChowPush g s q b) := by
  let := noetherianOverField s
  let := noetherianOverField (v)
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField (g ≫ s)
  let := noetherianOverField (secBase)
  let := noetherianOverField (t)
  let := noetherian_of_immersion (I).subschemeι
  let := noetherian_of_immersion (j)
  have hm : IsProper (m) := MorphismProperty.pullbackMap (P:=(@IsProper : MorphismProperty Scheme.{u}))
    (inferInstanceAs (IsProper f)) (inferInstanceAs (IsProper g)) (rfl : f ≫ s = f ≫ s) (rfl : g ≫ s = g ≫ s)
  intro a b
  have ht : (m) ≫ (v) = (t) := by simp [pairTest,pullback.map]
  have hw : (l) ≫ (I).subschemeι = (j) ≫ (m) := by
    change ((e).hom ≫ (w) ≫ (δ).toImage) ≫ (δ).imageι = _
    simpa only [Category.assoc,Scheme.Hom.toImage_imageι] using pairCenter_diagonal s f g
  have sq : (e).hom ≫ (w) = (l) ≫ (asIso (δ).toImage).symm.hom := by simp
  have H := proper_gysinOnAt_models (m) (𝟙 _) (m) (Category.comp_id _) (I) (I) (C)
    (Scheme.IdealSheafData.comap_id (I)).symm rfl d (locallyRegularSequence_diagonal s d)
    (v) (t) ht (secBase) s (e) (asIso (δ).toImage).symm (pairCenterIso_over s f g) (image_over s)
    (w) (Category.assoc _ _ _) (l) hw sq (p+q-d) (p+q) (by omega) (chowExterior (f ≫ s) (g ≫ s) p q a b)
  have E := chowExterior_proper_push (f ≫ s) (g ≫ s) s s f g rfl rfl p q a b
  exact H.trans (congrArg (diagonalPull s d (p+q-d) (p+q) (by omega)) E)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
