/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SmoothGeometricDiagonal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GradedRefinedGysin
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowExterior

/-! # The actual fibre-product support of a refined intersection
For two arbitrary schemes over a smooth target, the inverse image of
its diagonal in the product over the field *is* their fibre product
over that target. Nilpotent structure is retained in this identification. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y Z : Scheme.{u}} (s : X ⟶ Spec (.of k))
variable (f : Y ⟶ X) (g : Z ⟶ X) [IsSeparated s]
local notation "D" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (pullback.diagonal s)
local notation "T" => pullback (f ≫ s) (g ≫ s)
local notation "B" => pullback f g
local notation "t" => pullback.fst (f ≫ s) (g ≫ s) ≫ f ≫ s
local notation "b" => pullback.fst f g ≫ f ≫ s

/-- The map which tests the diagonal with both structure morphisms. -/
abbrev pairTest : (T) ⟶ pullback s s :=
  pullback.map (f ≫ s) (g ≫ s) s s f g (𝟙 _) (Category.comp_id _) (Category.comp_id _)
local notation "m" => pairTest s f g
local notation "J" => Scheme.IdealSheafData.comap (I) (m)
local notation "j" => Scheme.IdealSheafData.subschemeι (J)

theorem pairCenterCartesian :
    IsPullback (j) (ChangeAmbient.centerMap (m) (I) ≫ inv (D).toImage) (m) (D) := by
  have w : inv (D).toImage ≫ (D) = (D).imageι :=
    (congrArg (inv (D).toImage ≫ ·) (D).toImage_imageι.symm).trans (IsIso.inv_hom_id_assoc _ _)
  have q : IsPullback (I).subschemeι (inv (D).toImage) (𝟙 _) (D) :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans w.symm⟩
  simpa only [Category.comp_id] using (centerCartesian (m) (I)).paste_vert q

/-- The scheme-theoretic centre, canonically as the genuine product over X. -/
def pairCenterIso : (J).subscheme ≅ (B) :=
  (pairCenterCartesian s f g).flip.isoPullback ≪≫ pullbackDiagonalMapIdIso f g s

@[reassoc] theorem pairCenterIso_fst :
    (pairCenterIso s f g).hom ≫ pullback.fst f g = (j) ≫ pullback.fst (f ≫ s) (g ≫ s) := by
  dsimp only [pairCenterIso,Iso.trans_hom]
  rw [Category.assoc,pullbackDiagonalMapIdIso_hom_fst,←Category.assoc,
    (pairCenterCartesian s f g).flip.isoPullback_hom_snd]

@[reassoc] theorem pairCenterIso_snd :
    (pairCenterIso s f g).hom ≫ pullback.snd f g = (j) ≫ pullback.snd (f ≫ s) (g ≫ s) := by
  dsimp only [pairCenterIso,Iso.trans_hom]
  rw [Category.assoc,pullbackDiagonalMapIdIso_hom_snd,←Category.assoc,
    (pairCenterCartesian s f g).flip.isoPullback_hom_snd]

theorem pairCenterIso_over : (pairCenterIso s f g).hom ≫ (b) = (j) ≫ (t) := by
  rw [pairCenterIso_fst_assoc]

variable (d : ℕ) [SmoothOfRelativeDimension d s] [LocallyOfFiniteType s] [QuasiCompact s]
variable [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
variable [LocallyOfFiniteType g] [QuasiCompact g] [IsSeparated g]

/-- Fulton, Definition 8.1, or Stacks §42.62, with supports in the actual
fibre product. The morphisms of the two factors need not be flat, proper,
closed, or dimensionally transverse. -/
def refinedIntersection (p q : ℤ) :
    letI := noetherianOverField (f ≫ s)
    letI := noetherianOverField (g ≫ s)
    letI := noetherianOverField (b)
    ChowGroup (.ofField (f ≫ s)) p →+ ChowGroup (.ofField (g ≫ s)) q →+
      ChowGroup (.ofField (b)) (p+q-d) := by
  let := noetherianOverField (f ≫ s)
  let := noetherianOverField (g ≫ s)
  let := noetherianOverField (t)
  let := noetherianOverField (b)
  let := noetherian_of_immersion (j)
  let H := gysinOnAt (m) (I) (J) rfl d (locallyRegularSequence_diagonal s d) (t)
    (p+q-d) (p+q) (by omega)
  let P := properChowPushOver (pairCenterIso s f g).hom (b) ((j) ≫ (t))
    (pairCenterIso_over s f g) (p+q-d)
  exact (AddMonoidHom.compHom (P.comp H)).comp (chowExterior (f ≫ s) (g ≫ s) p q)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
