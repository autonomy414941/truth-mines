/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.TripleDiagonalGeometry
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.RefinedGysinInterchange
/-! # Computing an ordered double diagonal on its schematic support
When the second test restricts to an isomorphism from the first face to
the square, the last operation is the native diagonal pull. The projection
used to forget the common support is an isomorphism, without assuming that
the entire ambient projection is proper. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {X W : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsSeparated s]
local notation "P" => pullback s s
local notation "sP" => pullback.fst s s ≫ s
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (δ)
variable (f g : W ⟶ pullback s s)
local notation "A" => (I).comap f
local notation "B" => (I).comap g
local notation "iA" => (A).subschemeι
local notation "iB" => (B).subschemeι
local notation "q" => (iB)≫f
local notation "K" => (I).comap (q)
local notation "iK" => (K).subschemeι
local notation "m" => ChangeAmbient.centerMap (q) (I)
local notation "O" => orderedCenterToCommon f (I) g (I)
variable [IsIso ((Scheme.IdealSheafData.comap (Scheme.Hom.ker (pullback.diagonal s)) g).subschemeι ≫ f)]
local instance orderedCenterMapIso : IsIso (m) := (centerCartesian (q) (I)).isIso_snd_of_isIso
def commonDiagIso : pullback (iA) (iB) ≅ X := (O).symm ≪≫ asIso (m) ≪≫ (asIso (δ).toImage).symm
@[reassoc] theorem commonDiagIso_eval : (O).hom ≫ (commonDiagIso s f g).hom = (m)≫inv (δ).toImage := by
  simp [commonDiagIso]
/-- Coordinates on the common support; this expression identifies the map
in the two orders of taking the diagonal. -/
theorem commonDiagIso_eq : (commonDiagIso s f g).hom = pullback.snd (iA) (iB) ≫ (iB)≫f≫pullback.fst s s := by
  apply (cancel_epi (O).hom).mp
  rw [commonDiagIso_eval,orderedCenterToCommon_snd_assoc]
  have hi : inv (δ).toImage = (I).subschemeι ≫ pullback.fst s s := by
    apply (cancel_epi (δ).toImage).mp
    change (δ).toImage ≫ inv (δ).toImage = (δ).toImage ≫ (δ).imageι ≫ pullback.fst s s
    rw [IsIso.hom_inv_id,←Category.assoc,Scheme.Hom.toImage_imageι,pullback.diagonal_fst]
  rw [hi]
  simpa only [Category.assoc] using (congrArg (fun v ↦ v ≫ pullback.fst s s) (centerCartesian (q) (I)).w).symm

variable (w : W ⟶ Spec (.of k))
variable (hw : f ≫ pullback.fst s s ≫ s = w)
include hw in
private theorem bothCentre_over : ((m) ≫ inv (δ).toImage) ≫ s = (iK) ≫ (iB) ≫ w := by
  rw [Category.assoc,image_over,←Category.assoc,←(centerCartesian (q) (I)).w]
  simp only [Category.assoc,hw]
include hw in
theorem commonDiagIso_over : (commonDiagIso s f g).hom ≫ s = pullback.fst (iA) (iB) ≫ (iA) ≫ w := by
  apply (cancel_epi (O).hom).mp
  rw [commonDiagIso_eval_assoc,orderedCenterToCommon_over_assoc]
  exact bothCentre_over s f g w hw

variable [AlgebraicGeometry.IsNoetherian W] [LocallyOfFiniteType w] [QuasiCompact w] [IsSeparated w]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [LocallyOfFiniteType s] [QuasiCompact s]
  [AlgebraicGeometry.IsNoetherian X]
local instance orderedSquareNoeth : AlgebraicGeometry.IsNoetherian (P) := noetherianOverField (sP)
local instance orderedCommonNoeth : AlgebraicGeometry.IsNoetherian (pullback (iA) (iB)) := noetherian_of_immersion (pullback.fst (iA) (iB))
local notation "R" => locallyRegularSequence_diagonal s d
private def lastCentreIso := asIso (m) ≪≫ (asIso (δ).toImage).symm
private theorem lastCentreIso_hom : (lastCentreIso s f g).hom = (m)≫inv (δ).toImage := by
  simp only [lastCentreIso,Iso.trans_hom,asIso_hom,Iso.symm_hom,asIso_inv]
include hw in
private theorem lastCentreIso_over : (lastCentreIso s f g).hom ≫ s = (iK) ≫ (iB) ≫ w := by
  rw [lastCentreIso_hom]
  exact bothCentre_over s f g w hw
private theorem common_last : (O).hom ≫ (commonDiagIso s f g).hom = (lastCentreIso s f g).hom ≫ 𝟙 X := by
  rw [Category.comp_id,lastCentreIso_hom,commonDiagIso_eval]

private theorem last_projection (p : ℤ) (b : ChowGroup (.ofField ((iB)≫w)) (p+d)) :
    properChowPushOver (lastCentreIso s f g).hom s _ (lastCentreIso_over s f g w hw) p
      (refinedGysin (q) (I) d (R) ((iB)≫w) p b) =
    diagonalPull s d p (p+d) rfl
      (properChowPushOver (q) (sP) ((iB)≫w) (by rw [Category.assoc,hw]) (p+d) b) := by
  have hq : (q) ≫ (sP) = (iB)≫w := by rw [Category.assoc,hw]
  have eh : (lastCentreIso s f g).hom ≫ 𝟙 X = (m)≫(asIso (δ).toImage).symm.hom := by
    rw [Category.comp_id,lastCentreIso_hom]; rfl
  have H := proper_gysinOnAt_models (q) (𝟙 (P)) (q) (Category.comp_id _) (I) (I) (K)
    (Scheme.IdealSheafData.comap_id (I)).symm rfl d (R) (sP) ((iB)≫w) hq
    s s (lastCentreIso s f g) (asIso (δ).toImage).symm (lastCentreIso_over s f g w hw) (image_over s)
    (𝟙 X) (Category.id_comp s) (m) (centerCartesian (q) (I)).w.symm eh p (p+d) rfl b
  simpa only [properChowPush_id,AddMonoidHom.id_apply,gysinOnAt_refl,diagonalPull,AddMonoidHom.comp_apply,
    Iso.symm_hom,asIso_inv] using H

private theorem last_transport (p : ℤ) (x : ChowGroup (.ofField ((iK)≫(iB)≫w)) p) :
    properChowPushOver (commonDiagIso s f g).hom s _ (commonDiagIso_over s f g w hw) p
      (properChowPushOver (O).hom _ _ (orderedCenterToCommon_field f (I) g (I) w) p x) =
    properChowPushOver (lastCentreIso s f g).hom s _ (lastCentreIso_over s f g w hw) p x := by
  have C := DFunLike.congr_fun (properSquare (O).hom (commonDiagIso s f g).hom (lastCentreIso s f g).hom
    (𝟙 X) (common_last s f g) _ _ s s (orderedCenterToCommon_field f (I) g (I) w)
    (commonDiagIso_over s f g w hw) (lastCentreIso_over s f g w hw) (Category.id_comp s) p) x
  simpa only [AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] using C

theorem orderedDiag_eval (p n : ℤ) (hn : n=p+d+d) (a : ChowGroup (.ofField w) n) :
    properChowPushOver (commonDiagIso s f g).hom s _ (commonDiagIso_over s f g w hw) p
      (orderedRefinedIntersection f (I) g (I) w d (R) d (R) p n hn a) =
      diagonalPull s d p (p+d) rfl
        (properChowPushOver (q) (sP) ((iB)≫w) (by rw [Category.assoc,hw]) (p+d)
          (gysinOnAt g (I) _ rfl d (R) w (p+d) n hn a)) := by
  let b := gysinOnAt g (I) _ rfl d (R) w (p+d) n hn a
  exact (last_transport s f g w hw p (refinedGysin (q) (I) d (R) ((iB)≫w) p b)).trans
    (last_projection s f g w hw d p b)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
