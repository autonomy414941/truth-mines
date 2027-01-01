/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.OrderedGysinEvaluation
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TripleDiagonalGeometry
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GeometricDiagonalTransport
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysinInterchange
/-! # Computing an ordered double diagonal on its schematic support
When the second test restricts to an isomorphism from the first face to
the square, the last operation is the native diagonal pull. The projection
used to forget the common support is an isomorphism, without assuming that
the entire ambient projection is proper. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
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

variable [_root_.AlgebraicGeometry.IsNoetherian W] [LocallyOfFiniteType w] [QuasiCompact w] [IsSeparated w]
variable (d : ℕ) [SmoothOfRelativeDimension d s] [LocallyOfFiniteType s] [QuasiCompact s]
  [_root_.AlgebraicGeometry.IsNoetherian X]
attribute [local instance] squareNoetherian
local instance orderedCommonNoeth : _root_.AlgebraicGeometry.IsNoetherian (pullback (iA) (iB)) := noetherian_of_immersion (pullback.fst (iA) (iB))
local notation "R" => locallyRegularSequence_diagonal s d
private def lastCentreIso := asIso (m) ≪≫ (asIso (δ).toImage).symm
private theorem lastCentreIso_hom : (lastCentreIso s f g).hom = (m)≫inv (δ).toImage := by
  simp only [lastCentreIso,Iso.trans_hom,asIso_hom,Iso.symm_hom,asIso_inv]
include hw in
private theorem lastCentreIso_over : (lastCentreIso s f g).hom ≫ s = (iK) ≫ (iB) ≫ w := by
  rw [lastCentreIso_hom]
  exact bothCentre_over s f g w hw
/-- The ordered common-support pull evaluated on the original smooth scheme
agrees with applying the second genuine diagonal to the image of the first. -/
@[no_expose] def orderedDiag_eval (p n : ℤ) (hn : n=p+d+d)
    (G : ChowGroup (.ofField w) n →+ ChowGroup (.ofField (sP)) (p+d))
    (hG : G=(properChowPushOver (q) (sP) ((iB)≫w) (by rw [Category.assoc,hw]) (p+d)).comp
      (gysinOnAt g (I) _ rfl d (R) w (p+d) n hn)) (a : ChowGroup (.ofField w) n) :=
  orderedGysin_commonModel f (I) g (I) w d (R) d (R) p n hn (sP) s
    (by rw [Category.assoc,hw]) (commonDiagIso s f g).hom (commonDiagIso_over s f g w hw)
    (lastCentreIso s f g).hom (lastCentreIso_over s f g w hw) (inv (δ).toImage) (image_over s)
    (by rw [commonDiagIso_eval,lastCentreIso_hom]) (lastCentreIso_hom s f g).symm
    (diagonalPull s d p (p+d) rfl) (centerEvaluationHom s d p) G hG a

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
