/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.OrderedDiagonalEvaluation
/-! # Interchanging the two diagonal cuts of a triple product -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsSeparated s]
local notation "XX" => pullback s s
local notation "f₁" => pullback.fst s s
local notation "t" => (f₁)≫s
local notation "a" => pullback.fst (t) s
local notation "b" => tripleFlip s ≫ (a)
local notation "w" => (a)≫(t)
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (δ)
local notation "A" => (I).comap (a)
local notation "B" => (I).comap (b)
local notation "iA" => (A).subschemeι
local notation "iB" => (B).subschemeι
local notation "τ" => (pullbackSymmetry (iA) (iB)).hom
private theorem firstThird_over : (b)≫(t)=(w) := by simp
private theorem flip_over : tripleFlip s ≫ (w)=(w) := by simp
private theorem common_flip :
    (τ)≫(commonDiagIso s (b) (a)).hom = (commonDiagIso s (a) (b)).hom := by
  rw [commonDiagIso_eq,commonDiagIso_eq,pullbackSymmetry_hom_comp_snd_assoc]
  simp only [Category.assoc,tripleFlip_pair_assoc,firstThird_fst]
  exact pullback.condition_assoc _
variable (d : ℕ) [SmoothOfRelativeDimension d s] [LocallyOfFiniteType s] [QuasiCompact s]
  [AlgebraicGeometry.IsNoetherian X]
local instance towerSqNoeth : AlgebraicGeometry.IsNoetherian (XX) := noetherianOverField (t)
local instance towerTripleNoeth : AlgebraicGeometry.IsNoetherian (pullback (t) s) := noetherianOverField (w)
local instance towerCommonNoeth : AlgebraicGeometry.IsNoetherian (pullback (iA) (iB)) := noetherian_of_immersion (pullback.fst (iA) (iB))
local instance towerOtherCommonNoeth : AlgebraicGeometry.IsNoetherian (pullback (iB) (iA)) := noetherian_of_immersion (pullback.fst (iB) (iA))
local notation "R" => locallyRegularSequence_diagonal s d
local notation "sAB" => pullback.fst (iA) (iB)≫(iA)≫(w)
local notation "sBA" => pullback.fst (iB) (iA)≫(iB)≫(w)
private theorem iB_over : ((iB)≫(a))≫(t)=(iB)≫(w) := Category.assoc ..
private theorem iA_over : ((iA)≫(b))≫(t)=(iA)≫(w) := by rw [Category.assoc,firstThird_over]
/-- Interchange after identifying the common support with X, not after a
possibly nonproper ambient projection. -/
theorem diagonalTower_interchange (p n : ℤ) (hn : n=p+d+d) (c : ChowGroup (.ofField (w)) n) :
    diagonalPull s d p (p+d) rfl
      (properChowPushOver ((iB)≫(a)) (t) _ (iB_over s) (p+d)
        (gysinOnAt (b) (I) _ rfl d (R) (w) (p+d) n hn c)) =
    diagonalPull s d p (p+d) rfl
      (properChowPushOver ((iA)≫(b)) (t) _ (iA_over s) (p+d)
        (gysinOnAt (a) (I) _ rfl d (R) (w) (p+d) n hn c)) := by
  rw [←orderedDiag_eval s (a) (b) (w) rfl d p n hn c,
      ←orderedDiag_eval s (b) (a) (w) (firstThird_over s) d p n hn c]
  let v := (commonDiagIso s (a) (b)).hom
  let v' := (commonDiagIso s (b) (a)).hom
  have H := refinedGysin_commute (w) (a) (I) d (R) (b) (I) d (R) p n hn c
  have sq := DFunLike.congr_fun (properSquare (τ) v' v (𝟙 X)
    ((common_flip s).trans (Category.comp_id _).symm) (sAB) (sBA) s s
    (supportSwap_field (w) (a) (I) (b) (I)) (commonDiagIso_over s (b) (a) (w) (firstThird_over s))
    (commonDiagIso_over s (a) (b) (w) rfl) (Category.id_comp _) p)
    (orderedRefinedIntersection (a) (I) (b) (I) (w) d (R) d (R) p n hn c)
  simp only [AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] at sq
  exact sq.symm.trans (congrArg (properChowPushOver v' s (sBA) (commonDiagIso_over s (b) (a) (w) (firstThird_over s)) p) H)
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
