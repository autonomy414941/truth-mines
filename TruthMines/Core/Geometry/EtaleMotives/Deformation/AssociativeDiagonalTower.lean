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
theorem tripleFirstThird_overField : (b)≫(t)=(w) := by simp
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
def cutFirstFace (p n : ℤ) (hn : n=p+d) : ChowGroup (.ofField (w)) n →+ ChowGroup (.ofField (t)) p :=
  (properChowPushOver ((iA)≫(b)) (t) _ (by simp) p).comp (gysinOnAt (a) (I) _ rfl d (R) (w) p n hn)
def cutOtherFace (p n : ℤ) (hn : n=p+d) : ChowGroup (.ofField (w)) n →+ ChowGroup (.ofField (t)) p :=
  (properChowPushOver ((iB)≫(a)) (t) _ (Category.assoc ..) p).comp (gysinOnAt (b) (I) _ rfl d (R) (w) p n hn)

/-- Interchange after identifying the common support with X, not after a
possibly nonproper ambient projection. -/
@[no_expose] def diagonalTower_interchange (p n : ℤ) (hn : n=p+d+d) (c : ChowGroup (.ofField (w)) n) :=
  commonEvaluations_agree (a) (I) (b) (I) (w) s d (R) d (R) p n hn hn
    (commonDiagIso s (a) (b)).hom (commonDiagIso_over s (a) (b) (w) rfl)
    (commonDiagIso s (b) (a)).hom (commonDiagIso_over s (b) (a) (w) (tripleFirstThird_overField s))
    (common_flip s) c (orderedDiag_eval s (a) (b) (w) rfl d p n hn (cutOtherFace s d (p+d) n hn) rfl c)
    (orderedDiag_eval s (b) (a) (w) (tripleFirstThird_overField s) d p n hn (cutFirstFace s d (p+d) n hn) rfl c)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
