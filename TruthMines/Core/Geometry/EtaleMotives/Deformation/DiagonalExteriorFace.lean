/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.AssociativeDiagonalTower
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ExteriorModelGysin
/-! # The first diagonal cut of a triple exterior class -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChangeAmbient ChowPush
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
  (d : ℕ) [SmoothOfRelativeDimension d s] [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
  [AlgebraicGeometry.IsNoetherian X]
local notation "XX" => pullback s s
local notation "F" => pullback.fst s s
local notation "G" => pullback.snd s s
local notation "t" => (F)≫s
local notation "a" => pullback.fst (t) s
local notation "b" => tripleFlip s ≫ (a)
local notation "w" => (a)≫(t)
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (δ)
local notation "A" => (I).comap (a)
local notation "B" => (I).comap (b)
local notation "iA" => (A).subschemeι
local notation "iB" => (B).subschemeι
local notation "R" => locallyRegularSequence_diagonal s d
local instance diagExtPairNoeth : AlgebraicGeometry.IsNoetherian (XX) := noetherianOverField (t)
local instance diagExtTripleNoeth : AlgebraicGeometry.IsNoetherian (pullback (t) s) := noetherianOverField (w)
def cutFirstFace (p n : ℤ) (hn : n=p+d) : ChowGroup (.ofField (w)) n →+ ChowGroup (.ofField (t)) p :=
  (properChowPushOver ((iA)≫(b)) (t) _ (by simp) p).comp (gysinOnAt (a) (I) _ rfl d (R) (w) p n hn)
def cutOtherFace (p n : ℤ) (hn : n=p+d) : ChowGroup (.ofField (w)) n →+ ChowGroup (.ofField (t)) p :=
  (properChowPushOver ((iB)≫(a)) (t) _ (Category.assoc ..) p).comp (gysinOnAt (b) (I) _ rfl d (R) (w) p n hn)

/-- On the first face of the triple product, the last factor is carried along. -/
@[no_expose] def cutFirstFace_exterior (p q i n : ℤ) (hi : i=p+q) (hn : n=i+d) (x : ChowGroup (.ofField (t)) (p+d)) (y : ChowGroup (.ofField s) q) :=
  exteriorGysin_evaluation (t) s (𝟙 (XX)) (I) (I) (I).comap_id.symm d (R) s (F) (inv (δ).toImage)
    (diagonalImage_fst s).symm (image_over s) (a) (Category.comp_id _).symm ((iA)≫(b))
    (by simp) (by simp) (by simp) p q i n hi hn
    (cutFirstFace s d i n hn) (diagonalPull s d p (p+d) rfl)
    rfl (centerEvaluationHom s d p) x y

/-- Moving the test by the involution moves the first face to the other one. -/
theorem cutOtherFace_via_flip (p n : ℤ) (hn : n=p+d) (x : ChowGroup (.ofField (w)) n) :
    cutOtherFace s d p n hn x =
      cutFirstFace s d p n hn (properChowPushOver (tripleFlip s) (w) (w) (by simp) n x) := by
  let e := asIso ((iB)≫(a))
  let e' := asIso ((iA)≫(b))
  let j := testCenterMap (tripleFlip s) (a) (I)
  have : IsIso j := (testCenter_cartesian (tripleFlip s) (a) (I)).isIso_snd_of_isIso
  have eq : e.hom ≫ 𝟙 (XX) = j ≫ e'.hom := by
    simp only [e,e',asIso_hom,Category.comp_id]
    rw [←Category.assoc,testCenter_ambient,Category.assoc,tripleFlip_pair,tripleFlip_third]
  have H := proper_gysinOnAt_models (tripleFlip s) (a) (b) rfl (I) (A) (B) rfl rfl d (R)
    (w) (w) (by simp) (t) (t) e e' (Category.assoc ..) (by simp [e']) (𝟙 (XX)) (Category.id_comp _)
    j (testCenter_ambient _ _ _) eq p n hn x
  simpa only [e,e',asIso_hom,cutOtherFace,cutFirstFace,AddMonoidHom.comp_apply,properChowPush_id,AddMonoidHom.id_apply] using H
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
