/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperTestComparison
/-! # The refined Gysin map commutes with arbitrary proper pushforward
Fulton, Intersection Theory, Theorem 6.2(a). For the same regular closed immersion, test
schemes may be singular and nonreduced, and the proper map between them need not be flat. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k]
theorem properPushOver_congr {A D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian D]
    {u v : A ⟶ D} [IsProper u] [IsProper v] (e : u = v)
    (t : D ⟶ Spec (.of k)) [LocallyOfFiniteType t] (s : A ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (hu : u ≫ t = s) (hv : v ≫ t = s) (p : ℤ) :
    properChowPushOver u t s hu p = properChowPushOver v t s hv p := by subst v; rfl

theorem properComp {A B C : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian C]
    (i : A ⟶ B) (j : B ⟶ C) [IsProper i] [IsProper j]
    (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a] (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (c : C ⟶ Spec (.of k)) [LocallyOfFiniteType c] (hi : i ≫ b = a) (hj : j ≫ c = b)
    (ht : (i ≫ j) ≫ c = a) (p : ℤ) :
    (properChowPushOver j c b hj p).comp (properChowPushOver i b a hi p) =
      properChowPushOver (i ≫ j) c a ht p := by
  subst b
  subst a
  exact properChowPush_comp i j c p

theorem properSquare {A B C D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian A]
    [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]
    (i : A ⟶ B) (j : B ⟶ D) (l : A ⟶ C) (m : C ⟶ D)
    [IsProper i] [IsProper j] [IsProper l] [IsProper m] (sq : i ≫ j = l ≫ m)
    (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a] (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    (c : C ⟶ Spec (.of k)) [LocallyOfFiniteType c] (d : D ⟶ Spec (.of k)) [LocallyOfFiniteType d]
    (hi : i ≫ b = a) (hj : j ≫ d = b) (hl : l ≫ c = a) (hm : m ≫ d = c) (p : ℤ) :
    (properChowPushOver j d b hj p).comp (properChowPushOver i b a hi p) =
      (properChowPushOver m d c hm p).comp (properChowPushOver l c a hl p) := by
  have e : (i ≫ j) ≫ d = a := by rw [Category.assoc,hj,hi]
  have e' : (l ≫ m) ≫ d = a := by rw [Category.assoc,hm,hl]
  rw [properComp i j a b d hi hj e,properComp l m a c d hl hm e']
  exact properPushOver_congr sq d a e e' p

theorem properFlatOver {P T Y X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian P]
    [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian X]
    (l : P ⟶ T) (q : P ⟶ Y) (t : T ⟶ X) (i : Y ⟶ X)
    [IsProper l] [IsProper i] [Flat q] [Flat t] [LocallyOfFiniteType q] [LocallyOfFiniteType t]
    [QuasiCompact q] [QuasiCompact t] (sq : IsPullback l q t i)
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (v : Y ⟶ Spec (.of k)) [LocallyOfFiniteType v]
    (e : i ≫ s = v) (e' : l ≫ t ≫ s = q ≫ v)
    {r : ℕ} (hq : FibersOfPureDimension q r) (ht : FibersOfPureDimension t r) (p : ℤ) :
    (properChowPushOver l (t ≫ s) (q ≫ v) e' (p+r)).comp (chowFlatPull q v hq p) =
    (chowFlatPull t s ht p).comp (properChowPushOver i s v e p) := by
  subst v
  apply ChowGroup.hom_ext
  intro a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change nativePushHom l (CycleDimensionFunction.ofField (q ≫ i ≫ s)).dim _ (fiberPullCycle q a.val) = _
  rw [←ofField_congr (sq.w_assoc s)]
  exact properFlat_cycle_square sq s a.val

variable {X Y Z : Scheme.{u}} (g : Z ⟶ Y) [IsProper g] (f : Y ⟶ X) (I : X.IdealSheafData)
variable (r : ℕ) (h : LocallyRegularSequence I r) (s : Y ⟶ Spec (.of k))
variable [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian Z]
variable [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
local notation "J" => I.comap f
local notation "K" => I.comap (g ≫ f)
local notation "e" => refinedConeEmbedding f I r h
local notation "e'" => refinedConeEmbedding (g ≫ f) I r h
local notation "π" => pulledNormalProjection f I r h
local notation "π'" => pulledNormalProjection (g ≫ f) I r h
local notation "c" => testConeMap g f I
local notation "b" => testBundleMap g f I r h
local notation "w" => testCenterMap g f I
local notation "sW" => Scheme.IdealSheafData.subschemeι (J) ≫ s
local notation "sW'" => Scheme.IdealSheafData.subschemeι (K) ≫ g ≫ s
local notation "sC" => globalConeInclusion (J) ≫ globalToOriginal (J) ≫ s
local notation "sC'" => globalConeInclusion (K) ≫ globalToOriginal (K) ≫ g ≫ s

/-- Covariance of the genuine degree-lowering Gysin maps under an arbitrary proper
map of test schemes. The target test is separated and of finite type over the field,
as in the vector-bundle homotopy equivalence. No test regularity or Tor-independence is assumed. -/
theorem refinedGysin_proper (p : ℤ) (a : ChowGroup (.ofField (g ≫ s)) (p+r)) :
    properChowPushOver (w) (sW) (sW') (testCenter_field g f I s) p
      (refinedGysin (g ≫ f) I r h (g ≫ s) p a) =
    refinedGysin f I r h s p (properChowPush g s (p+r) a) := by
  apply (eq_refinedGysin_iff f I r h s p _ _).mpr
  let u := refinedGysin (g ≫ f) I r h (g ≫ s) p a
  let a' := specializationToNormalCone (g ≫ s) (K) (p+r) a
  have F := DFunLike.congr_fun (properFlatOver (b) (π') (π) (w) (testBundle_cartesian g f I r h)
    (sW) (sW') (testCenter_field g f I s) (testBundle_field g f I s r h)
    (VectorTotalSpace.pureFibers _ r (pulledFrames (g ≫ f) I r h))
    (VectorTotalSpace.pureFibers _ r (pulledFrames f I r h)) p) u
  have G := DFunLike.congr_fun (properSquare (e') (b) (c) (e) (testBundle_embedding g f I r h)
    (sC') ((π') ≫ sW') (sC) ((π) ≫ sW)
    (refinedConeEmbedding_over_field (g ≫ f) I r h (g ≫ s)) (testBundle_field g f I s r h)
    (testCone_field g f I s) (refinedConeEmbedding_over_field f I r h s) (p+r)) a'
  simp only [AddMonoidHom.comp_apply] at F G
  rw [←F]
  change properChowPushOver (b) _ _ _ _ (chowFlatPull (π') (sW') _ p
    (refinedGysin (g ≫ f) I r h (g ≫ s) p a)) = _
  rw [flatPull_refinedGysin]
  change properChowPushOver (b) ((π) ≫ sW) ((π') ≫ sW') (testBundle_field g f I s r h) (p+r)
    (properChowPushOver (e') ((π') ≫ sW') (sC') (refinedConeEmbedding_over_field (g ≫ f) I r h (g ≫ s)) (p+r) a') = _
  rw [G]
  dsimp only [a']
  rw [testCone_specialization]
  rfl

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
