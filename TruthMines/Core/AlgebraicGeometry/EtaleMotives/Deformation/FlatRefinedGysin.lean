/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FlatTestComparison
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.FlatSpecialization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ProperTestComparison
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperFlatChowSquare

/-! # Flat covariance of the integral refined Gysin operation -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k]
attribute [local instance] morphism_flat morphism_lft morphism_qc coneMap_flat coneMap_lft coneMap_qc
attribute [local instance] testCenter_flat testCenter_lft testCenter_qc testCone_flat testCone_lft testCone_qc
  testBundle_flat testBundle_lft testBundle_qc
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian

private theorem flatSquareProjection {A B C D : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]
    (b : A ⟶ B) (π' : A ⟶ C) (π : B ⟶ D) (c : C ⟶ D)
    [LocallyOfFiniteType b] [QuasiCompact b] [Flat b] [LocallyOfFiniteType c] [QuasiCompact c] [Flat c]
    [LocallyOfFiniteType π'] [QuasiCompact π'] [Flat π'] [LocallyOfFiniteType π] [QuasiCompact π] [Flat π]
    (sq : b ≫ π = π' ≫ c) (s : D ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (t : C ⟶ Spec (.of k)) [LocallyOfFiniteType t] (hc : c ≫ s = t) (hb : b ≫ π ≫ s = π' ≫ t)
    {d r : ℕ} (hbd : FibersOfPureDimension b d) (hcd : FibersOfPureDimension c d)
    (hr : FibersOfPureDimension π r) (hr' : FibersOfPureDimension π' r) (p : ℤ) :
    (chowFlatPull π' t hr' (p+d)).comp (fieldFlatChowPull c s t hc hcd p (p+d) rfl) =
    (fieldFlatChowPull b (π ≫ s) (π' ≫ t) hb hbd (p+r) ((p+d)+r) (by omega)).comp (chowFlatPull π s hr p) := by
  apply ChowGroup.hom_ext
  intro a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change fiberPullCycle π' (fiberPullCycle c a.val) = fiberPullCycle b (fiberPullCycle π a.val)
  exact (fiberPullCycle_comp_of_square b π π' c sq a.val).symm

private theorem flatSquareEmbedded {A B C D : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian A] [_root_.AlgebraicGeometry.IsNoetherian B] [_root_.AlgebraicGeometry.IsNoetherian C] [_root_.AlgebraicGeometry.IsNoetherian D]
    (i' : A ⟶ B) (c : A ⟶ C) (b : B ⟶ D) (i : C ⟶ D)
    [LocallyOfFiniteType b] [QuasiCompact b] [Flat b] [LocallyOfFiniteType c] [QuasiCompact c] [Flat c]
    [IsProper i] [IsProper i'] (sq : IsPullback i' c b i)
    (sa : A ⟶ Spec (.of k)) [LocallyOfFiniteType sa] (sb : B ⟶ Spec (.of k)) [LocallyOfFiniteType sb]
    (sc : C ⟶ Spec (.of k)) [LocallyOfFiniteType sc] (sd : D ⟶ Spec (.of k)) [LocallyOfFiniteType sd]
    (hi' : i' ≫ sb = sa) (hc : c ≫ sc = sa) (hb : b ≫ sd = sb) (hi : i ≫ sd = sc)
    {d : ℕ} (hcd : FibersOfPureDimension c d) (hbd : FibersOfPureDimension b d)
    (p q : ℤ) (e : q=p+d) :
    (fieldFlatChowPull b sd sb hb hbd p q e).comp (properChowPushOver i sd sc hi p) =
    (properChowPushOver i' sb sa hi' q).comp (fieldFlatChowPull c sc sa hc hcd p q e) := by
  subst sb; subst sc; subst sa; subst q
  exact (properFlat_chow_square sq sd hbd p).symm

variable {X Y Z : Scheme.{u}} (g : Z ⟶ Y) [Flat g] [LocallyOfFiniteType g] [QuasiCompact g]
variable (f : Y ⟶ X) (I : X.IdealSheafData) (r : ℕ) (h : LocallyRegularSequence I r)
variable [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]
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

private theorem specialization_flat_model (P : Z.IdealSheafData) (hP : P=(J).comap g)
    (t : globalNormalCone P ⟶ globalNormalCone (J)) [LocallyOfFiniteType t] [QuasiCompact t] [Flat t]
    (ht : t ≫ (sC) = globalConeInclusion P ≫ globalToOriginal P ≫ g ≫ s)
    (hm : t = eqToHom (congrArg globalNormalCone hP) ≫ coneMap g (J))
    {d : ℕ} (hd : FibersOfPureDimension g d) (htd : FibersOfPureDimension t d)
    (p q : ℤ) (eq : q=p+d) (a : ChowGroup (.ofField s) p) :
    fieldFlatChowPull t (sC) _ ht htd p q eq (specializationToNormalCone s (J) p a) =
    specializationToNormalCone (g ≫ s) P q (fieldFlatChowPull g s _ rfl hd p q eq a) := by
  subst t; subst P; subst q
  simpa only [eqToHom_refl,Category.id_comp] using specializationToNormalCone_flat g s (J) hd p a

private theorem testCone_specialization_flat {d : ℕ} (hd : FibersOfPureDimension g d) (p q : ℤ) (eq : q=p+d)
    (a : ChowGroup (.ofField s) p) :
    fieldFlatChowPull (c) (sC) (sC') (testCone_field g f I s) (testCone_pure g f I hd) p q eq
      (specializationToNormalCone s (J) p a) =
    specializationToNormalCone (g ≫ s) (K) q (fieldFlatChowPull g s _ rfl hd p q eq a) :=
  specialization_flat_model g f I s (K) (I.comap_comp g f) (c) _ rfl hd _ p q eq a

variable [QuasiCompact s] [IsSeparated s] [IsSeparated g]
/-- Fulton, *Intersection Theory*, Theorem 6.2(b). For an arbitrary test of a regular
immersion of codimension r, the supported integral Gysin operation commutes with flat
pullback of pure relative dimension d. Neither the first test nor its centre is assumed
flat, transverse, or regular; the conclusion concerns the Chow group of the actual centre. -/
theorem refinedGysin_flat {d : ℕ} (hd : FibersOfPureDimension g d) (p : ℤ)
    (a : ChowGroup (.ofField s) (p+r)) :
    fieldFlatChowPull (w) (sW) (sW') (testCenter_field g f I s) (testCenter_pure g f I hd) p (p+d) rfl
      (refinedGysin f I r h s p a) =
    refinedGysin (g ≫ f) I r h (g ≫ s) (p+d)
      (fieldFlatChowPull g s _ rfl hd (p+r) ((p+d)+r) (by omega) a) := by
  apply (eq_refinedGysin_iff (g ≫ f) I r h (g ≫ s) (p+d) _ _).mpr
  have F := DFunLike.congr_fun (flatSquareProjection (b) (π') (π) (w) (testBundle_projection g f I r h)
    (sW) (sW') (testCenter_field g f I s) (testBundle_field g f I s r h)
    (testBundle_pure g f I hd r h) (testCenter_pure g f I hd)
    (VectorTotalSpace.pureFibers _ r (pulledFrames f I r h))
    (VectorTotalSpace.pureFibers _ r (pulledFrames (g ≫ f) I r h)) p) (refinedGysin f I r h s p a)
  have G := DFunLike.congr_fun (flatSquareEmbedded (e') (c) (b) (e) (testEmbedding_cartesian_of_flat g f I r h)
    (sC') ((π') ≫ sW') (sC) ((π) ≫ sW) (refinedConeEmbedding_over_field (g ≫ f) I r h (g ≫ s))
    (testCone_field g f I s) (testBundle_field g f I s r h) (refinedConeEmbedding_over_field f I r h s)
    (testCone_pure g f I hd) (testBundle_pure g f I hd r h) (p+r) ((p+d)+r) (by omega))
    (specializationToNormalCone s (J) (p+r) a)
  simp only [AddMonoidHom.comp_apply] at F G
  rw [F,flatPull_refinedGysin]
  change fieldFlatChowPull (b) ((π) ≫ sW) ((π') ≫ sW') (testBundle_field g f I s r h)
    (testBundle_pure g f I hd r h) (p+r) ((p+d)+r) (by omega)
    (properChowPushOver (e) ((π) ≫ sW) (sC) (refinedConeEmbedding_over_field f I r h s) (p+r)
      (specializationToNormalCone s (J) (p+r) a)) = _
  rw [G,testCone_specialization_flat]
  rfl
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
