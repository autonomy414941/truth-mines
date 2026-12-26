/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ScalarCutFlat
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperSpecialFiber

/-! # Flat pullback commutes with the supported cut on the special fibre -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f] (I : X.IdealSheafData)
theorem morphismCartesian_of_flat : IsPullback (globalToOriginal (I.comap f)) (morphism f I) f (globalToOriginal I) :=
  IsPullback.of_iso_pullback ⟨(morphism_over f I).symm⟩ (asIso (comparison f I)) (comparison_fst f I) (comparison_snd f I)

theorem morphism_flat : Flat (morphism f I) :=
  MorphismProperty.of_isPullback (morphismCartesian_of_flat f I) (inferInstance : Flat f)
theorem morphism_lft [LocallyOfFiniteType f] : LocallyOfFiniteType (morphism f I) :=
  MorphismProperty.of_isPullback (morphismCartesian_of_flat f I) (inferInstance : LocallyOfFiniteType f)
theorem morphism_qc [QuasiCompact f] : QuasiCompact (morphism f I) :=
  MorphismProperty.of_isPullback (morphismCartesian_of_flat f I) (inferInstance : QuasiCompact f)
attribute [local instance] morphism_flat morphism_lft morphism_qc
theorem coneMap_flat : Flat (coneMap f I) :=
  MorphismProperty.of_isPullback (coneMapCartesian f I).flip (morphism_flat f I)
theorem coneMap_lft [LocallyOfFiniteType f] : LocallyOfFiniteType (coneMap f I) :=
  MorphismProperty.of_isPullback (coneMapCartesian f I).flip (morphism_lft f I)
theorem coneMap_qc [QuasiCompact f] : QuasiCompact (coneMap f I) :=
  MorphismProperty.of_isPullback (coneMapCartesian f I).flip (morphism_qc f I)
attribute [local instance] coneMap_flat coneMap_lft coneMap_qc
theorem morphism_pure [LocallyOfFiniteType f] {r : ℕ} (hr : FibersOfPureDimension f r) :
    FibersOfPureDimension (morphism f I) r := pureDimension_of_cartesian (morphismCartesian_of_flat f I) hr
theorem coneMap_pure [LocallyOfFiniteType f] {r : ℕ} (hr : FibersOfPureDimension f r) :
    FibersOfPureDimension (coneMap f I) r := pureDimension_of_cartesian (coneMapCartesian f I).flip (morphism_pure f I hr)

private theorem fiberPull_restrict {T S A B : Scheme.{u}} {l : A ⟶ T} {g : A ⟶ B} {h : T ⟶ S} {i : B ⟶ S}
    (sq : IsPullback l g h i) [IsClosedImmersion i] [IsClosedImmersion l]
    [LocallyOfFiniteType g] [LocallyOfFiniteType h] [QuasiCompact g] [QuasiCompact h]
    [CompactSpace T] [CompactSpace S] [CompactSpace A] [CompactSpace B] (a : AlgebraicCycle S ℤ) :
    fiberPullCycle g (cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ a) =
      cycleRestrict ⟨l,l.isClosedEmbedding.injective⟩ (fiberPullCycle h a) := by
  ext u
  have e : h (l u) = i (g u) := congrArg (fun m : A ⟶ S ↦ m u) sq.w
  have he := fiberPointCycle_square sq (g u) (g.asFiber u)
  have hv : fiberPointCycle g (g u) u = fiberPointCycle h (i (g u)) (l u) :=
    (congrArg (fun v ↦ fiberPointCycle g (g u) v = fiberPointCycle h (i (g u)) (l v)) (g.fiberι_asFiber u)).mp he
  rw [cycleRestrict_apply,fiberPullCycle_at,fiberPullCycle_at,cycleRestrict_apply]
  change a (i (g u)) * fiberPointCycle g (g u) u = a (h (l u)) * fiberPointCycle h (h (l u)) (l u)
  rw [e,hv]

variable {k : Type u} [Field k]
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [LocallyOfFiniteType f] [QuasiCompact f]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
local notation "J" => I.comap f
local notation "M" => morphism f I
local notation "C" => coneMap f I
local notation "i" => globalConeInclusion I
local notation "j" => globalConeInclusion (J)
local notation "sX" => globalToOriginal I ≫ s
local notation "sY" => globalToOriginal (J) ≫ f ≫ s

/-- Flat covariance of the supported principal cut for the actual deformation time.
For nonreduced fibres the geometric fibre multiplicities are retained before the cut. -/
theorem specializeAmbientClass_flat {r : ℕ} (hr : FibersOfPureDimension f r) (p : ℤ) :
    (fieldFlatChowPull (C) ((i) ≫ sX) ((j) ≫ sY) (coneMap_base f s I) (coneMap_pure f I hr)
      p (p+r) rfl).comp (specializeAmbientClass s I p) =
    (specializeAmbientClass (f ≫ s) (J) (p+r)).comp
      (fieldFlatChowPull (M) (sX) (sY) (morphism_over_assoc f I s) (morphism_pure f I hr)
        (p+1) ((p+r)+1) (by omega)) := by
  apply ChowGroup.hom_ext
  intro a
  let b := fiberPullGradedCompatible (M) (sX) (sY) (morphism_over_assoc f I s)
    (morphism_pure f I hr) (p+1) ((p+r)+1) (by omega) a
  obtain ⟨hu,ha⟩ := specializeAmbientClass_mk_cycle s I p a
  obtain ⟨hv,hb⟩ := specializeAmbientClass_mk_cycle (f ≫ s) (J) (p+r) b
  change fieldFlatChowPull (C) ((i) ≫ sX) ((j) ≫ sY) _ _ p (p+r) _ (specializeAmbientClass s I p (QuotientAddGroup.mk a)) =
    specializeAmbientClass (f ≫ s) (J) (p+r) (QuotientAddGroup.mk b)
  rw [ha,hb]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change fiberPullCycle (C) (cycleRestrict _ (SingularTame.scalarCut (timeSection I) a.val)) =
    cycleRestrict _ (SingularTame.scalarCut (timeSection (J)) (fiberPullCycle (M) a.val))
  rw [fiberPull_restrict (coneMapCartesian f I).flip,SingularTame.scalarCut_flat (M) (sX)
    (morphism_pure f I hr),morphism_timeSection]

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
