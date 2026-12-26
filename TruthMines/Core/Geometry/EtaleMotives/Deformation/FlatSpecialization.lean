/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlatSpecialFiber
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ProperPuncturedChow

/-! # Flat naturality on the punctured deformation and its specialization -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
open ChowPush
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
variable (f : Y ⟶ X) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (I : X.IdealSheafData)
attribute [local instance] morphism_flat morphism_lft morphism_qc coneMap_flat coneMap_lft coneMap_qc
local notation "J" => I.comap f
local notation "M" => morphism f I
local notation "C" => coneMap f I
local notation "iX" => globalConeInclusion I
local notation "iY" => globalConeInclusion (J)
local notation "μG" => productMap f s I
local notation "G" => torusBase k
local notation "πX" => pullback.fst s (G)
local notation "πY" => pullback.fst (f ≫ s) (G)
local notation "jX" => productInclusion I s
local notation "jY" => productInclusion (J) (f ≫ s)
local notation "sX" => globalToOriginal I ≫ s
local notation "sY" => globalToOriginal (J) ≫ f ≫ s
local notation "ΔX" => CycleDimensionFunction.ofField (sX)
local notation "ΔY" => CycleDimensionFunction.ofField (sY)
local notation "εX" => CycleDimensionFunction.onOpen (ΔX) (jX)
local notation "εY" => CycleDimensionFunction.onOpen (ΔY) (jY)

local instance prodFlat : Flat (μG) :=
  MorphismProperty.of_isPullback (productMap_projectionCartesian f s I).flip (inferInstance : Flat f)
local instance prodLft : LocallyOfFiniteType (μG) :=
  MorphismProperty.of_isPullback (productMap_projectionCartesian f s I).flip (inferInstance : LocallyOfFiniteType f)
local instance prodQc : QuasiCompact (μG) :=
  MorphismProperty.of_isPullback (productMap_projectionCartesian f s I).flip (inferInstance : QuasiCompact f)
private theorem prodPure {r : ℕ} (hr : FibersOfPureDimension f r) : FibersOfPureDimension (μG) r :=
  pureDimension_of_cartesian (productMap_projectionCartesian f s I).flip hr

private def flatPresentation {A B : Scheme.{u}} [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]
    (h : A ⟶ B) [LocallyOfFiniteType h] [QuasiCompact h] [Flat h] (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    {δ ε} (eδ : δ=CycleDimensionFunction.ofField b) (eε : ε=CycleDimensionFunction.ofField (h ≫ b))
    {r : ℕ} (hr : FibersOfPureDimension h r) (p q : ℤ) (hq : q=p+r) : ChowGroup δ p →+ ChowGroup ε q := by
  subst δ; subst ε
  exact fieldFlatChowPull h b _ rfl hr p q hq

private theorem flatPresentation_mk {A B : Scheme.{u}} [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]
    (h : A ⟶ B) [LocallyOfFiniteType h] [QuasiCompact h] [Flat h] (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b]
    {δ ε} (eδ : δ=CycleDimensionFunction.ofField b) (eε : ε=CycleDimensionFunction.ofField (h ≫ b))
    {r : ℕ} (hr : FibersOfPureDimension h r) (p q : ℤ) (hq : q=p+r) (a : degreeCycles δ p) :
    ∃ hv, flatPresentation h b eδ eε hr p q hq (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (⟨fiberPullCycle h a.val,hv⟩ : degreeCycles ε q) := by
  subst δ; subst ε
  exact ⟨(fiberPullGradedCompatible h b _ rfl hr p q hq a).property,rfl⟩

private def productFlatPull {r : ℕ} (hr : FibersOfPureDimension f r) (p q : ℤ) (hq : q=p+r) :
    ChowGroup (εX) p →+ ChowGroup (εY) q :=
  flatPresentation (μG) ((πX) ≫ s) (productOpenGrading s I) (productSourceGrading f s I) (prodPure f s I hr) p q hq

private theorem productFlatPull_mk {r : ℕ} (hr : FibersOfPureDimension f r) (p q : ℤ) (hq : q=p+r) (a : degreeCycles (εX) p) :
    ∃ hv, productFlatPull f s I hr p q hq (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (⟨fiberPullCycle (μG) a.val,hv⟩ : degreeCycles (εY) q) :=
  flatPresentation_mk (μG) ((πX) ≫ s) _ _ _ _ _ _ a

theorem cycle_comp_square {A B U D : Scheme.{u}}
    [CompactSpace A] [CompactSpace B] [CompactSpace U] [CompactSpace D]
    (i : A ⟶ B) (h : B ⟶ D) (j : A ⟶ U) (g : U ⟶ D)
    [LocallyOfFiniteType i] [QuasiCompact i] [Flat i] [LocallyOfFiniteType h] [QuasiCompact h]
    [LocallyOfFiniteType j] [QuasiCompact j] [Flat j] [LocallyOfFiniteType g] [QuasiCompact g]
    (w : i ≫ h = j ≫ g) (a : AlgebraicCycle D ℤ) :
    fiberPullCycle i (fiberPullCycle h a) = fiberPullCycle j (fiberPullCycle g a) := by
  rw [←fiberPullCycle_comp,←fiberPullCycle_comp]
  have congr {m n : A ⟶ D} [LocallyOfFiniteType m] [QuasiCompact m] [LocallyOfFiniteType n] [QuasiCompact n]
      (e : m=n) : fiberPullCycle m a = fiberPullCycle n a := by subst n; rfl
  exact congr w

private theorem productFlat_pullToPunctured {r : ℕ} (hr : FibersOfPureDimension f r) (p : ℤ) :
    (productFlatPull f s I hr (p+1) ((p+r)+1) (by omega)).comp (pullToPunctured s I p) =
    (pullToPunctured (f ≫ s) (J) (p+r)).comp (fieldFlatChowPull f s _ rfl hr p (p+r) rfl) := by
  apply ChowGroup.hom_ext
  intro a
  let b := fiberPullGradedCompatible f s _ rfl hr p (p+r) rfl a
  change productFlatPull f s I hr (p+1) ((p+r)+1) _ (pullToPunctured s I p (QuotientAddGroup.mk a)) =
    pullToPunctured (f ≫ s) (J) (p+r) (QuotientAddGroup.mk b)
  obtain ⟨hc,ha⟩ := pullToPunctured_mk_fiberCycle s I p a
  obtain ⟨_,hb⟩ := pullToPunctured_mk_fiberCycle (f ≫ s) (J) (p+r) b
  obtain ⟨_,hd⟩ := productFlatPull_mk f s I hr (p+1) ((p+r)+1) (by omega) ⟨_,hc⟩
  rw [ha,hb,hd]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact cycle_comp_square (μG) (πX) (πY) f (productMap_fst f s I) a.val

private theorem restrict_is_fiber_open {A B : Scheme.{u}} [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]
    (i : A ⟶ B) [IsOpenImmersion i] (a : AlgebraicCycle B ℤ) :
    cycleRestrict ⟨i,i.isOpenEmbedding.injective⟩ a = fiberPullCycle i a := by
  ext x
  exact (fiberPullCycle_apply_open i a x).symm

private theorem productFlat_openRestrict {r : ℕ} (hr : FibersOfPureDimension f r) (p q : ℤ) (hq : q=p+r) :
    (productFlatPull f s I hr p q hq).comp (openChowRestrict (jX) (ΔX) p) =
    (openChowRestrict (jY) (ΔY) q).comp
      (fieldFlatChowPull (M) (sX) (sY) (morphism_over_assoc f I s) (morphism_pure f I hr) p q hq) := by
  apply ChowGroup.hom_ext
  intro a
  let b := restrictGraded (εX) (ΔX) p ⟨(jX),(jX).isOpenEmbedding.injective⟩ (fun _ ↦ rfl) a
  obtain ⟨_,hb⟩ := productFlatPull_mk f s I hr p q hq b
  change productFlatPull f s I hr p q hq (QuotientAddGroup.mk b) = _
  rw [hb]
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  change fiberPullCycle (μG) (cycleRestrict _ a.val) = cycleRestrict _ (fiberPullCycle (M) a.val)
  rw [restrict_is_fiber_open,restrict_is_fiber_open]
  exact cycle_comp_square (μG) (jX) (jY) (M) (productMap_inclusion f s I) a.val

/-- Fulton §5.2: specialization to the intrinsic normal cone commutes with flat
pullback of pure relative dimension, for all integral Chow classes. -/
theorem specializationToNormalCone_flat {r : ℕ} (hr : FibersOfPureDimension f r) (p : ℤ)
    (a : ChowGroup (.ofField s) p) :
    fieldFlatChowPull (C) ((iX) ≫ sX) ((iY) ≫ sY) (coneMap_base f s I) (coneMap_pure f I hr) p (p+r) rfl
      (specializationToNormalCone s I p a) =
    specializationToNormalCone (f ≫ s) (J) (p+r) (fieldFlatChowPull f s _ rfl hr p (p+r) rfl a) := by
  obtain ⟨b,hb,_⟩ := specializationToNormalCone_exists_lift s I p a
  let v := fieldFlatChowPull (M) (sX) (sY) (morphism_over_assoc f I s) (morphism_pure f I hr)
    (p+1) ((p+r)+1) (by omega) b
  have res := DFunLike.congr_fun (productFlat_openRestrict f s I hr (p+1) ((p+r)+1) (by omega)) b
  have pull := DFunLike.congr_fun (productFlat_pullToPunctured f s I hr p) a
  simp only [AddMonoidHom.comp_apply] at res pull
  have hv : openChowRestrict (jY) (ΔY) ((p+r)+1) v =
      pullToPunctured (f ≫ s) (J) (p+r) (fieldFlatChowPull f s _ rfl hr p (p+r) rfl a) :=
    res.symm.trans ((congrArg (productFlatPull f s I hr (p+1) ((p+r)+1) (by omega)) hb).trans pull)
  rw [specializationToNormalCone_of_lift s I p a b hb,
    specializationToNormalCone_of_lift (f ≫ s) (J) (p+r) _ v hv]
  exact DFunLike.congr_fun (specializeAmbientClass_flat f I s hr p) b
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ChangeAmbient
