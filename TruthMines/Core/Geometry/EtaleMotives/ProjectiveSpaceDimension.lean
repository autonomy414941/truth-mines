/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpaceScheme
public import TruthMines.Core.Geometry.EtaleMotives.FieldExtensionSchemeDimension
public import TruthMines.Core.Geometry.EtaleMotives.AffineBundleChow

/-! # Pure fibre dimension of projective space and its Chow pullback

The degree shift is computed from the actual polynomial charts and residue
fields. It is not an input to the definition of the Chow pullback. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order Algebra
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace

universe u
variable (ι k : Type u) [Fintype ι] [DecidableEq ι] [Field k]

set_option backward.isDefEq.respectTransparency.types false in
theorem pureFieldDimension : PureFieldDimension (projection ι k) (Fintype.card ι - 1) := by
  intro z
  have hz : z.val ∈ (⨆ i : ι, openChart k i) := (cover k).symm ▸ (Set.mem_univ z.val)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hz
  rw [← chartMap_range k i] at hi
  obtain ⟨w,hw⟩ : z.val ∈ Set.range (chartMap k i) := hi
  have hg : w ∈ genericPoints _ := (mem_genericPoints_iff_coheight_zero w).mpr
    ((coheight_zero_image_iff (chartMap k i) w).mp (hw.symm ▸ coheight_eq_zero_of_component_generic z.prop))
  have he : w = genericPoint (Spec (.of (chartRing k i))) := by simpa [genericPoints_eq_singleton] using hg
  have h : pointTranscendenceDegree (projection ι k) z.val = trdeg k (chartRing k i) := by
    rw [← hw,pointTranscendenceDegree_open (chartMap k i),chartMap_projection,he]
    exact affine_generic_trdeg (chartRing k i)
  have hc : (trdeg k (chartRing k i)).toNat = Fintype.card ι - 1 := by
    rw [MvPolynomial.trdeg_of_isDomain (ι := {j : ι // j ≠ i}) (S := k),Cardinal.toNat_lift,
      Cardinal.mk_toNat_eq_card]
    simp
  exact (congrArg (fun c : Cardinal ↦ (c.toNat : ℤ)) h).trans (congrArg Nat.cast hc)

private theorem field_fibers_of_pure {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] {r : ℕ} (hg : PureFieldDimension g r) : FibersOfPureDimension g r := by
  intro x v
  let a := g.fiberToSpecResidueField x
  let b := g.fiberι x
  let φ := Spec.preimage ((Spec (.of k)).fromSpecResidueField x)
  have sq : IsPullback a b (Spec.map φ) g := by
    rw [show Spec.map φ = (Spec (.of k)).fromSpecResidueField x from Spec.map_preimage _]
    exact (IsPullback.of_hasPullback g ((Spec (.of k)).fromSpecResidueField x)).flip
  have hf : Flat (Spec.map φ) := by
    apply Flat.SpecMap_iff.mpr
    let := φ.hom.toAlgebra
    exact (inferInstance : Module.Flat k ((Spec (.of k)).residueField x))
  have hb : Flat b := MorphismProperty.of_isPullback sq hf
  have hz : b v.val ∈ genericPoints Y := (mem_genericPoints_iff_coheight_zero _).mpr
    (le_antisymm ((image_coheight_le_of_flat b v.val).trans
      (coheight_eq_zero_of_component_generic v.property).le) bot_le)
  exact (congrArg (fun c : Cardinal ↦ (c.toNat : ℤ))
    (ChowPush.fieldExtension_component_of_isPullback sq v.val v.property)).trans (hg ⟨_,hz⟩)

/-- True relative dimension of the standard projective-space bundle over a field. -/
theorem pureDimension : FibersOfPureDimension (projection ι k) (Fintype.card ι - 1) :=
  field_fibers_of_pure k _ (pureFieldDimension ι k)

/-- The projective-space bundle of the free module over a scheme over the field. -/
abbrev over {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) := pullback (projection ι k) s

abbrev overProjection {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) : over ι k s ⟶ X :=
  pullback.snd _ s

theorem overPureDimension {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) :
    FibersOfPureDimension (overProjection ι k s) (Fintype.card ι - 1) :=
  ChowPush.pureDimension_of_cartesian (IsPullback.of_hasPullback (projection ι k) s) (pureDimension ι k)

/-- Flat pullback along the genuine free projective bundle, in every integral Chow degree. -/
def overChowPull {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] (p : ℤ) :
    letI := noetherianOverField s
    letI := noetherianOverField (overProjection ι k s ≫ s)
    ChowGroup (.ofField s) p →+ ChowGroup (.ofField (overProjection ι k s ≫ s)) (p+(Fintype.card ι-1 : ℕ)) :=
  letI := noetherianOverField s
  letI := noetherianOverField (overProjection ι k s ≫ s)
  chowFlatPull (overProjection ι k s) s (overPureDimension ι k s) p

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
