/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChowHyperplane

/-! # Pushforward normalization for the projective bundle formula

A positive relative dimension kills the push of a pure flat pullback;
relative projective zero-space is genuinely its base scheme. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u

section Point
variable (ι R : Type u) [Unique ι] [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Over any ring, projective space in one homogeneous coordinate maps
isomorphically to its base via its actual structural map. -/
instance iso_projection_singleton : IsIso (projection ι R) := by
  let i : ι := default
  have hi : openChart R i = ⊤ := by
    have h := cover (ι := ι) R
    simpa only [iSup_unique] using h
  have hI : IsIso (chartMap R i) := isIso_of_isOpenImmersion_of_opensRange_eq_top _ ((chartMap_range R i).trans hi)
  let J := {j : ι // j ≠ i}
  have hJ : IsEmpty J := ⟨fun j ↦ j.prop (Subsingleton.elim ..)⟩
  let e := (MvPolynomial.isEmptyRingEquiv R J).symm
  have hC : IsIso (CommRingCat.ofHom (MvPolynomial.C : R →+* chartRing R i)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have h : IsIso (chartMap R i ≫ projection ι R) := by rw [chartMap_projection]; infer_instance
  exact IsIso.of_isIso_comp_left (chartMap R i) _

end Point

variable {k : Type u} [Field k] {T X : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian X]

/-- Proper push after flat pull is zero in positive relative dimension.
The native cycle coefficient vanishes by the actual difference in degrees
on the support, with no assumption on fibres away from their generic points. -/
theorem push_pull_of_positive_dimension (f : T ⟶ X) [IsProper f] [Flat f]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] {r : ℕ} (hr : FibersOfPureDimension f r) (hrpos : 0 < r)
    (q : ℤ) (a : ChowGroup (.ofField s) q) :
    ChowPush.properChowPush f s (q+r) (chowFlatPull f s hr q a) = 0 := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  change QuotientAddGroup.mk' _ (ChowPush.gradedPush f _ _ (q+r) (fiberPullGraded f s hr q c)) = 0
  rw [← map_zero (QuotientAddGroup.mk' _)]
  apply congrArg _
  apply Subtype.ext
  ext y
  change (∑ᶠ t ∈ f ⁻¹' {y}, fiberPullCycle f c.val t *
    (AlgebraicCycle.mapCoeff f (CycleDimensionFunction.ofField (f ≫ s)).dim (CycleDimensionFunction.ofField s).dim t : ℤ)) = 0
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro t ht
  by_cases h : fiberPullCycle f c.val t = 0
  · rw [h,zero_mul]
  have ht' : (CycleDimensionFunction.ofField (f ≫ s)).dim t = q+r :=
    (mem_degreeCycles _ _ _).mp (fiberPullGraded f s hr q c).prop t h
  have hb : c.val (f t) ≠ 0 := fun hz ↦ h (by rw [fiberPullCycle_at,hz,zero_mul])
  have hy : (CycleDimensionFunction.ofField s).dim (f t) = q := (mem_degreeCycles _ _ _).mp c.prop _ hb
  have hn : (CycleDimensionFunction.ofField (f ≫ s)).dim t ≠ (CycleDimensionFunction.ofField s).dim (f t) := by omega
  simp [AlgebraicCycle.mapCoeff,hn]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
