/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.PointAdditionTopology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.PointCompactificationBorel
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean.RealGaugeFinite
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.NormNum

/-!
# The real elliptic point group and its invariant-differential Haar measure

For an arbitrary smooth real Weierstrass curve, the usual point at infinity
compactifies the affine real point locus and makes the native point group a
compact Hausdorff topological group. Its Borel structure is the original native
affine-coordinate Borel structure. The absolute invariant differential is then
Haar measure, and its normalization is the unique invariant probability.
-/

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory WeierstrassCurve
open scoped Topology ENNReal
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

private theorem realGaugeAbscissas_exists_distinct (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    ∃ x ∈ realGaugeAbscissas W, ∃ z ∈ realGaugeAbscissas W, x ≠ z := by
  let S := realGaugeAbscissas W
  have hop : IsOpen S := isOpen_lt continuous_const W.Ψ₂Sq.continuous
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hm := realGaugeMeasure_pos W
    rw [realGaugeMeasure_univ, show {x : ℝ | 0 < W.Ψ₂Sq.eval x} = ∅ from h,
      Measure.restrict_empty, lintegral_zero_measure, mul_zero] at hm
    exact (lt_irrefl _ hm)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.1 hop x hx
  have hball : x + ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, show x + ε / 2 - x = ε / 2 by ring,
      abs_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  exact ⟨x, hx, x + ε / 2, he hball, by linarith⟩

/-- The ordinary topology on the actual real Weierstrass point group is
Hausdorff. Its compactness is `nativePointAffineCompactification_compactSpace`. -/
theorem nativeRealPointHausdorff (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    T2Space W.toAffine.Point := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  let : LocallyCompactSpace (NativeAffineLocus W) := (nativeAffineLocus_isClosed W).locallyCompactSpace
  exact (nativePointAffineCompactificationHomeomorph W).symm.t2Space

/-- The actual real affine point type with its existing addition and ordinary
compactification topology is a topological additive group. -/
theorem nativeRealPointTopologicalAddGroup (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    IsTopologicalAddGroup W.toAffine.Point := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  obtain ⟨x, hx, z, hz, hne⟩ := realGaugeAbscissas_exists_distinct W
  let y := realGaugeBranchY W 1 x
  let v := realGaugeBranchY W 1 z
  have hX : 0 < W.Ψ₂Sq.eval x := hx
  have hZ : 0 < W.Ψ₂Sq.eval z := hz
  have hA : W.toAffine.Nonsingular x y :=
    Affine.equation_iff_nonsingular.mp (realGaugeBranchY_equation W 1 x (by norm_num) hX.le)
  have hB : W.toAffine.Nonsingular z v :=
    Affine.equation_iff_nonsingular.mp (realGaugeBranchY_equation W 1 z (by norm_num) hZ.le)
  exact
    { continuous_add := nativePointAdd_continuous_of_distinct_abscissas W hA hB hne
      continuous_neg := nativePointNeg_continuous W }

private theorem nativeRealPointBorelSpace (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    BorelSpace W.toAffine.Point := by
  let : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  exact ⟨nativePointAmbientBorel_eq_borel_compactification W⟩

/-- The absolute invariant differential on real Weierstrass points is a Haar
measure for the ordinary real point topology, not just a Borel invariant measure. -/
theorem realGaugeMeasure_isAddHaarMeasure (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    (realGaugeMeasure W).IsAddHaarMeasure := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : IsTopologicalAddGroup G := nativeRealPointTopologicalAddGroup W
  let : BorelSpace G := nativeRealPointBorelSpace W
  let : CompactSpace G := nativePointAffineCompactification_compactSpace W
  exact Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ
    (by simp) (realGaugeMeasure_pos W).ne' (realGaugeMeasure_finite W).ne

private noncomputable def realGaugeFiniteMeasure (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    @FiniteMeasure W.toAffine.Point (nativePointAmbientBorel W) :=
  ⟨realGaugeMeasure W, inferInstance⟩

private theorem realGaugeFiniteMeasure_ne_zero (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    realGaugeFiniteMeasure W ≠ 0 := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  rw [← FiniteMeasure.mass_nonzero_iff, ← ENNReal.coe_ne_zero, FiniteMeasure.ennreal_mass]
  exact (realGaugeMeasure_pos W).ne'

/-- The normalized invariant differential, on the existing native Borel space. -/
noncomputable def realGaugeProbability (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    @ProbabilityMeasure W.toAffine.Point (nativePointAmbientBorel W) :=
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  FiniteMeasure.normalize (⟨realGaugeMeasure W, inferInstance⟩ : FiniteMeasure W.toAffine.Point)

/-- Normalization divides the differential measure by its exact total mass. -/
theorem realGaugeProbability_toMeasure (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    (realGaugeProbability W : Measure W.toAffine.Point) =
      (realGaugeMeasure W univ)⁻¹ • realGaugeMeasure W := by
  let : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
  change ((realGaugeFiniteMeasure W).normalize : Measure W.toAffine.Point) = _
  rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ (realGaugeFiniteMeasure_ne_zero W)]
  ext1 s hs
  rw [Measure.coe_nnreal_smul_apply, Measure.smul_apply, smul_eq_mul, ENNReal.coe_inv
    ((realGaugeFiniteMeasure W).mass_nonzero_iff.mpr (realGaugeFiniteMeasure_ne_zero W)),
    FiniteMeasure.ennreal_mass]
  rfl

/-- The probability normalization of the differential is itself Haar. -/
theorem realGaugeProbability_isAddHaarMeasure (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : TopologicalSpace W.toAffine.Point := nativePointAffineCompactificationTopology W
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    (realGaugeProbability W : Measure W.toAffine.Point).IsAddHaarMeasure := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : IsTopologicalAddGroup G := nativeRealPointTopologicalAddGroup W
  let : BorelSpace G := nativeRealPointBorelSpace W
  let : (realGaugeMeasure W).IsAddHaarMeasure := realGaugeMeasure_isAddHaarMeasure W
  rw [realGaugeProbability_toMeasure]
  exact Measure.IsAddHaarMeasure.smul _
    (ENNReal.inv_ne_zero.mpr (realGaugeMeasure_finite W).ne)
    (ENNReal.inv_ne_top.mpr (realGaugeMeasure_pos W).ne')

/-- Every translation-invariant probability measure on the native real Borel
point group equals the normalized invariant differential. -/
theorem realGaugeProbability_unique (W : WeierstrassCurve ℝ) [W.IsElliptic] :
    letI : MeasurableSpace W.toAffine.Point := nativePointAmbientBorel W
    ∀ (μ : Measure W.toAffine.Point) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant],
      μ = (realGaugeProbability W : Measure W.toAffine.Point) := by
  let G := W.toAffine.Point
  let : TopologicalSpace G := nativePointAffineCompactificationTopology W
  let : MeasurableSpace G := nativePointAmbientBorel W
  let : IsTopologicalAddGroup G := nativeRealPointTopologicalAddGroup W
  let : BorelSpace G := nativeRealPointBorelSpace W
  let : CompactSpace G := nativePointAffineCompactification_compactSpace W
  let : T2Space G := nativeRealPointHausdorff W
  let : LocallyCompactSpace G := inferInstance
  intro μ hp hi
  let : μ.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ univ isCompact_univ
      (by simp) (by simp) (by simp)
  let : (realGaugeProbability W : Measure G).IsAddHaarMeasure := realGaugeProbability_isAddHaarMeasure W
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean
