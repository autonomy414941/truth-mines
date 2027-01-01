/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Weak Derivatives, Sobolev Spaces `H¹(U)`, `H¹₀(U)`, `H²_loc(U)`, and Friedrichs Mollification

This module develops the foundational Sobolev-space machinery on open subsets
`U ⊆ EuclideanSpace ℝ (Fin n)` following L. C. Evans, *Partial Differential Equations*
(2nd ed., AMS, 2010, Chapter 5: §§5.2–5.3) and D. Gilbarg & N. S. Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Springer, 2001, Chapter 7).

## Main Definitions

* `IsSmoothTestOn U φ`: smooth (`C^∞`) real-valued test function with compact support in `U`.
* `partialDeriv k φ`: directional partial derivative `∂_k φ` along the `k`-th standard basis vector.
* `HasWeakPartialDerivOn U k u g`: `g` is the weak `∂_k`-derivative of `u` on `U` (Evans §5.2.1).
* `HasH1GradOn`, `MemH1On`, `HasH2DerivsOn`, `MemH2On`, `MemH2LocOn`: unbundled `H¹`, `H²`,
  and `H²_loc` Sobolev predicates.
* `H1Space U` and `H1ZeroSpace U`: bundled complete real Hilbert spaces `H¹(U)` and `H¹₀(U)`
  constructed as closed submodules of `WithLp 2 (L²(U) × WithLp 2 (Fin n → L²(U)))`.
* `ballCutoff x₀ r R` and `exists_smoothCutoff_of_isCompact_subset_isOpen`: smooth cutoffs with
  explicit universal gradient bound `O((R - r)⁻¹)`.
* `mollify`: Friedrichs mollification via Mathlib's `ContDiffBump.normed` convolution.

## Main Results

* `HasWeakPartialDerivOn.ae_eq`: a.e. uniqueness of weak partial derivatives on open `U`.
* `isClosed_H1Submodule`: completeness of `H¹(U)` (Evans §5.2.2, Theorem 1).
* `mollify_tendsto_L2`: `L²`-convergence of Friedrichs mollifiers.
* `mem_H1ZeroSubmodule_of_ae_eq_zero_outside`: any `u ∈ H¹(U)` vanishing a.e. outside a compact
  subset `K ⊆ U` lies in `H¹₀(U)`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Metric TopologicalSpace ContinuousLinearMap
open scoped Topology Convolution ContDiff ENNReal NNReal Pointwise

namespace TruthMines.Core.Analysis.EllipticRegularity

variable {n : ℕ}

/-- Standard `k`-th orthonormal basis vector in `EuclideanSpace ℝ (Fin n)`. -/
abbrev stdBasis (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single k (1 : ℝ)

/-- Coordinate partial derivative `∂_k φ(x) = D φ(x)(e_k)`. -/
def partialDeriv (k : Fin n) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ φ x (stdBasis k)

/-- Smooth compactly supported real test function with topological support contained in `U`. -/
def IsSmoothTestOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-! ### Basic properties of `partialDeriv` and `IsSmoothTestOn` -/

lemma norm_stdBasis (k : Fin n) : ‖stdBasis k‖ = 1 := by
  simp [stdBasis]

lemma inner_stdBasis_self (k : Fin n) :
    inner ℝ (stdBasis k) (stdBasis k) = 1 := by
  simp [stdBasis]

lemma partialDeriv_const (k : Fin n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (fun _ => c) x = 0 := by
  simp [partialDeriv]

lemma partialDeriv_add {k : Fin n} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun y => f y + g y) x = partialDeriv k f x + partialDeriv k g x := by
  change fderiv ℝ (f + g) x (stdBasis k) = _
  rw [fderiv_add hf hg]
  rfl

lemma partialDeriv_sub {k : Fin n} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun y => f y - g y) x = partialDeriv k f x - partialDeriv k g x := by
  change fderiv ℝ (f - g) x (stdBasis k) = _
  rw [fderiv_sub hf hg]
  rfl

lemma partialDeriv_neg {k : Fin n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    partialDeriv k (fun y => -f y) x = -partialDeriv k f x := by
  change fderiv ℝ (-f) x (stdBasis k) = _
  rw [fderiv_neg]
  rfl

lemma partialDeriv_smul {k : Fin n} {c : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    partialDeriv k (fun y => c * f y) x = c * partialDeriv k f x := by
  change fderiv ℝ (c • f) x (stdBasis k) = _
  rw [fderiv_const_smul hf]
  rfl

lemma partialDeriv_mul {k : Fin n} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv k (fun y => f y * g y) x =
      partialDeriv k f x * g x + f x * partialDeriv k g x := by
  change fderiv ℝ (f * g) x (stdBasis k) = _
  rw [fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv]
  ring

lemma partialDeriv_sq {k : Fin n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    partialDeriv k (fun y => (f y) ^ 2) x = 2 * f x * partialDeriv k f x := by
  have h : (fun y => (f y) ^ 2) = fun y => f y * f y := by ext y; ring
  rw [h, partialDeriv_mul hf hf]
  ring

lemma partialDeriv_comp_add_right {k : Fin n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (v x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (fun y => f (y + v)) x = partialDeriv k f (x + v) := by
  simp only [partialDeriv]
  rw [fderiv_comp_add_right]

lemma partialDeriv_comp_sub_left {k : Fin n} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (v x : EuclideanSpace ℝ (Fin n)) (hf : DifferentiableAt ℝ f (v - x)) :
    partialDeriv k (fun y => f (v - y)) x = -partialDeriv k f (v - x) := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => v - y)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) v x).sub (hasFDerivAt_id (𝕜 := ℝ) x)
    rw [zero_sub] at h1
    exact h1
  have hcomp : HasFDerivAt (fun y => f (v - y)) ((fderiv ℝ f (v - x)).comp
      (-ContinuousLinearMap.id ℝ _)) x :=
    hf.hasFDerivAt.comp x hsub
  simp only [partialDeriv, hcomp.fderiv, comp_apply, neg_apply, id_apply, map_neg]

lemma sum_partialDeriv_sq_le_norm_fderiv_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    ∑ k : Fin n, (partialDeriv k f x) ^ 2 ≤ ‖fderiv ℝ f x‖ ^ 2 := by
  set L := fderiv ℝ f x
  let v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm L
  have hv_norm : ‖v‖ = ‖L‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map L
  have hcoord : ∀ k : Fin n, partialDeriv k f x = v k := by
    intro k
    have h1 : L (stdBasis k) = inner ℝ v (stdBasis k) := by
      simp [v]
    rw [partialDeriv, h1, EuclideanSpace.inner_single_right]
    simp
  have hsum : ∑ k : Fin n, (partialDeriv k f x) ^ 2 = ‖v‖ ^ 2 := by
    simp_rw [hcoord, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hsum, hv_norm]

namespace IsSmoothTestOn

variable {U V : Set (EuclideanSpace ℝ (Fin n))} {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}

lemma contDiff_one (hφ : IsSmoothTestOn U φ) : ContDiff ℝ 1 φ :=
  hφ.1.of_le (by simp)

lemma continuous (hφ : IsSmoothTestOn U φ) : Continuous φ :=
  hφ.1.continuous

lemma continuous_partialDeriv (hφ : IsSmoothTestOn U φ) (k : Fin n) :
    Continuous (partialDeriv k φ) :=
  (hφ.contDiff_one.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma hasCompactSupport_partialDeriv (hφ : IsSmoothTestOn U φ) (k : Fin n) :
    HasCompactSupport (partialDeriv k φ) :=
  hφ.2.1.fderiv_apply ℝ (stdBasis k)

lemma tsupport_partialDeriv_subset_tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin n) :
    tsupport (partialDeriv k φ) ⊆ tsupport φ := by
  have hsub : Function.support (partialDeriv k φ) ⊆ Function.support (fderiv ℝ φ) := by
    intro x hx h0
    apply hx
    simp [partialDeriv, h0]
  exact (closure_mono hsub).trans (tsupport_fderiv_subset ℝ)

lemma tsupport_partialDeriv_subset (hφ : IsSmoothTestOn U φ) (k : Fin n) :
    tsupport (partialDeriv k φ) ⊆ U :=
  (tsupport_partialDeriv_subset_tsupport φ k).trans hφ.2.2

lemma partialDeriv_test (hφ : IsSmoothTestOn U φ) (k : Fin n) :
    IsSmoothTestOn U (partialDeriv k φ) := by
  refine ⟨?_, hφ.hasCompactSupport_partialDeriv k, hφ.tsupport_partialDeriv_subset k⟩
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (stdBasis k)).contDiff.comp hf

lemma eq_zero_of_notMem (hφ : IsSmoothTestOn U φ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ U) :
    φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)

lemma exists_bound (hφ : IsSmoothTestOn U φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C := by
  obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuousOn hφ.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · exact le_trans (by simpa [Real.norm_eq_abs] using hC x hx) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

lemma mono (hφ : IsSmoothTestOn U φ) (hUV : U ⊆ V) : IsSmoothTestOn V φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩

lemma zero (U : Set (EuclideanSpace ℝ (Fin n))) : IsSmoothTestOn U 0 :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma add (hφ : IsSmoothTestOn U φ) (hψ : IsSmoothTestOn U ψ) :
    IsSmoothTestOn U (fun x => φ x + ψ x) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1, (tsupport_add _ _).trans (union_subset hφ.2.2 hψ.2.2)⟩

lemma neg (hφ : IsSmoothTestOn U φ) : IsSmoothTestOn U (fun x => -φ x) :=
  ⟨hφ.1.neg, hφ.2.1.neg, by simpa [tsupport_neg] using hφ.2.2⟩

lemma sub (hφ : IsSmoothTestOn U φ) (hψ : IsSmoothTestOn U ψ) :
    IsSmoothTestOn U (fun x => φ x - ψ x) := by
  simpa [sub_eq_add_neg] using hφ.add hψ.neg

lemma smul (c : ℝ) (hφ : IsSmoothTestOn U φ) : IsSmoothTestOn U (fun x => c * φ x) :=
  ⟨contDiff_const.mul hφ.1, hφ.2.1.mul_left,
    (tsupport_mul_subset_right (f := fun _ => c) (g := φ)).trans hφ.2.2⟩

lemma mul_left_of_contDiff {η : EuclideanSpace ℝ (Fin n) → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hφ : IsSmoothTestOn U φ) : IsSmoothTestOn U (fun x => η x * φ x) :=
  ⟨hη.mul hφ.1, hφ.2.1.mul_left, (tsupport_mul_subset_right (f := η) (g := φ)).trans hφ.2.2⟩

lemma mul_right_of_contDiff {η : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsSmoothTestOn U φ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) : IsSmoothTestOn U (fun x => φ x * η x) :=
  ⟨hφ.1.mul hη, hφ.2.1.mul_right, (tsupport_mul_subset_left (f := φ) (g := η)).trans hφ.2.2⟩

lemma integrable (hφ : IsSmoothTestOn U φ) : Integrable φ volume :=
  hφ.continuous.integrable_of_hasCompactSupport hφ.2.1

lemma memLp (hφ : IsSmoothTestOn U φ) (p : ℝ≥0∞) : MemLp φ p volume :=
  hφ.continuous.memLp_of_hasCompactSupport hφ.2.1

lemma memLp_restrict (hφ : IsSmoothTestOn U φ) (p : ℝ≥0∞) : MemLp φ p (volume.restrict U) :=
  (hφ.memLp p).restrict U

lemma memLp_partialDeriv (hφ : IsSmoothTestOn U φ) (k : Fin n) (p : ℝ≥0∞) :
    MemLp (partialDeriv k φ) p volume :=
  (hφ.partialDeriv_test k).memLp p

lemma memLp_partialDeriv_restrict (hφ : IsSmoothTestOn U φ) (k : Fin n) (p : ℝ≥0∞) :
    MemLp (partialDeriv k φ) p (volume.restrict U) :=
  (hφ.partialDeriv_test k).memLp_restrict p

lemma integral_restrict_eq (hφ : IsSmoothTestOn U φ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in U, f x * φ x = ∫ x, f x * φ x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [hφ.eq_zero_of_notMem hx, mul_zero]

lemma integral_mul_partialDeriv_eq (hφ : IsSmoothTestOn U φ) (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in U, f x * partialDeriv k φ x = ∫ x, f x * partialDeriv k φ x :=
  (hφ.partialDeriv_test k).integral_restrict_eq f

end IsSmoothTestOn

lemma integrableOn_mul_test {U : Set (EuclideanSpace ℝ (Fin n))}
    {u φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : LocallyIntegrableOn u U volume) (hφ : IsSmoothTestOn U φ) :
    IntegrableOn (fun x => u x * φ x) U volume := by
  have hK : IntegrableOn u (tsupport φ) volume :=
    hu.integrableOn_compact_subset hφ.2.2 hφ.2.1
  obtain ⟨C, _, hC⟩ := hφ.exists_bound
  have hmulK : IntegrableOn (fun x => u x * φ x) (tsupport φ) volume := by
    have h := Integrable.bdd_mul hK hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)
    exact h.congr (Eventually.of_forall fun x => mul_comm _ _)
  have hind : (tsupport φ).indicator (fun x => u x * φ x) = fun x => u x * φ x := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  have hint_all : Integrable (fun x => u x * φ x) volume := by
    rw [← hind]
    exact (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr hmulK
  exact hint_all.integrableOn

/-! ### Smooth Cutoffs on Concentric Balls and Arbitrary Compact Subsets -/

/-- Smooth radial cutoff equal to `1` on `closedBall x₀ r` and vanishing outside `ball x₀ R`,
defined using Mathlib's `Real.smoothTransition` composed with the smooth quadratic radius. -/
def ballCutoff (x₀ : EuclideanSpace ℝ (Fin n)) (r R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - Real.smoothTransition ((‖x - x₀‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2))

lemma ballCutoff_contDiff (x₀ : EuclideanSpace ℝ (Fin n)) (r R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (ballCutoff x₀ r R) := by
  unfold ballCutoff
  refine contDiff_const.sub (Real.smoothTransition.contDiff.comp ?_)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) => ‖x - x₀‖ ^ 2) := by
    have hinner : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin n) => inner ℝ (x - x₀) (x - x₀)) :=
      (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    convert hinner using 1
    ext x
    rw [real_inner_self_eq_norm_sq]
  exact (h1.sub contDiff_const).div_const _

lemma ballCutoff_nonneg (x₀ : EuclideanSpace ℝ (Fin n)) (r R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ballCutoff x₀ r R x := by
  unfold ballCutoff
  linarith [Real.smoothTransition.le_one ((‖x - x₀‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2))]

lemma ballCutoff_le_one (x₀ : EuclideanSpace ℝ (Fin n)) (r R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ballCutoff x₀ r R x ≤ 1 := by
  unfold ballCutoff
  linarith [Real.smoothTransition.nonneg ((‖x - x₀‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2))]

lemma ballCutoff_eq_one_of_mem_closedBall {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall x₀ r) :
    ballCutoff x₀ r R x = 1 := by
  unfold ballCutoff
  have hden : 0 < R ^ 2 - r ^ 2 := by nlinarith
  have hnum : ‖x - x₀‖ ^ 2 - r ^ 2 ≤ 0 := by
    rw [mem_closedBall, dist_eq_norm] at hx
    nlinarith [norm_nonneg (x - x₀)]
  have hle : (‖x - x₀‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum hden.le
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma ballCutoff_eq_zero_of_le_dist {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) {x : EuclideanSpace ℝ (Fin n)} (hx : R ≤ dist x x₀) :
    ballCutoff x₀ r R x = 0 := by
  unfold ballCutoff
  have hden : 0 < R ^ 2 - r ^ 2 := by nlinarith
  rw [dist_eq_norm] at hx
  have hge : 1 ≤ (‖x - x₀‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2) := by
    rw [one_le_div hden]
    nlinarith [norm_nonneg (x - x₀)]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

lemma tsupport_ballCutoff_subset {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    tsupport (ballCutoff x₀ r R) ⊆ closedBall x₀ R := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  by_contra hnot
  rw [mem_closedBall, not_le] at hnot
  exact hx (ballCutoff_eq_zero_of_le_dist hr hrR hnot.le)

lemma hasCompactSupport_ballCutoff {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) :
    HasCompactSupport (ballCutoff x₀ r R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R)
    (subset_closure.trans (tsupport_ballCutoff_subset hr hrR))

lemma isSmoothTestOn_ballCutoff {U : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hsub : closedBall x₀ R ⊆ U) :
    IsSmoothTestOn U (ballCutoff x₀ r R) :=
  ⟨ballCutoff_contDiff x₀ r R, hasCompactSupport_ballCutoff hr hrR,
    (tsupport_ballCutoff_subset hr hrR).trans hsub⟩

/-- Universal upper bound on `|deriv Real.smoothTransition t|` on `ℝ`. -/
lemma exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
  by_cases ht0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds ht0] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · by_cases ht1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds ht1] with s hs
        exact Real.smoothTransition.one_of_one_le hs.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_right _ _)
    · push Not at ht0 ht1
      exact le_trans (by simpa [Real.norm_eq_abs] using hM t ⟨ht0, ht1⟩) (le_max_left _ _)

/-- Explicit universal gradient constant for `ballCutoff`. -/
def ballCutoffGradConst : ℝ :=
  2 * Classical.choose exists_bound_deriv_smoothTransition

lemma ballCutoffGradConst_pos : 0 < ballCutoffGradConst := by
  unfold ballCutoffGradConst
  have h := (Classical.choose_spec exists_bound_deriv_smoothTransition).1
  linarith

/-- Quantitative gradient bound `‖D(ballCutoff x₀ r R)(x)‖ ≤ C / (R - r)` uniform in
`n`, `x₀`, and `0 ≤ r < R`. -/
lemma norm_fderiv_ballCutoff_le {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (ballCutoff x₀ r R) x‖ ≤ ballCutoffGradConst / (R - r) := by
  set M := Classical.choose exists_bound_deriv_smoothTransition
  have hMpos : 0 < M := (Classical.choose_spec exists_bound_deriv_smoothTransition).1
  have hMbound : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M :=
    (Classical.choose_spec exists_bound_deriv_smoothTransition).2
  have hden : 0 < R ^ 2 - r ^ 2 := by nlinarith
  by_cases hxR : R < ‖x - x₀‖
  · have hev : ballCutoff x₀ r R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | R < dist y x₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      filter_upwards [hopen.mem_nhds (by simpa [dist_eq_norm] using hxR)] with y hy
      exact ballCutoff_eq_zero_of_le_dist hr hrR (le_of_lt hy)
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    exact div_nonneg ballCutoffGradConst_pos.le (sub_pos.mpr hrR).le
  · push Not at hxR
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y => (‖y - x₀‖ ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2)
    have hq_deriv : HasFDerivAt q
        (((2 / (R ^ 2 - r ^ 2)) : ℝ) • (innerSL ℝ (x - x₀))) x := by
      have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x₀)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := by
        have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (𝕜 := ℝ) x₀ x)
        rw [sub_zero] at h1
        exact h1
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2)
          ((2 : ℝ) • (innerSL ℝ (x - x₀))) x := by
        have h := hsub.inner ℝ hsub
        have hfun : (fun y : EuclideanSpace ℝ (Fin n) => ‖y - x₀‖ ^ 2) =
            fun y => inner ℝ (y - x₀) (y - x₀) := by
          ext y; exact (real_inner_self_eq_norm_sq (y - x₀)).symm
        rw [hfun]
        convert h using 1
        ext v
        simp only [smul_apply, comp_apply, prod_apply, id_apply, smul_eq_mul,
          fderivInnerCLM_apply, innerSL_apply_apply]
        rw [real_inner_comm]
        ring
      have hdiv : HasFDerivAt q
          (((R ^ 2 - r ^ 2)⁻¹ : ℝ) • ((2 : ℝ) • (innerSL ℝ (x - x₀)))) x := by
        have h := (hsq.sub_const (r ^ 2)).const_smul (R ^ 2 - r ^ 2)⁻¹
        convert h using 1
        ext y
        simp [q, div_eq_inv_mul]
      convert hdiv using 1
      ext v
      simp [smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q x)) (q x) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero (q x)).hasDerivAt
    have hcomp : HasFDerivAt (fun y => Real.smoothTransition (q y))
        ((deriv Real.smoothTransition (q x)) • (((2 / (R ^ 2 - r ^ 2)) : ℝ) •
          (innerSL ℝ (x - x₀)))) x :=
      hst.comp_hasFDerivAt x hq_deriv
    have hfull : HasFDerivAt (ballCutoff x₀ r R)
        (-((deriv Real.smoothTransition (q x)) • (((2 / (R ^ 2 - r ^ 2)) : ℝ) •
          (innerSL ℝ (x - x₀))))) x := by
      have h1 := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub hcomp
      rw [zero_sub] at h1
      exact h1
    rw [hfull.fderiv, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hinner_norm : ‖innerSL ℝ (x - x₀)‖ = ‖x - x₀‖ := by
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map (x - x₀)
    rw [hinner_norm, abs_of_pos (div_pos two_pos hden)]
    calc |deriv Real.smoothTransition (q x)| * (2 / (R ^ 2 - r ^ 2) * ‖x - x₀‖)
        ≤ M * (2 / (R ^ 2 - r ^ 2) * R) := by
          gcongr
          exact hMbound (q x)
      _ = (2 * M) / (R - r) * (R / (R + r)) := by
          have hRr : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
          have hRp : R + r ≠ 0 := by linarith
          have hfac : R ^ 2 - r ^ 2 = (R - r) * (R + r) := by ring
          rw [hfac]
          field_simp
      _ ≤ (2 * M) / (R - r) * 1 := by
          gcongr
          rw [div_le_one (by linarith)]
          linarith
      _ = ballCutoffGradConst / (R - r) := by
          simp [ballCutoffGradConst, M]

/-- Smooth cutoff equal to `1` on a compact subset `K` of an open set `U`, built directly from
Mathlib's `exists_open_between_and_isCompact_closure` and `exists_contDiff_support_eq_eq_one_iff`. -/
lemma exists_smoothCutoff_of_isCompact_subset_isOpen
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : EuclideanSpace ℝ (Fin n) → ℝ,
      IsSmoothTestOn U η ∧ (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧ (∀ x ∈ K, η x = 1) := by
  obtain ⟨V, hV_open, hKV, hVU, hV_comp⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨η, hη_cd, hη_rng, hη_supp, hη_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV_open hK.isClosed hKV
  have hts : tsupport η = closure V := by rw [tsupport, hη_supp]
  refine ⟨η, ⟨hη_cd, by rw [HasCompactSupport, hts]; exact hV_comp, by rw [hts]; exact hVU⟩,
    fun x => (hη_rng ⟨x, rfl⟩).1, fun x => (hη_rng ⟨x, rfl⟩).2, fun x hx => (hη_one x).mp hx⟩

/-- Every compact subset `K` of an open set `U` admits `δ > 0` such that `closedBall x δ ⊆ U` for
all `x ∈ K`, derived directly from Mathlib's `IsCompact.exists_cthickening_subset_open`. -/
lemma exists_pos_closedBall_subset_of_isCompact_subset_isOpen
    {K U : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, closedBall x δ ⊆ U := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨δ, hδ_pos, fun x hx y hy =>
    hδ_sub (Metric.closedBall_subset_cthickening hx δ hy)⟩

/-! ### Weak Partial Derivatives -/

/-- `g` is the weak `k`-th partial derivative of `u` on `U` (Evans §5.2.1). -/
def HasWeakPartialDerivOn (U : Set (EuclideanSpace ℝ (Fin n))) (k : Fin n)
    (u g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrableOn u U volume ∧
  LocallyIntegrableOn g U volume ∧
  ∀ φ, IsSmoothTestOn U φ →
    ∫ x in U, u x * partialDeriv k φ x = -∫ x in U, g x * φ x

lemma locallyIntegrableOn_of_memLp {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hu : MemLp u p (volume.restrict U)) :
    LocallyIntegrableOn u U volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable hp)

namespace HasWeakPartialDerivOn

variable {U V : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n}
variable {u u₁ u₂ g g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}

lemma mono (h : HasWeakPartialDerivOn U k u g) (hVU : V ⊆ U) :
    HasWeakPartialDerivOn V k u g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsSmoothTestOn U φ := hφ.mono hVU
  rw [hφ.integral_mul_partialDeriv_eq k u, ← hφU.integral_mul_partialDeriv_eq k u,
    hφ.integral_restrict_eq g, ← hφU.integral_restrict_eq g]
  exact h.2.2 φ hφU

lemma congr (h : HasWeakPartialDerivOn U k u₁ g₁)
    (hu : u₁ =ᵐ[volume.restrict U] u₂) (hg : g₁ =ᵐ[volume.restrict U] g₂) :
    HasWeakPartialDerivOn U k u₂ g₂ := by
  refine ⟨h.1.congr hu, h.2.1.congr hg, fun φ hφ => ?_⟩
  have h1 : ∫ x in U, u₁ x * partialDeriv k φ x = ∫ x in U, u₂ x * partialDeriv k φ x :=
    integral_congr_ae (hu.mono fun x hx => by simp [hx])
  have h2 : ∫ x in U, g₁ x * φ x = ∫ x in U, g₂ x * φ x :=
    integral_congr_ae (hg.mono fun x hx => by simp [hx])
  rw [← h1, ← h2]
  exact h.2.2 φ hφ

lemma zero (U : Set (EuclideanSpace ℝ (Fin n))) (k : Fin n) :
    HasWeakPartialDerivOn U k 0 0 := by
  refine ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ => ?_⟩
  simp

lemma add (h₁ : HasWeakPartialDerivOn U k u₁ g₁) (h₂ : HasWeakPartialDerivOn U k u₂ g₂) :
    HasWeakPartialDerivOn U k (fun x => u₁ x + u₂ x) (fun x => g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have h1 := integrableOn_mul_test h₁.1 (hφ.partialDeriv_test k)
  have h2 := integrableOn_mul_test h₂.1 (hφ.partialDeriv_test k)
  have h3 := integrableOn_mul_test h₁.2.1 hφ
  have h4 := integrableOn_mul_test h₂.2.1 hφ
  have hL : (fun x => (u₁ x + u₂ x) * partialDeriv k φ x) =
      (fun x => u₁ x * partialDeriv k φ x + u₂ x * partialDeriv k φ x) := by ext x; ring
  have hR : (fun x => (g₁ x + g₂ x) * φ x) = (fun x => g₁ x * φ x + g₂ x * φ x) := by ext x; ring
  rw [hL, hR, integral_add h1 h2, integral_add h3 h4, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

lemma neg (h : HasWeakPartialDerivOn U k u g) :
    HasWeakPartialDerivOn U k (fun x => -u x) (fun x => -g x) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ => ?_⟩
  simp only [neg_mul, integral_neg]
  rw [h.2.2 φ hφ]

lemma sub (h₁ : HasWeakPartialDerivOn U k u₁ g₁) (h₂ : HasWeakPartialDerivOn U k u₂ g₂) :
    HasWeakPartialDerivOn U k (fun x => u₁ x - u₂ x) (fun x => g₁ x - g₂ x) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

lemma smul (c : ℝ) (h : HasWeakPartialDerivOn U k u g) :
    HasWeakPartialDerivOn U k (fun x => c * u x) (fun x => c * g x) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun φ hφ => ?_⟩
  have hL : (fun x => (c * u x) * partialDeriv k φ x) =
      fun x => c * (u x * partialDeriv k φ x) := by ext x; ring
  have hR : (fun x => (c * g x) * φ x) = fun x => c * (g x * φ x) := by ext x; ring
  rw [hL, hR, integral_const_mul, integral_const_mul, h.2.2 φ hφ]
  ring

/-- Product rule for weak partial derivatives with a smooth multiplier `η ∈ C^∞(ℝ^n)`. -/
lemma mul_left_of_contDiff {η : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (h : HasWeakPartialDerivOn U k u g) :
    HasWeakPartialDerivOn U k (fun x => η x * u x)
      (fun x => partialDeriv k η x * u x + η x * g x) := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hdη : Continuous (partialDeriv k η) :=
    (hη1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨h.1.continuousOn_mul hη.continuous.continuousOn hU.isLocallyClosed,
    (h.1.continuousOn_mul hdη.continuousOn hU.isLocallyClosed).add
      (h.2.1.continuousOn_mul hη.continuous.continuousOn hU.isLocallyClosed), fun φ hφ => ?_⟩
  have hηφ : IsSmoothTestOn U (fun x => η x * φ x) := hφ.mul_left_of_contDiff hη
  have h1 := integrableOn_mul_test h.1 (hηφ.partialDeriv_test k)
  have h2 : IntegrableOn (fun x => u x * (partialDeriv k η x * φ x)) U volume :=
    integrableOn_mul_test h.1 (hφ.mul_left_of_contDiff
      ((ContinuousLinearMap.apply ℝ ℝ (stdBasis k)).contDiff.comp (hη.fderiv_right (by simp))))
  have h3 := integrableOn_mul_test h.2.1 hηφ
  have hprod : ∀ x, (η x * u x) * partialDeriv k φ x =
      u x * partialDeriv k (fun y => η y * φ y) x - u x * (partialDeriv k η x * φ x) := by
    intro x
    rw [partialDeriv_mul (hη1.differentiable one_ne_zero x)
      (hφ.contDiff_one.differentiable one_ne_zero x)]
    ring
  have hprodR : ∀ x, (partialDeriv k η x * u x + η x * g x) * φ x =
      u x * (partialDeriv k η x * φ x) + g x * (η x * φ x) := fun x => by ring
  simp_rw [hprod, hprodR]
  rw [integral_sub h1 h2, integral_add h2 h3, h.2.2 _ hηφ]
  ring

/-- Translation invariance of weak partial derivatives. -/
lemma comp_add_right {v : EuclideanSpace ℝ (Fin n)}
    (h : HasWeakPartialDerivOn U k u g) (hV : IsOpen V) (hsub : ∀ x ∈ V, x + v ∈ U) :
    HasWeakPartialDerivOn V k (fun x => u (x + v)) (fun x => g (x + v)) := by
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin n) => x + v) V U := fun x hx => hsub x hx
  have hloc_u : LocallyIntegrableOn (fun x => u (x + v)) V volume := by
    rw [locallyIntegrableOn_iff hV.isLocallyClosed]
    intro K hKV hK
    have hK' : IsCompact ((fun x => x + v) '' K) := hK.image (continuous_id.add continuous_const)
    have hK'U : (fun x => x + v) '' K ⊆ U := image_subset_iff.mpr (hKV.trans hmaps)
    have hint : IntegrableOn u ((fun x => x + v) '' K) volume :=
      h.1.integrableOn_compact_subset hK'U hK'
    have hcomp := (measurePreserving_add_right volume v).integrableOn_comp_preimage
      (Homeomorph.addRight v).measurableEmbedding (f := u) (s := (fun x => x + v) '' K)
    have hpre : (fun x => x + v) ⁻¹' ((fun x => x + v) '' K) = K :=
      preimage_image_eq K (add_left_injective v)
    rw [hpre] at hcomp
    exact hcomp.mpr hint
  have hloc_g : LocallyIntegrableOn (fun x => g (x + v)) V volume := by
    rw [locallyIntegrableOn_iff hV.isLocallyClosed]
    intro K hKV hK
    have hK' : IsCompact ((fun x => x + v) '' K) := hK.image (continuous_id.add continuous_const)
    have hK'U : (fun x => x + v) '' K ⊆ U := image_subset_iff.mpr (hKV.trans hmaps)
    have hint : IntegrableOn g ((fun x => x + v) '' K) volume :=
      h.2.1.integrableOn_compact_subset hK'U hK'
    have hcomp := (measurePreserving_add_right volume v).integrableOn_comp_preimage
      (Homeomorph.addRight v).measurableEmbedding (f := g) (s := (fun x => x + v) '' K)
    have hpre : (fun x => x + v) ⁻¹' ((fun x => x + v) '' K) = K :=
      preimage_image_eq K (add_left_injective v)
    rw [hpre] at hcomp
    exact hcomp.mpr hint
  refine ⟨hloc_u, hloc_g, fun φ hφ => ?_⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ (y - v)
  have hψ_test : IsSmoothTestOn U ψ := by
    refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · exact hφ.2.1.comp_homeomorph (Homeomorph.subRight v)
    · have hts : tsupport ψ = (fun x => x + v) '' tsupport φ := by
        have h1 : tsupport ψ = (Homeomorph.subRight v) ⁻¹' tsupport φ :=
          tsupport_comp_eq_preimage φ (Homeomorph.subRight v)
        rw [h1]
        ext y
        constructor
        · intro hy
          exact ⟨y - v, hy, sub_add_cancel y v⟩
        · rintro ⟨x, hx, rfl⟩
          simpa [Homeomorph.subRight] using hx
      rw [hts]
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hsub x (hφ.2.2 hx)
  have hpd : ∀ x, partialDeriv k φ x = partialDeriv k ψ (x + v) := by
    intro x
    have h1 := partialDeriv_comp_add_right (k := k) (f := ψ) v x
    have h2 : (fun y => ψ (y + v)) = φ := by ext y; simp [ψ]
    rw [h2] at h1
    exact h1
  rw [hφ.integral_mul_partialDeriv_eq k (fun x => u (x + v)),
    hφ.integral_restrict_eq (fun x => g (x + v))]
  have hL : ∫ x, u (x + v) * partialDeriv k φ x = ∫ y, u y * partialDeriv k ψ y := by
    simp_rw [hpd]
    exact integral_add_right_eq_self (fun y => u y * partialDeriv k ψ y) v
  have hR : ∫ x, g (x + v) * φ x = ∫ y, g y * ψ y := by
    have hEq : (fun x => g (x + v) * φ x) = fun x => g (x + v) * ψ (x + v) := by
      ext x; simp [ψ]
    rw [hEq]
    exact integral_add_right_eq_self (fun y => g y * ψ y) v
  rw [hL, hR, ← hψ_test.integral_mul_partialDeriv_eq k u, ← hψ_test.integral_restrict_eq g]
  exact h.2.2 ψ hψ_test

/-- Classical `C¹` functions have their classical partial derivatives as weak derivatives. -/
lemma of_contDiff {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 1 u) (k : Fin n) :
    HasWeakPartialDerivOn U k u (partialDeriv k u) := by
  have hdu_cont : Continuous (partialDeriv k u) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hu.continuous.locallyIntegrable.locallyIntegrableOn U,
    hdu_cont.locallyIntegrable.locallyIntegrableOn U, fun φ hφ => ?_⟩
  rw [hφ.integral_mul_partialDeriv_eq k u, hφ.integral_restrict_eq (partialDeriv k u)]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdu_cont.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hu.continuous.mul (hφ.continuous_partialDeriv k)).integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_partialDeriv k).mul_left)
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun x _ => hu.differentiable one_ne_zero x)
    (fun x _ => hφ.contDiff_one.differentiable one_ne_zero x)

end HasWeakPartialDerivOn

/-! ### Friedrichs Mollification -/

/-- Friedrichs mollification of `u` with a smooth normalized bump function `φ`. -/
def mollify (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] u

lemma mollify_apply (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mollify φ u x = ∫ y, φ.normed volume (x - y) * u y := by
  unfold mollify
  rw [convolution_lsmul_swap]
  rfl

lemma mollify_apply_sub (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mollify φ u x = ∫ t, φ.normed volume t * u (x - t) := by
  unfold mollify
  rw [convolution_lsmul]
  rfl

/-- Smooth bump function centered at `0` with outer radius `ε > 0`. -/
def stdMollifier (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

lemma mollify_contDiff (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrable u volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify φ u) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hu

lemma mollify_tsupport_subset (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hu : ∀ x, x ∉ K → u x = 0) :
    tsupport (mollify φ u) ⊆ K + closedBall (0 : EuclideanSpace ℝ (Fin n)) φ.rOut := by
  have hclosed : IsClosed (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) φ.rOut) :=
    (hK.add (isCompact_closedBall 0 φ.rOut)).isClosed
  refine closure_minimal ?_ hclosed
  intro x hx
  have hsub := support_convolution_subset (f := φ.normed volume) (g := u) (L := lsmul ℝ ℝ)
    (μ := volume) hx
  rw [add_comm] at hsub
  rcases Set.mem_add.mp hsub with ⟨y, hy, t, ht, rfl⟩
  have hyK : y ∈ K := by
    by_contra hy'
    exact hy (hu y hy')
  have htB : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) φ.rOut := by
    rw [φ.support_normed_eq] at ht
    exact ball_subset_closedBall ht
  exact Set.add_mem_add hyK htB

lemma eLpNorm_two_eq_lintegral_sq {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf, eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

lemma mollify_sq_le (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    (mollify φ u x) ^ 2 ≤ ∫ t, φ.normed volume t * (u (x - t)) ^ 2 := by
  rw [mollify_apply_sub]
  have hφ_nn : ∀ t, 0 ≤ φ.normed volume t := fun t => φ.nonneg_normed t
  have hφ_int : Integrable (φ.normed volume) volume :=
    φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hshift : MemLp (fun t => u (x - t)) 2 volume :=
    hu.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hφ_bdd : ∃ C, ∀ t, ‖φ.normed volume t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (φ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuousOn
      φ.continuous_normed.continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ∈ tsupport (φ.normed volume)
    · exact le_trans (hC t ht) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_right _ _
  have hu2_int : Integrable (fun t => φ.normed volume t * (u (x - t)) ^ 2) volume := by
    obtain ⟨C, hC⟩ := hφ_bdd
    have hsq : Integrable (fun t => (u (x - t)) ^ 2) volume := hshift.integrable_sq
    exact hsq.bdd_mul φ.continuous_normed.aestronglyMeasurable (Eventually.of_forall hC)
  have hmul_int : Integrable (fun t => φ.normed volume t * u (x - t)) volume := by
    have h1 : MemLp (φ.normed volume) 2 volume :=
      φ.continuous_normed.memLp_of_hasCompactSupport φ.hasCompactSupport_normed
    exact h1.integrable_mul hshift
  set c : ℝ := ∫ t, φ.normed volume t * u (x - t)
  have h0 : 0 ≤ ∫ t, φ.normed volume t * (u (x - t) - c) ^ 2 :=
    integral_nonneg fun t => mul_nonneg (hφ_nn t) (sq_nonneg _)
  have hexp : ∫ t, φ.normed volume t * (u (x - t) - c) ^ 2 =
      (∫ t, φ.normed volume t * (u (x - t)) ^ 2) -
      2 * c * (∫ t, φ.normed volume t * u (x - t)) +
      c ^ 2 * (∫ t, φ.normed volume t) := by
    have hfun : (fun t => φ.normed volume t * (u (x - t) - c) ^ 2) =
        (fun t => (φ.normed volume t * (u (x - t)) ^ 2 -
          2 * c * (φ.normed volume t * u (x - t))) + c ^ 2 * φ.normed volume t) := by
      ext t; ring
    rw [hfun,
      integral_add (f := fun t => φ.normed volume t * (u (x - t)) ^ 2 -
          2 * c * (φ.normed volume t * u (x - t)))
        (g := fun t => c ^ 2 * φ.normed volume t)
        (hu2_int.sub (hmul_int.const_mul (2 * c))) (hφ_int.const_mul (c ^ 2)),
      integral_sub hu2_int (hmul_int.const_mul (2 * c)),
      integral_const_mul, integral_const_mul]
  rw [hexp, φ.integral_normed] at h0
  nlinarith

/-- Young's `L²` inequality for Friedrichs mollification: `∫ (mollify φ u)² ≤ ∫ u²`. -/
lemma lintegral_mollify_sq_le (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) :
    ∫⁻ x, ENNReal.ofReal ((mollify φ u x) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((u x) ^ 2) := by
  have hφ_bdd : ∃ C, ∀ t, ‖φ.normed volume t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (φ.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuousOn
      φ.continuous_normed.continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ∈ tsupport (φ.normed volume)
    · exact le_trans (hC t ht) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
      exact le_max_right _ _
  have h1 : ∀ x, ENNReal.ofReal ((mollify φ u x) ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal (φ.normed volume t * (u (x - t)) ^ 2) := by
    intro x
    obtain ⟨C, hC⟩ := hφ_bdd
    have hshift : MemLp (fun t => u (x - t)) 2 volume :=
      hu.comp_measurePreserving (volume.measurePreserving_sub_left x)
    have hu2_int : Integrable (fun t => φ.normed volume t * (u (x - t)) ^ 2) volume :=
      hshift.integrable_sq.bdd_mul φ.continuous_normed.aestronglyMeasurable
        (Eventually.of_forall hC)
    rw [← ofReal_integral_eq_lintegral_ofReal hu2_int
      (Eventually.of_forall fun t => mul_nonneg (φ.nonneg_normed t) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (mollify_sq_le φ hu x)
  have hmeas : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (φ.normed volume p.2 * (u (p.1 - p.2)) ^ 2)) (volume.prod volume) := by
    have hm1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        φ.normed volume p.2) (volume.prod volume) :=
      (φ.continuous_normed.comp continuous_snd).aemeasurable
    have hmp : MeasurePreserving
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (p.1 - p.2, p.2))
        (volume.prod volume) (volume.prod volume) :=
      MeasureTheory.measurePreserving_sub_prod volume volume
    have hq : QuasiMeasurePreserving
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1 - p.2)
        (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp hmp.quasiMeasurePreserving
    have hm2 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        (u (p.1 - p.2)) ^ 2) (volume.prod volume) :=
      (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hq).pow_const 2
    exact (hm1.mul hm2).ennreal_ofReal
  calc ∫⁻ x, ENNReal.ofReal ((mollify φ u x) ^ 2)
      ≤ ∫⁻ x, ∫⁻ t, ENNReal.ofReal (φ.normed volume t * (u (x - t)) ^ 2) :=
        lintegral_mono h1
    _ = ∫⁻ t, ∫⁻ x, ENNReal.ofReal (φ.normed volume t * (u (x - t)) ^ 2) :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ∫⁻ x, ENNReal.ofReal ((u (x - t)) ^ 2) := by
        refine lintegral_congr fun t => ?_
        simp_rw [ENNReal.ofReal_mul (φ.nonneg_normed t)]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ t, ENNReal.ofReal (φ.normed volume t) * ∫⁻ y, ENNReal.ofReal ((u y) ^ 2) := by
        refine lintegral_congr fun t => ?_
        congr 1
        exact lintegral_sub_right_eq_self (fun y => ENNReal.ofReal ((u y) ^ 2)) t
    _ = (∫⁻ t, ENNReal.ofReal (φ.normed volume t)) * ∫⁻ y, ENNReal.ofReal ((u y) ^ 2) :=
        lintegral_mul_const' _ _ (by
          have hsq := hu.integrable_sq
          rw [← ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_ne_top)
    _ = ∫⁻ y, ENNReal.ofReal ((u y) ^ 2) := by
        have hφ_int : Integrable (φ.normed volume) volume :=
          φ.continuous_normed.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
        rw [← ofReal_integral_eq_lintegral_ofReal hφ_int
            (Eventually.of_forall fun t => φ.nonneg_normed t),
          φ.integral_normed, ENNReal.ofReal_one, one_mul]

lemma memLp_mollify (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) :
    MemLp (mollify φ u) 2 volume := by
  have hcont : Continuous (mollify φ u) :=
    (mollify_contDiff φ (hu.locallyIntegrable one_le_two)).continuous
  rw [memLp_iff, eLpNorm_two_eq_lintegral_sq hcont.aestronglyMeasurable]
  have hfin : ∫⁻ x, ENNReal.ofReal ((u x) ^ 2) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hu.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (lt_of_le_of_lt (lintegral_mollify_sq_le φ hu) hfin).ne

lemma eLpNorm_mollify_le (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) :
    eLpNorm (mollify φ u) 2 volume ≤ eLpNorm u 2 volume := by
  rw [eLpNorm_two_eq_lintegral_sq (memLp_mollify φ hu).aestronglyMeasurable,
    eLpNorm_two_eq_lintegral_sq hu.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (lintegral_mollify_sq_le φ hu) (by norm_num)

lemma mollify_sub (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (x : EuclideanSpace ℝ (Fin n)) :
    mollify φ (fun y => u y - v y) x = mollify φ u x - mollify φ v x := by
  simp only [mollify_apply_sub]
  have h1 : MemLp (φ.normed volume) 2 volume :=
    φ.continuous_normed.memLp_of_hasCompactSupport φ.hasCompactSupport_normed
  have hmp := volume.measurePreserving_sub_left x
  have hiu : Integrable (fun t => φ.normed volume t * u (x - t)) volume :=
    h1.integrable_mul (hu.comp_measurePreserving hmp)
  have hiv : Integrable (fun t => φ.normed volume t * v (x - t)) volume :=
    h1.integrable_mul (hv.comp_measurePreserving hmp)
  have hsub : (fun t => φ.normed volume t * (u (x - t) - v (x - t))) =
      fun t => φ.normed volume t * u (x - t) - φ.normed volume t * v (x - t) := by ext t; ring
  rw [hsub, integral_sub hiu hiv]

/-- `L²`-convergence of Friedrichs mollifiers `mollify (φ m) u → u` in `L²(ℝ^n)`. -/
lemma mollify_tendsto_L2 {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemLp u 2 volume) :
    Tendsto (fun i => ∫ x, (mollify (φ i) u x - u x) ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε_pos : 0 < Real.sqrt (ε / 2) / 3 := by positivity
  obtain ⟨g, hgc, hge, hg_cont, hg_lp⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (show ENNReal.ofReal (Real.sqrt (ε / 2) / 3) ≠ 0 from (ENNReal.ofReal_pos.mpr hε_pos).ne')
  have hgu : UniformContinuous g := hgc.uniformContinuous_of_continuous hg_cont
  let K := tsupport g + closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hK_compact : IsCompact K := IsCompact.add hgc (isCompact_closedBall 0 1)
  have hK_fin : volume K < ⊤ := hK_compact.measure_lt_top
  set V := (volume K).toReal + 1
  have hV_pos : 0 < V := by positivity
  set δ_val := Real.sqrt (ε / 2) / (3 * Real.sqrt V)
  have hδ_val_pos : 0 < δ_val := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hgu δ_val hδ_val_pos
  have hev : ∀ᶠ i in l, (φ i).rOut < min δ 1 := by
    have hlt : min δ 1 > 0 := lt_min hδ_pos zero_lt_one
    exact hφ.eventually (gt_mem_nhds hlt)
  filter_upwards [hev] with i hi
  have hiδ : (φ i).rOut < δ := lt_of_lt_of_le hi (min_le_left _ _)
  have hi1 : (φ i).rOut < 1 := lt_of_lt_of_le hi (min_le_right _ _)
  have hdist_g : ∀ x, |mollify (φ i) g x - g x| ≤ δ_val := by
    intro x
    have h := ContDiffBump.dist_normed_convolution_le (φ := φ i) (g := g) (μ := volume) (x₀ := x)
      (ε := δ_val) hg_cont.aestronglyMeasurable fun y hy => by
        rw [mem_ball] at hy
        exact (hδ (lt_trans hy hiδ)).le
    simpa [mollify, Real.dist_eq] using h
  have hsupp_g : ∀ x, x ∉ K → mollify (φ i) g x - g x = 0 := by
    intro x hx
    have h1 : x ∉ tsupport g := fun h => hx (by
      have : x = x + 0 := by simp
      rw [this]
      exact Set.add_mem_add h (mem_closedBall_self zero_le_one))
    have h2 : x ∉ tsupport (mollify (φ i) g) := by
      intro hmem
      have hsub := mollify_tsupport_subset (φ i) hgc
        (fun y hy => image_eq_zero_of_notMem_tsupport hy) hmem
      rcases Set.mem_add.mp hsub with ⟨y, hy, t, ht, rfl⟩
      rw [mem_closedBall, dist_zero_right] at ht
      have ht1 : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_closedBall, dist_zero_right]; linarith
      exact hx (Set.add_mem_add hy ht1)
    rw [image_eq_zero_of_notMem_tsupport h2, image_eq_zero_of_notMem_tsupport h1, sub_zero]
  have hL2_g : eLpNorm (fun x => mollify (φ i) g x - g x) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (ε / 2) / 3) := by
    have hmeas_g : AEStronglyMeasurable (fun x => mollify (φ i) g x - g x) volume :=
      (memLp_mollify (φ i) hg_lp).aestronglyMeasurable.sub hg_lp.aestronglyMeasurable
    rw [eLpNorm_two_eq_lintegral_sq hmeas_g]
    have hle : ∫⁻ x, ENNReal.ofReal ((mollify (φ i) g x - g x) ^ 2) ≤
        ENNReal.ofReal (δ_val ^ 2) * volume K := by
      calc ∫⁻ x, ENNReal.ofReal ((mollify (φ i) g x - g x) ^ 2)
          = ∫⁻ x in K, ENNReal.ofReal ((mollify (φ i) g x - g x) ^ 2) := by
            rw [← lintegral_indicator hK_compact.measurableSet]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ K
            · simp [hx]
            · simp [hx, hsupp_g x hx]
        _ ≤ ∫⁻ _ in K, ENNReal.ofReal (δ_val ^ 2) := by
            refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
            have hab := hdist_g x
            have hnn : 0 ≤ |mollify (φ i) g x - g x| := abs_nonneg _
            nlinarith [sq_abs (mollify (φ i) g x - g x)]
        _ = ENNReal.ofReal (δ_val ^ 2) * volume K := by simp
    have hvol_le : volume K ≤ ENNReal.ofReal V := by
      rw [← ENNReal.ofReal_toReal hK_fin.ne]
      exact ENNReal.ofReal_le_ofReal (by simp [V])
    calc (∫⁻ x, ENNReal.ofReal ((mollify (φ i) g x - g x) ^ 2)) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal (δ_val ^ 2) * volume K) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hle (by norm_num)
      _ ≤ (ENNReal.ofReal (δ_val ^ 2) * ENNReal.ofReal V) ^ (1 / (2 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal ((δ_val ^ 2 * V) ^ (1 / (2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ = ENNReal.ofReal (Real.sqrt (ε / 2) / 3) := by
          congr 1
          have hcalc : δ_val ^ 2 * V = (Real.sqrt (ε / 2) / 3) ^ 2 := by
            simp only [δ_val]
            have hsqV : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV_pos.le
            field_simp [hV_pos.ne', (Real.sqrt_pos.mpr hV_pos).ne']
            linarith [hsqV]
          rw [hcalc, ← Real.sqrt_eq_rpow, Real.sqrt_sq hε_pos.le]
  have htri : eLpNorm (fun x => mollify (φ i) u x - u x) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (ε / 2)) := by
    have hsplit : (fun x => mollify (φ i) u x - u x) =
        (fun x => mollify (φ i) (fun y => u y - g y) x + (mollify (φ i) g x - g x)) +
        (fun x => g x - u x) := by
      ext x
      simp only [Pi.add_apply, mollify_sub (φ i) hu hg_lp x]
      ring
    have hm_ug : MemLp (mollify (φ i) (fun y => u y - g y)) 2 volume :=
      memLp_mollify (φ i) (hu.sub hg_lp)
    have hm_g : MemLp (fun x => mollify (φ i) g x - g x) 2 volume :=
      (memLp_mollify (φ i) hg_lp).sub hg_lp
    have hgu_lp : MemLp (fun x => g x - u x) 2 volume := hg_lp.sub hu
    have hgu_norm : eLpNorm (fun x => g x - u x) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (ε / 2) / 3) := by
      have heq : (fun x => g x - u x) = -(u - g) := by ext x; simp
      rw [heq, eLpNorm_neg]
      exact hge
    have hm_ug_norm : eLpNorm (mollify (φ i) (fun y => u y - g y)) 2 volume ≤
        ENNReal.ofReal (Real.sqrt (ε / 2) / 3) :=
      le_trans (eLpNorm_mollify_le (φ i) (hu.sub hg_lp)) hge
    calc eLpNorm (fun x => mollify (φ i) u x - u x) 2 volume
        ≤ eLpNorm (fun x => mollify (φ i) (fun y => u y - g y) x +
            (mollify (φ i) g x - g x)) 2 volume + eLpNorm (fun x => g x - u x) 2 volume := by
          rw [hsplit]
          exact eLpNorm_add_le one_le_two
      _ ≤ (eLpNorm (mollify (φ i) (fun y => u y - g y)) 2 volume +
            eLpNorm (fun x => mollify (φ i) g x - g x) 2 volume) +
            eLpNorm (fun x => g x - u x) 2 volume := by
          gcongr
          exact eLpNorm_add_le one_le_two
      _ ≤ (ENNReal.ofReal (Real.sqrt (ε / 2) / 3) + ENNReal.ofReal (Real.sqrt (ε / 2) / 3)) +
            ENNReal.ofReal (Real.sqrt (ε / 2) / 3) := by
          gcongr
      _ = ENNReal.ofReal (Real.sqrt (ε / 2)) := by
          rw [← ENNReal.ofReal_add hε_pos.le hε_pos.le,
            ← ENNReal.ofReal_add (by positivity) hε_pos.le]
          congr 1
          ring
  have hsq_le : ∫ x, (mollify (φ i) u x - u x) ^ 2 ≤ ε / 2 := by
    have hmem : MemLp (fun x => mollify (φ i) u x - u x) 2 volume :=
      (memLp_mollify (φ i) hu).sub hu
    have hpow := ENNReal.rpow_le_rpow htri (show (0 : ℝ) ≤ 2 by norm_num)
    rw [eLpNorm_two_eq_lintegral_sq hmem.aestronglyMeasurable, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num), ENNReal.rpow_one, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hε2_pos.le,
      ← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _)] at hpow
    exact (ENNReal.ofReal_le_ofReal_iff hε2_pos.le).mp hpow
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

/-- Pointwise partial derivative of a Friedrichs mollification, derived directly from Mathlib's
`HasCompactSupport.hasFDerivAt_convolution_left`. -/
lemma partialDeriv_mollify_eq_integral (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : LocallyIntegrable w volume)
    (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv k (mollify φ w) x =
      ∫ y, partialDeriv k (φ.normed volume) (x - y) * w y := by
  let L := (lsmul ℝ ℝ (E := ℝ)).precompL (EuclideanSpace ℝ (Fin n))
  have hfd : HasFDerivAt (mollify φ w) ((fderiv ℝ (φ.normed volume) ⋆[L, volume] w) x) x :=
    (φ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left
      (lsmul ℝ ℝ) (φ.contDiff_normed (n := (1 : ℕ∞))) hw x
  have hconv_int : ConvolutionExistsAt (fderiv ℝ (φ.normed volume)) w x L volume :=
    ((φ.hasCompactSupport_normed (μ := volume)).fderiv ℝ).convolutionExists_left L
      ((φ.contDiff_normed (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero) hw x
  have heval : partialDeriv k (mollify φ w) x =
      (ContinuousLinearMap.apply ℝ ℝ (stdBasis k))
        ((fderiv ℝ (φ.normed volume) ⋆[L, volume] w) x) :=
    congrArg (fun T => T (stdBasis k)) hfd.fderiv
  rw [heval, convolution_def, ← ContinuousLinearMap.integral_comp_comm _ hconv_int]
  have hbody : (fun t => (ContinuousLinearMap.apply ℝ ℝ (stdBasis k))
      (L (fderiv ℝ (φ.normed volume) t) (w (x - t)))) =
      fun t => partialDeriv k (φ.normed volume) t * w (x - t) := by
    ext t
    simp [L, partialDeriv]
  rw [hbody]
  simpa [sub_sub_cancel] using
    integral_sub_left_eq_self (fun y => partialDeriv k (φ.normed volume) (x - y) * w y) volume x

/-- Commutation of Friedrichs mollification with weak partial derivatives. -/
lemma mollify_partialDeriv_eq (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {U : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n}
    {u g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasWeakPartialDerivOn U k u g)
    (hu_loc : LocallyIntegrable (U.indicator u) volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : closedBall x φ.rOut ⊆ U) :
    partialDeriv k (mollify φ (U.indicator u)) x = mollify φ (U.indicator g) x := by
  rw [partialDeriv_mollify_eq_integral φ hu_loc k x, mollify_apply]
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => φ.normed volume (x - y)
  have hψ_test : IsSmoothTestOn U ψ := by
    refine ⟨φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
      φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x), ?_⟩
    have hts : tsupport ψ = closedBall x φ.rOut := by
      have h1 := tsupport_comp_eq_preimage (φ.normed volume) (Homeomorph.subLeft x)
      change tsupport ((φ.normed volume) ∘ (Homeomorph.subLeft x)) = _
      rw [h1, φ.tsupport_normed_eq]
      ext y
      simp [Homeomorph.subLeft, mem_closedBall, dist_eq_norm, norm_sub_rev]
    rw [hts]
    exact hx
  have hpd_ψ : ∀ y, partialDeriv k (φ.normed volume) (x - y) = -partialDeriv k ψ y := by
    intro y
    have hdiff : DifferentiableAt ℝ (φ.normed volume) (x - y) :=
      (φ.contDiff_normed (n := (1 : ℕ∞))).differentiable one_ne_zero (x - y)
    have := partialDeriv_comp_sub_left (k := k) (f := φ.normed volume) x y hdiff
    linarith
  have hL : ∫ y, partialDeriv k (φ.normed volume) (x - y) * U.indicator u y =
      -∫ y in U, u y * partialDeriv k ψ y := by
    rw [hψ_test.integral_mul_partialDeriv_eq k u, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hpd_ψ y]
    by_cases hy : y ∈ U
    · simp [hy]; ring
    · have h0 := (hψ_test.partialDeriv_test k).eq_zero_of_notMem hy
      simp [hy, h0]
  have hR : ∫ y, φ.normed volume (x - y) * U.indicator g y = ∫ y in U, g y * ψ y := by
    rw [hψ_test.integral_restrict_eq g]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ U
    · simp [ψ, hy, mul_comm]
    · simp [ψ, hy, hψ_test.eq_zero_of_notMem hy]
  rw [hL, hR, h.2.2 ψ hψ_test, neg_neg]

/-! ### Fundamental Lemma of Calculus of Variations & Uniqueness of Weak Derivatives -/

/-- Uniqueness of weak partial derivatives a.e. on an open set `U`, derived directly from
Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`. -/
theorem HasWeakPartialDerivOn.ae_eq {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {k : Fin n} {u g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : HasWeakPartialDerivOn U k u g₁) (h₂ : HasWeakPartialDerivOn U k u g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₁.2.1.sub h₂.2.1)
    fun φ hφ_cd hφ_cs hφ_ts => by
      have hφ : IsSmoothTestOn U φ := ⟨hφ_cd, hφ_cs, hφ_ts⟩
      have h1 := integrableOn_mul_test h₁.2.1 hφ
      have h2 := integrableOn_mul_test h₂.2.1 hφ
      have hcomm : (fun x => φ x • (g₁ - g₂) x) = fun x => (g₁ x - g₂ x) * φ x := by
        ext x; simp [Pi.sub_apply, smul_eq_mul, mul_comm]
      rw [hcomm, ← hφ.integral_restrict_eq (fun x => g₁ x - g₂ x)]
      have hsub : (fun x => (g₁ x - g₂ x) * φ x) = fun x => g₁ x * φ x - g₂ x * φ x := by
        ext x; ring
      rw [hsub, integral_sub h1 h2]
      have heq := h₁.2.2 φ hφ
      rw [h₂.2.2 φ hφ] at heq
      linarith
  exact (ae_restrict_iff' hU.measurableSet).mpr
    (hae.mono fun x hx hxU => sub_eq_zero.mp (hx hxU))

/-! ### Unbundled Sobolev Predicates `H¹`, `H²`, and `H²_loc` -/

/-- `g` is the `L²(U)` weak gradient of `u ∈ L²(U)`. -/
def HasH1GradOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict U) ∧
  ∀ k : Fin n, MemLp (g k) 2 (volume.restrict U) ∧ HasWeakPartialDerivOn U k u (g k)

/-- Unbundled Sobolev membership `u ∈ H¹(U)`. -/
def MemH1On (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ g, HasH1GradOn U u g

/-- `g` is the weak gradient and `h` is the weak Hessian (`h k j = ∂_j g_k`) of `u` in `L²(U)`. -/
def HasH2DerivsOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (h : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  HasH1GradOn U u g ∧
  ∀ k j : Fin n, MemLp (h k j) 2 (volume.restrict U) ∧ HasWeakPartialDerivOn U j (g k) (h k j)

/-- Unbundled Sobolev membership `u ∈ H²(U)`. -/
def MemH2On (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ g h, HasH2DerivsOn U u g h

/-- Unbundled local Sobolev membership `u ∈ H²_loc(U)` (Evans §5.2.1 / §6.3.1):
`u ∈ H²(V)` for every open `V ⊂⊂ U` (`IsCompact (closure V)` and `closure V ⊆ U`). -/
def MemH2LocOn (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ V : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen V → IsCompact (closure V) → closure V ⊆ U → MemH2On V u

lemma HasH1GradOn.mono {U V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (h : HasH1GradOn U u g) (hVU : V ⊆ U) :
    HasH1GradOn V u g :=
  ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    fun k => ⟨(h.2 k).1.mono_measure (Measure.restrict_mono hVU le_rfl), (h.2 k).2.mono hVU⟩⟩

/-! ### Hilbert Spaces `H¹(U)` and `H¹₀(U)` (Evans §5.2.2) -/

/-- Ambient Hilbert space `L²(U) × (Fin n → L²(U))` with the Euclidean `ℓ²` product norm. -/
abbrev AmbientH1 (U : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  WithLp 2 (Lp ℝ 2 (volume.restrict U) × WithLp 2 (Fin n → Lp ℝ 2 (volume.restrict U)))

/-- Extract the function component `u ∈ L²(U)` from an element of `AmbientH1 U`. -/
abbrev ambientVal {U : Set (EuclideanSpace ℝ (Fin n))} (x : AmbientH1 U) :
    Lp ℝ 2 (volume.restrict U) :=
  WithLp.fst x

/-- Extract the `k`-th gradient component `g_k ∈ L²(U)` from an element of `AmbientH1 U`. -/
abbrev ambientGrad {U : Set (EuclideanSpace ℝ (Fin n))} (x : AmbientH1 U) (k : Fin n) :
    Lp ℝ 2 (volume.restrict U) :=
  (WithLp.snd x).ofLp k

lemma ambientH1_norm_sq {U : Set (EuclideanSpace ℝ (Fin n))} (x : AmbientH1 U) :
    ‖x‖ ^ 2 = ‖ambientVal x‖ ^ 2 + ∑ k : Fin n, ‖ambientGrad x k‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  exact PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin n => Lp ℝ 2 (volume.restrict U)) (WithLp.snd x)

lemma lp_norm_sq_eq_integral {U : Set (EuclideanSpace ℝ (Fin n))}
    (f : Lp ℝ 2 (volume.restrict U)) :
    ‖f‖ ^ 2 = ∫ x in U, (f x) ^ 2 := by
  have h1 : inner ℝ f f = ∫ x in U, (f x) ^ 2 := by
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [sq]
  rw [← real_inner_self_eq_norm_sq, h1]

/-- The Sobolev graph submodule `H¹(U)` inside `L²(U) × (Fin n → L²(U))`. -/
def H1Submodule (U : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℝ (AmbientH1 U) where
  carrier := {x | ∀ k : Fin n, HasWeakPartialDerivOn U k (ambientVal x) (ambientGrad x k)}
  add_mem' := by
    intro x y hx hy k
    have hadd := (hx k).add (hy k)
    refine hadd.congr ?_ ?_
    · exact (Lp.coeFn_add (ambientVal x) (ambientVal y)).symm
    · exact (Lp.coeFn_add (ambientGrad x k) (ambientGrad y k)).symm
  zero_mem' := by
    intro k
    refine (HasWeakPartialDerivOn.zero U k).congr ?_ ?_
    · exact (Lp.coeFn_zero ℝ 2 (volume.restrict U)).symm
    · exact (Lp.coeFn_zero ℝ 2 (volume.restrict U)).symm
  smul_mem' := by
    intro c x hx k
    have hsmul := (hx k).smul c
    refine hsmul.congr ?_ ?_
    · exact (Lp.coeFn_smul c (ambientVal x)).symm
    · exact (Lp.coeFn_smul c (ambientGrad x k)).symm

/-- Completeness of `H¹(U)` (Evans §5.2.2, Theorem 1): `H1Submodule U` is closed in `AmbientH1 U`. -/
theorem isClosed_H1Submodule (U : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (H1Submodule U : Set (AmbientH1 U)) := by
  have hchar : (H1Submodule U : Set (AmbientH1 U)) =
      ⋂ k : Fin n, ⋂ φ : {φ : EuclideanSpace ℝ (Fin n) → ℝ // IsSmoothTestOn U φ},
        {x : AmbientH1 U |
          inner ℝ (ambientVal x) ((φ.2.memLp_partialDeriv_restrict k 2).toLp (partialDeriv k φ.1)) +
          inner ℝ (ambientGrad x k) ((φ.2.memLp_restrict 2).toLp φ.1) = 0} := by
    ext x
    simp only [SetLike.mem_coe, H1Submodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, mem_ofPred_eq, mem_iInter, Subtype.forall]
    constructor
    · intro hx k φ hφ
      have hL : inner ℝ (ambientVal x) ((hφ.memLp_partialDeriv_restrict k 2).toLp (partialDeriv k φ)) =
          ∫ y in U, ambientVal x y * partialDeriv k φ y := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hφ.memLp_partialDeriv_restrict k 2).coeFn_toLp] with y hy
        simp [RCLike.inner_apply, hy, mul_comm]
      have hR : inner ℝ (ambientGrad x k) ((hφ.memLp_restrict 2).toLp φ) =
          ∫ y in U, ambientGrad x k y * φ y := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hφ.memLp_restrict 2).coeFn_toLp] with y hy
        simp [RCLike.inner_apply, hy, mul_comm]
      rw [hL, hR, (hx k).2.2 φ hφ]
      ring
    · intro hx k
      refine ⟨locallyIntegrableOn_of_memLp one_le_two (Lp.memLp (ambientVal x)),
        locallyIntegrableOn_of_memLp one_le_two (Lp.memLp (ambientGrad x k)), fun φ hφ => ?_⟩
      have h0 := hx k φ hφ
      have hL : inner ℝ (ambientVal x) ((hφ.memLp_partialDeriv_restrict k 2).toLp (partialDeriv k φ)) =
          ∫ y in U, ambientVal x y * partialDeriv k φ y := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hφ.memLp_partialDeriv_restrict k 2).coeFn_toLp] with y hy
        simp [RCLike.inner_apply, hy, mul_comm]
      have hR : inner ℝ (ambientGrad x k) ((hφ.memLp_restrict 2).toLp φ) =
          ∫ y in U, ambientGrad x k y * φ y := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hφ.memLp_restrict 2).coeFn_toLp] with y hy
        simp [RCLike.inner_apply, hy, mul_comm]
      rw [hL, hR] at h0
      linarith
  rw [hchar]
  refine isClosed_iInter fun k => isClosed_iInter fun φ => ?_
  have hc1 : Continuous (fun x : AmbientH1 U => ambientVal x) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖ambientVal (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [ambientH1_norm_sq]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg ‖ambientGrad (x - y) k‖]
    have h1 : ‖ambientVal x - ambientVal y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := hsq
    nlinarith [norm_nonneg (ambientVal x - ambientVal y), norm_nonneg (x - y)]
  have hc2 : Continuous (fun x : AmbientH1 U => ambientGrad x k) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖ambientGrad (x - y) k‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [ambientH1_norm_sq]
      have hk : ‖ambientGrad (x - y) k‖ ^ 2 ≤ ∑ j : Fin n, ‖ambientGrad (x - y) j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖ambientGrad (x - y) j‖) (Finset.mem_univ k)
      linarith [sq_nonneg ‖ambientVal (x - y)‖]
    have h1 : ‖ambientGrad x k - ambientGrad y k‖ ^ 2 ≤ ‖x - y‖ ^ 2 := hsq
    nlinarith [norm_nonneg (ambientGrad x k - ambientGrad y k), norm_nonneg (x - y)]
  have hcont : Continuous (fun x : AmbientH1 U =>
      inner ℝ (ambientVal x) ((φ.2.memLp_partialDeriv_restrict k 2).toLp (partialDeriv k φ.1)) +
      inner ℝ (ambientGrad x k) ((φ.2.memLp_restrict 2).toLp φ.1)) :=
    (hc1.inner continuous_const).add (hc2.inner continuous_const)
  exact isClosed_eq hcont continuous_const

/-- The bundled real Hilbert space `H¹(U)`. -/
abbrev H1Space (U : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  H1Submodule U

instance instCompleteSpaceH1Space (U : Set (EuclideanSpace ℝ (Fin n))) :
    CompleteSpace (H1Space U) :=
  (isClosed_H1Submodule U).completeSpace_coe

/-- Construct an element of `H1Space U` from an unbundled `HasH1GradOn U u g` proof. -/
def mkH1 {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (h : HasH1GradOn U u g) : H1Space U :=
  ⟨WithLp.toLp 2 (h.1.toLp u, WithLp.toLp 2 fun k => (h.2 k).1.toLp (g k)), by
    intro k
    exact (h.2 k).2.congr h.1.coeFn_toLp.symm (h.2 k).1.coeFn_toLp.symm⟩

/-- Embed a smooth compactly supported test function `φ ∈ C^∞_c(U)` into `H1Space U`. -/
def testToH1 (U : Set (EuclideanSpace ℝ (Fin n))) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsSmoothTestOn U φ) : H1Space U :=
  mkH1 ⟨hφ.memLp_restrict 2, fun k =>
    ⟨hφ.memLp_partialDeriv_restrict k 2, HasWeakPartialDerivOn.of_contDiff hφ.contDiff_one k⟩⟩

/-- The closed subspace `H¹₀(U) ⊆ H¹(U) ⊆ AmbientH1 U` defined as the closure of `C^∞_c(U)`
inside `AmbientH1 U` (Evans §5.2.2). Defining it directly as a submodule of `AmbientH1 U`
avoids nested-submodule typeclass diamonds while satisfying `H1ZeroSubmodule U ≤ H1Submodule U`. -/
def H1ZeroSubmodule (U : Set (EuclideanSpace ℝ (Fin n))) : Submodule ℝ (AmbientH1 U) :=
  (Submodule.span ℝ {x : AmbientH1 U | ∃ φ, ∃ hφ : IsSmoothTestOn U φ, x = (testToH1 U hφ).1}).topologicalClosure

lemma H1ZeroSubmodule_le_H1Submodule (U : Set (EuclideanSpace ℝ (Fin n))) :
    H1ZeroSubmodule U ≤ H1Submodule U := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (isClosed_H1Submodule U)
  rintro x ⟨φ, hφ, rfl⟩
  exact (testToH1 U hφ).2

/-- The bundled real Hilbert space `H¹₀(U)`. Declared as a semireducible `def` (with direct
`NormedAddCommGroup`, `InnerProductSpace ℝ`, and `CompleteSpace` instances) so that downstream
Hilbert-space theorems such as Mathlib's `LaxMilgram` do not unfold the `WithLp` product stack. -/
def H1ZeroSpace (U : Set (EuclideanSpace ℝ (Fin n))) : Type :=
  H1ZeroSubmodule U

instance instNormedAddCommGroupH1ZeroSpace (U : Set (EuclideanSpace ℝ (Fin n))) :
    NormedAddCommGroup (H1ZeroSpace U) :=
  inferInstanceAs (NormedAddCommGroup (H1ZeroSubmodule U))

instance instInnerProductSpaceH1ZeroSpace (U : Set (EuclideanSpace ℝ (Fin n))) :
    InnerProductSpace ℝ (H1ZeroSpace U) :=
  inferInstanceAs (InnerProductSpace ℝ (H1ZeroSubmodule U))

instance instCompleteSpaceH1ZeroSpace (U : Set (EuclideanSpace ℝ (Fin n))) :
    CompleteSpace (H1ZeroSpace U) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Continuous linear inclusion `H¹₀(U) ↪ AmbientH1 U`. -/
def h1ZeroToAmbient (U : Set (EuclideanSpace ℝ (Fin n))) :
    H1ZeroSpace U →L[ℝ] AmbientH1 U :=
  (H1ZeroSubmodule U).subtypeL

/-- Continuous linear inclusion `H¹₀(U) ↪ H¹(U)`. -/
def h1ZeroToH1 (U : Set (EuclideanSpace ℝ (Fin n))) :
    H1ZeroSpace U →L[ℝ] H1Space U :=
  LinearMap.mkContinuous
    (Submodule.inclusion (H1ZeroSubmodule_le_H1Submodule U))
    1
    (fun u => by rw [one_mul]; exact le_rfl)

lemma testToH1_mem_H1ZeroSubmodule (U : Set (EuclideanSpace ℝ (Fin n)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsSmoothTestOn U φ) :
    (testToH1 U hφ).1 ∈ H1ZeroSubmodule U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, hφ, rfl⟩)

/-- Any element `(u, g)` of `H¹(U)` such that both `u` and its weak gradient `g` vanish a.e.
outside a compact subset `K ⊆ U` belongs to `H¹₀(U)` (via Friedrichs mollification). -/
theorem mem_H1ZeroSubmodule_of_ae_eq_zero_outside {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasH1GradOn U u g)
    (hsupp_u : ∀ᵐ x ∂(volume.restrict U), x ∉ K → u x = 0)
    (hsupp_g : ∀ k, ∀ᵐ x ∂(volume.restrict U), x ∉ K → g k x = 0) :
    (mkH1 hu).1 ∈ H1ZeroSubmodule U := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := exists_pos_closedBall_subset_of_isCompact_subset_isOpen hK hU hKU
  let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator u
  let g₀ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun k => K.indicator (g k)
  have hu_ae : u =ᵐ[volume.restrict U] u₀ := by
    filter_upwards [hsupp_u] with x hx
    by_cases hxK : x ∈ K
    · simp [u₀, hxK]
    · simp [u₀, hxK, hx hxK]
  have hg_ae : ∀ k, g k =ᵐ[volume.restrict U] g₀ k := by
    intro k
    filter_upwards [hsupp_g k] with x hx
    by_cases hxK : x ∈ K
    · simp [g₀, hxK]
    · simp [g₀, hxK, hx hxK]
  have hu₀_lp : MemLp u₀ 2 volume := by
    have h1 : MemLp u 2 (volume.restrict K) :=
      hu.1.mono_measure (Measure.restrict_mono hKU le_rfl)
    exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr h1
  have hg₀_lp : ∀ k, MemLp (g₀ k) 2 volume := fun k =>
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
      ((hu.2 k).1.mono_measure (Measure.restrict_mono hKU le_rfl))
  have hU_u₀ : U.indicator u₀ = u₀ := by
    ext x
    by_cases hxK : x ∈ K
    · simp [u₀, hxK, hKU hxK]
    · simp [u₀, indicator, hxK]
  have hU_g₀ : ∀ k, U.indicator (g₀ k) = g₀ k := by
    intro k; ext x
    by_cases hxK : x ∈ K
    · simp [g₀, hxK, hKU hxK]
    · simp [g₀, indicator, hxK]
  let φm : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun m =>
    stdMollifier (δ / (2 * ((m : ℝ) + 2))) (by positivity)
  have hrOut_le : ∀ m, (φm m).rOut < δ := by
    intro m
    simp only [φm, stdMollifier]
    have h1 : (1 : ℝ) < 2 * ((m : ℝ) + 2) := by linarith
    exact div_lt_self hδ_pos h1
  have hrOut_tendsto : Tendsto (fun m => (φm m).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (δ / 2) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine h1.congr fun m => ?_
    simp only [φm, stdMollifier, div_div]
  have htest : ∀ m, IsSmoothTestOn U (mollify (φm m) u₀) := by
    intro m
    refine ⟨mollify_contDiff (φm m) (hu₀_lp.locallyIntegrable one_le_two), ?_, ?_⟩
    · have hsub := mollify_tsupport_subset (φm m) hK (fun x hx => indicator_of_notMem hx u)
      exact HasCompactSupport.of_support_subset_isCompact
        (IsCompact.add hK (isCompact_closedBall 0 (φm m).rOut)) (subset_closure.trans hsub)
    · refine (mollify_tsupport_subset (φm m) hK (fun x hx => indicator_of_notMem hx u)).trans ?_
      intro x hx
      rcases Set.mem_add.mp hx with ⟨y, hyK, t, ht, rfl⟩
      apply hδ_sub y hyK
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      rw [mem_closedBall, dist_zero_right] at ht
      linarith [hrOut_le m]
  have hderiv : ∀ m k x, partialDeriv k (mollify (φm m) u₀) x = mollify (φm m) (g₀ k) x := by
    intro m k x
    by_cases hx : closedBall x (φm m).rOut ⊆ U
    · have hw : HasWeakPartialDerivOn U k u₀ (g₀ k) := (hu.2 k).2.congr hu_ae (hg_ae k)
      have h1 := mollify_partialDeriv_eq (φm m) hw
        (by rw [hU_u₀]; exact hu₀_lp.locallyIntegrable one_le_two) hx
      simpa [hU_u₀, hU_g₀] using h1
    · have hnotK : ∀ y ∈ K, (φm m).rOut < dist x y := by
        intro y hyK
        by_contra hle
        push Not at hle
        apply hx
        intro z hz
        apply hδ_sub y hyK
        rw [mem_closedBall] at hz ⊢
        calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
          _ ≤ (φm m).rOut + (φm m).rOut := by linarith
          _ ≤ δ := by
            simp only [φm, stdMollifier]
            have hm2 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
            have heq : δ / (2 * ((m : ℝ) + 2)) + δ / (2 * ((m : ℝ) + 2)) = δ / ((m : ℝ) + 2) := by
              field_simp
              ring
            rw [heq]
            exact div_le_self hδ_pos.le hm2
      have hL0 : partialDeriv k (mollify (φm m) u₀) x = 0 := by
        have hnot : x ∉ tsupport (mollify (φm m) u₀) := by
          intro hmem
          have hsub := mollify_tsupport_subset (φm m) hK (fun z hz => indicator_of_notMem hz u) hmem
          rcases Set.mem_add.mp hsub with ⟨y, hyK, t, ht, hxy⟩
          have hd : dist x y ≤ (φm m).rOut := by
            rw [← hxy, dist_eq_norm, add_sub_cancel_left]
            simpa [mem_closedBall, dist_zero_right] using ht
          linarith [hnotK y hyK]
        exact image_eq_zero_of_notMem_tsupport fun h =>
          hnot (IsSmoothTestOn.tsupport_partialDeriv_subset_tsupport (mollify (φm m) u₀) k h)
      have hR0 : mollify (φm m) (g₀ k) x = 0 := by
        rw [mollify_apply]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
        by_cases hyK : y ∈ K
        · have h0 : (φm m).normed volume (x - y) = 0 := by
            apply image_eq_zero_of_notMem_tsupport
            rw [(φm m).tsupport_normed_eq, mem_closedBall, dist_zero_right, not_le]
            simpa [dist_eq_norm] using hnotK y hyK
          simp [h0]
        · simp [g₀, hyK]
      rw [hL0, hR0]
  have htend_H1 : Tendsto (fun m => (testToH1 U (htest m)).1) atTop (𝓝 (mkH1 hu).1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ m, ‖(testToH1 U (htest m)).1 - (mkH1 hu).1‖ ^ 2 ≤
        (∫ x, (mollify (φm m) u₀ x - u₀ x) ^ 2) +
        ∑ k : Fin n, ∫ x, (mollify (φm m) (g₀ k) x - g₀ k x) ^ 2 := by
      intro m
      have hsub_val : (ambientVal ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 :
            EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
          fun x => mollify (φm m) u₀ x - u₀ x := by
        have h1 : (ambientVal ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 :
              EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
            (ambientVal (testToH1 U (htest m)).1 - ambientVal (mkH1 hu).1 :
              EuclideanSpace ℝ (Fin n) → ℝ) :=
          Lp.coeFn_sub (ambientVal (testToH1 U (htest m)).1) (ambientVal (mkH1 hu).1)
        filter_upwards [h1, ((htest m).memLp_restrict 2).coeFn_toLp,
          hu.1.coeFn_toLp, hu_ae] with x hx1 hx2 hx3 hx4
        rw [hx1, Pi.sub_apply]
        change ((htest m).memLp_restrict 2).toLp (mollify (φm m) u₀) x - hu.1.toLp u x = _
        rw [hx2, hx3, hx4]
      have hsub_grad : ∀ k, (ambientGrad ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 k :
            EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
          fun x => mollify (φm m) (g₀ k) x - g₀ k x := by
        intro k
        have h1 : (ambientGrad ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 k :
              EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict U]
            (ambientGrad (testToH1 U (htest m)).1 k - ambientGrad (mkH1 hu).1 k :
              EuclideanSpace ℝ (Fin n) → ℝ) :=
          Lp.coeFn_sub (ambientGrad (testToH1 U (htest m)).1 k) (ambientGrad (mkH1 hu).1 k)
        filter_upwards [h1, ((htest m).memLp_partialDeriv_restrict k 2).coeFn_toLp,
          (hu.2 k).1.coeFn_toLp, hg_ae k] with x hx1 hx2 hx3 hx4
        rw [hx1, Pi.sub_apply]
        change ((htest m).memLp_partialDeriv_restrict k 2).toLp
          (partialDeriv k (mollify (φm m) u₀)) x - (hu.2 k).1.toLp (g k) x = _
        rw [hx2, hx3, hx4, hderiv m k x]
      change ‖((testToH1 U (htest m) - mkH1 hu) : H1Space U).1‖ ^ 2 ≤ _
      rw [ambientH1_norm_sq, lp_norm_sq_eq_integral]
      simp_rw [lp_norm_sq_eq_integral]
      have hI0 : ∫ x in U, (ambientVal ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 x) ^ 2 ≤
          ∫ x, (mollify (φm m) u₀ x - u₀ x) ^ 2 := by
        have hcongr : ∫ x in U, (ambientVal ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 x) ^ 2 =
            ∫ x in U, (mollify (φm m) u₀ x - u₀ x) ^ 2 :=
          integral_congr_ae (hsub_val.mono fun x hx => by dsimp only; rw [hx])
        rw [hcongr]
        exact setIntegral_le_integral ((memLp_mollify (φm m) hu₀_lp).sub hu₀_lp).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hIk : ∀ k, ∫ x in U,
            (ambientGrad ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 k x) ^ 2 ≤
          ∫ x, (mollify (φm m) (g₀ k) x - g₀ k x) ^ 2 := by
        intro k
        have hcongr : ∫ x in U,
              (ambientGrad ((testToH1 U (htest m) - mkH1 hu) : H1Space U).1 k x) ^ 2 =
            ∫ x in U, (mollify (φm m) (g₀ k) x - g₀ k x) ^ 2 :=
          integral_congr_ae ((hsub_grad k).mono fun x hx => by dsimp only; rw [hx])
        rw [hcongr]
        exact setIntegral_le_integral
          ((memLp_mollify (φm m) (hg₀_lp k)).sub (hg₀_lp k)).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _)
      exact add_le_add hI0 (Finset.sum_le_sum fun k _ => hIk k)
    have hrhs_tend : Tendsto (fun m => (∫ x, (mollify (φm m) u₀ x - u₀ x) ^ 2) +
        ∑ k : Fin n, ∫ x, (mollify (φm m) (g₀ k) x - g₀ k x) ^ 2) atTop (𝓝 0) := by
      have h0 := mollify_tendsto_L2 hrOut_tendsto hu₀_lp
      have hk : Tendsto (fun m => ∑ k : Fin n, ∫ x, (mollify (φm m) (g₀ k) x - g₀ k x) ^ 2)
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun k _ =>
          mollify_tendsto_L2 hrOut_tendsto (hg₀_lp k)
      simpa using h0.add hk
    have hsq_tend : Tendsto (fun m => ‖(testToH1 U (htest m)).1 - (mkH1 hu).1‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun m => sq_nonneg _) hnorm_sq hrhs_tend
    have hsqrt : Tendsto (fun m => Real.sqrt (‖(testToH1 U (htest m)).1 - (mkH1 hu).1‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun m => Real.sqrt_sq (norm_nonneg _)
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto htend_H1
    (Eventually.of_forall fun m => testToH1_mem_H1ZeroSubmodule U (htest m))

end TruthMines.Core.Analysis.EllipticRegularity
