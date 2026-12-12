import TruthMines.UnitDistanceDensityThirteenDim.MainBound

/-!
# Exact Five-Atom Bessel Dual Barrier, Minimax Optimality, and All-Arity Hypermetric Insensitivity in `ℝ¹³`

This module constructs the exact five-atom primal radial correlation kernel
`F₁₃*(r) = w₀ + w₁ Ω₁₃(z₁ r) + w₂ Ω₁₃(z₂ r) + w₅ Ω₁₃(z₅ r) + w_∞ 𝟏_{r = 0}` supported on the
non-consecutive zero triple `(z₁, z₂, z₅)` of `Ω₁₅` (with `w₀ = B₁₃* = besselDualOpt`), proves its
global point-wise nonnegativity `0 ≤ F₁₃*(r)` and sixth-order vanishing at `r = 1`, and establishes:

1. **Unconditional Resolution of Carson Crocker's October 2026 `d = 13` Hypermetric-Insensitivity
   Problem (`doi:10.5281/zenodo.23452776`, `LIMITATIONS.md` §6)**:
   For **every** arity `m : ℕ`, **every** pure integer hypermetric vector `b : Fin m → ℤ` with
   `∑ i, b i = 1`, and **every** point configuration `pts : Fin m → SpaceThirteen`, the five-atom
   kernel `dualNormCorr` satisfies the homogeneous pure hypermetric inequality
   (`allArityHypermetric_dualNormCorr`).
2. **Exact Minimax Dual Optimality of `besselDualOpt` (`isLeast_radialDual_besselDualOpt`,
   `isLeast_pureHypermetricDual_besselDualOpt`, `isLeast_generalCutDual_besselDualOpt`)**:
   `besselDualOpt` (`B₁₃* = 0.0001780847125519510278...`) is the exact minimum objective across all
   thirteen-dimensional radial-derivative spectral duals and across all radial + arbitrary-arity
   pure planar integer hypermetric duals.
3. **Four Method-Barrier Families (`dnn_sdp_barrier_dualNormCorr`,
   `allArityHypermetric_dualNormCorr`, `bqpThree_avoiding_barrier_dualNormCorr`,
   `centered_shell_barrier_dualNormCorr`)**:
   No doubly-nonnegative (`DNN` / Schrijver `ϑ'`) SDP constraint, no pure integer hypermetric cut
   of any arity, no valid three-point unit-distance-avoiding Boolean quadric polytope (`BQP₃`)
   inequality, and no canonical centered thirteen-dimensional regular-polytope, `D₁₃`, equatorial
   `E₈` / `600`-cell, demihypercube, hypercube, or Johnson spherical-shell inequality can lower the
   upper bound strictly below `besselDualOpt`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

noncomputable section

/-! ## Section 1: Exact Five-Atom Primal Weights, Moment Identities, and Correlation Kernel -/

/-- Zero-frequency atom weight `w₀ = B₁₃* = besselDualOpt`. -/
def wZeroAtom : ℝ := besselDualOpt

/-- First Bessel-shell atom weight `w₁ = B₁₃* z₂² z₅² c_{L,1} / 10395`. -/
def wFirstAtom : ℝ :=
  besselDualOpt * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst / 10395

/-- Second Bessel-shell atom weight `w₂ = B₁₃* z₁² z₅² c_{L,2} / 10395`. -/
def wSecondAtom : ℝ :=
  besselDualOpt * firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond / 10395

/-- Fifth Bessel-shell atom weight `w₅ = B₁₃* z₁² z₂² c_{L,5} / 10395`. -/
def wFifthAtom : ℝ :=
  besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth / 10395

/-- Point-mass (infinite-frequency) atom weight `w_∞ = B₁₃* z₁² z₂² z₅² / 10395`. -/
def wInfAtom : ℝ :=
  besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 / 10395

theorem wZeroAtom_pos : 0 < wZeroAtom := besselDualOpt_pos

theorem wFirstAtom_pos : 0 < wFirstAtom := by
  unfold wFirstAtom
  have hB := besselDualOpt_pos
  have h2 := secondBesselRoot_pos
  have h5 := fifthBesselRoot_pos
  have hc := lagrangeCoeffFirst_pos
  positivity

theorem wSecondAtom_pos : 0 < wSecondAtom := by
  unfold wSecondAtom
  have hB := besselDualOpt_pos
  have h1 := firstBesselRoot_pos
  have h5 := fifthBesselRoot_pos
  have hc := lagrangeCoeffSecond_pos
  positivity

theorem wFifthAtom_pos : 0 < wFifthAtom := by
  unfold wFifthAtom
  have hB := besselDualOpt_pos
  have h1 := firstBesselRoot_pos
  have h2 := secondBesselRoot_pos
  have hc := lagrangeCoeffFifth_pos
  positivity

theorem wInfAtom_pos : 0 < wInfAtom := by
  unfold wInfAtom
  have hB := besselDualOpt_pos
  have h1 := firstBesselRoot_pos
  have h2 := secondBesselRoot_pos
  have h5 := fifthBesselRoot_pos
  positivity

theorem wZero_add_wFirst_add_wSecond_add_wFifth_add_wInf :
    wZeroAtom + wFirstAtom + wSecondAtom + wFifthAtom + wInfAtom = 1 := by
  let D : ℝ := 1 +
      firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 / 10395 +
      secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst / 10395 +
      firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond / 10395 +
      firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth / 10395
  have hD_pos : 0 < D := by
    have h := besselDualOpt_pos
    unfold besselDualOpt at h
    exact inv_pos.mp h
  have hrew : wZeroAtom + wFirstAtom + wSecondAtom + wFifthAtom + wInfAtom = D * D⁻¹ := by
    unfold wZeroAtom wFirstAtom wSecondAtom wFifthAtom wInfAtom besselDualOpt
    dsimp only [D]
    ring
  rw [hrew, mul_inv_cancel₀ hD_pos.ne']

private lemma lagrange_bounds_local :
    (((1515061647775 : ℝ) / 10 ^ 6) /
      (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
        ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2)) <
      lagrangeCoeffFirst ∧
    lagrangeCoeffFirst <
      ((1515061647859 : ℝ) / 10 ^ 6) /
        (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2))) ∧
    (((8711792038862 : ℝ) / 10 ^ 6) /
      (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
        ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2)) <
      lagrangeCoeffSecond ∧
    lagrangeCoeffSecond <
      ((8711792039223 : ℝ) / 10 ^ 6) /
        (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) ∧
    (((207804285613652 : ℝ) / 10 ^ 6) /
      (((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
        ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2)) <
      lagrangeCoeffFifth ∧
    lagrangeCoeffFifth <
      ((207804285618759 : ℝ) / 10 ^ 6) /
        (((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) := by
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hs1 := sqrt_besselRadicand_first_bounds
  have hs2 := sqrt_besselRadicand_second_bounds
  have hs5 := sqrt_besselRadicand_fifth_bounds
  have hd21_pos := secondBesselRoot_sq_sub_first_pos
  have hd51_pos := fifthBesselRoot_sq_sub_first_pos
  have hd52_pos := fifthBesselRoot_sq_sub_second_pos
  have hd21_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2 <
      secondBesselRoot ^ 2 - firstBesselRoot ^ 2 := by nlinarith
  have hd21_hi : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 <
      (142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd51_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2 <
      fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 := by nlinarith
  have hd51_hi : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 <
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hd52_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2 <
      fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 := by nlinarith
  have hd52_hi : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 <
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold lagrangeCoeffFirst
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos hd21_pos hd51_pos)]
    exact mul_lt_mul'' hs1.1 (mul_lt_mul'' hd21_hi hd51_hi hd21_pos.le hd51_pos.le)
      (by norm_num) (mul_pos hd21_pos hd51_pos).le
  · unfold lagrangeCoeffFirst
    rw [div_lt_div_iff₀ (mul_pos hd21_pos hd51_pos) (by norm_num)]
    exact mul_lt_mul'' hs1.2 (mul_lt_mul'' hd21_lo hd51_lo (by norm_num) (by norm_num))
      (Real.sqrt_nonneg _) (by norm_num)
  · unfold lagrangeCoeffSecond
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos hd21_pos hd52_pos)]
    exact mul_lt_mul'' hs2.1 (mul_lt_mul'' hd21_hi hd52_hi hd21_pos.le hd52_pos.le)
      (by norm_num) (mul_pos hd21_pos hd52_pos).le
  · unfold lagrangeCoeffSecond
    rw [div_lt_div_iff₀ (mul_pos hd21_pos hd52_pos) (by norm_num)]
    exact mul_lt_mul'' hs2.2 (mul_lt_mul'' hd21_lo hd52_lo (by norm_num) (by norm_num))
      (Real.sqrt_nonneg _) (by norm_num)
  · unfold lagrangeCoeffFifth
    rw [div_lt_div_iff₀ (by norm_num) (mul_pos hd51_pos hd52_pos)]
    exact mul_lt_mul'' hs5.1 (mul_lt_mul'' hd51_hi hd52_hi hd51_pos.le hd52_pos.le)
      (by norm_num) (mul_pos hd51_pos hd52_pos).le
  · unfold lagrangeCoeffFifth
    rw [div_lt_div_iff₀ (mul_pos hd51_pos hd52_pos) (by norm_num)]
    exact mul_lt_mul'' hs5.2 (mul_lt_mul'' hd51_lo hd52_lo (by norm_num) (by norm_num))
      (Real.sqrt_nonneg _) (by norm_num)

theorem wFirstAtom_bounds :
    (7062391 : ℝ) / 10 ^ 8 < wFirstAtom ∧ wFirstAtom < (7062392 : ℝ) / 10 ^ 8 := by
  unfold wFirstAtom
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have hB_pos := besselDualOpt_pos
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hc1 := lagrange_bounds_local.1
  have hc1_pos := lagrangeCoeffFirst_pos
  have h2sq_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 < secondBesselRoot ^ 2 := by nlinarith
  have h2sq_hi : secondBesselRoot ^ 2 < (142073924589 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h5sq_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 < fifthBesselRoot ^ 2 := by nlinarith
  have h5sq_hi : fifthBesselRoot ^ 2 < (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hp_lo : (17808471254 / 10 ^ 14 : ℝ) * (142073924588 / 10 ^ 10 : ℝ) ^ 2 *
      (242627680423 / 10 ^ 10 : ℝ) ^ 2 *
      (((1515061647775 : ℝ) / 10 ^ 6) /
        (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2))) <
      besselDualOpt * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst := by
    have h1 := mul_lt_mul'' hB_lo h2sq_lo (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' h1 h5sq_lo (by norm_num) (by norm_num)
    exact mul_lt_mul'' h2 hc1.1 (by norm_num) (by norm_num)
  have hp_hi : besselDualOpt * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffFirst <
      (17808471257 / 10 ^ 14 : ℝ) * (142073924589 / 10 ^ 10 : ℝ) ^ 2 *
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 *
      (((1515061647859 : ℝ) / 10 ^ 6) /
        (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2))) := by
    have h1 := mul_lt_mul'' hB_hi h2sq_hi hB_pos.le (sq_nonneg _)
    have h2 := mul_lt_mul'' h1 h5sq_hi (by positivity) (sq_nonneg _)
    exact mul_lt_mul'' h2 hc1.2 (by positivity) hc1_pos.le
  exact ⟨by linarith, by linarith⟩

theorem wSecondAtom_bounds :
    (27484821 : ℝ) / 10 ^ 8 < wSecondAtom ∧ wSecondAtom < (27484822 : ℝ) / 10 ^ 8 := by
  unfold wSecondAtom
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have hB_pos := besselDualOpt_pos
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have hc2 := lagrange_bounds_local.2.1
  have hc2_pos := lagrangeCoeffSecond_pos
  have h1sq_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 2 < firstBesselRoot ^ 2 := by nlinarith
  have h1sq_hi : firstBesselRoot ^ 2 < (105128354081 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h5sq_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 < fifthBesselRoot ^ 2 := by nlinarith
  have h5sq_hi : fifthBesselRoot ^ 2 < (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hp_lo : (17808471254 / 10 ^ 14 : ℝ) * (105128354080 / 10 ^ 10 : ℝ) ^ 2 *
      (242627680423 / 10 ^ 10 : ℝ) ^ 2 *
      (((8711792038862 : ℝ) / 10 ^ 6) /
        (((142073924589 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) <
      besselDualOpt * firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond := by
    have h1 := mul_lt_mul'' hB_lo h1sq_lo (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' h1 h5sq_lo (by norm_num) (by norm_num)
    exact mul_lt_mul'' h2 hc2.1 (by norm_num) (by norm_num)
  have hp_hi : besselDualOpt * firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 * lagrangeCoeffSecond <
      (17808471257 / 10 ^ 14 : ℝ) * (105128354081 / 10 ^ 10 : ℝ) ^ 2 *
      (242627680424 / 10 ^ 10 : ℝ) ^ 2 *
      (((8711792039223 : ℝ) / 10 ^ 6) /
        (((142073924588 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) := by
    have h1 := mul_lt_mul'' hB_hi h1sq_hi hB_pos.le (sq_nonneg _)
    have h2 := mul_lt_mul'' h1 h5sq_hi (by positivity) (sq_nonneg _)
    exact mul_lt_mul'' h2 hc2.2 (by positivity) hc2_pos.le
  exact ⟨by linarith, by linarith⟩

theorem wFifthAtom_bounds :
    (42936593 : ℝ) / 10 ^ 8 < wFifthAtom ∧ wFifthAtom < (42936594 : ℝ) / 10 ^ 8 := by
  unfold wFifthAtom
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have hB_pos := besselDualOpt_pos
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hc5 := lagrange_bounds_local.2.2
  have hc5_pos := lagrangeCoeffFifth_pos
  have h1sq_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 2 < firstBesselRoot ^ 2 := by nlinarith
  have h1sq_hi : firstBesselRoot ^ 2 < (105128354081 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h2sq_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 < secondBesselRoot ^ 2 := by nlinarith
  have h2sq_hi : secondBesselRoot ^ 2 < (142073924589 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hp_lo : (17808471254 / 10 ^ 14 : ℝ) * (105128354080 / 10 ^ 10 : ℝ) ^ 2 *
      (142073924588 / 10 ^ 10 : ℝ) ^ 2 *
      (((207804285613652 : ℝ) / 10 ^ 6) /
        (((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (105128354080 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680424 / 10 ^ 10 : ℝ) ^ 2 - (142073924588 / 10 ^ 10 : ℝ) ^ 2))) <
      besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth := by
    have h1 := mul_lt_mul'' hB_lo h1sq_lo (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' h1 h2sq_lo (by norm_num) (by norm_num)
    exact mul_lt_mul'' h2 hc5.1 (by norm_num) (by norm_num)
  have hp_hi : besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * lagrangeCoeffFifth <
      (17808471257 / 10 ^ 14 : ℝ) * (105128354081 / 10 ^ 10 : ℝ) ^ 2 *
      (142073924589 / 10 ^ 10 : ℝ) ^ 2 *
      (((207804285618759 : ℝ) / 10 ^ 6) /
        (((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (105128354081 / 10 ^ 10 : ℝ) ^ 2) *
          ((242627680423 / 10 ^ 10 : ℝ) ^ 2 - (142073924589 / 10 ^ 10 : ℝ) ^ 2))) := by
    have h1 := mul_lt_mul'' hB_hi h1sq_hi hB_pos.le (sq_nonneg _)
    have h2 := mul_lt_mul'' h1 h2sq_hi (by positivity) (sq_nonneg _)
    exact mul_lt_mul'' h2 hc5.2 (by positivity) hc5_pos.le
  exact ⟨by linarith, by linarith⟩

theorem wInfAtom_bounds :
    (22498383 : ℝ) / 10 ^ 8 < wInfAtom ∧ wInfAtom < (22498384 : ℝ) / 10 ^ 8 := by
  unfold wInfAtom
  have hB_lo := besselDualOpt_gt_tight; have hB_hi := besselDualOpt_lt_tight
  have hB_pos := besselDualOpt_pos
  have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
  have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
  have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
  have h1sq_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 2 < firstBesselRoot ^ 2 := by nlinarith
  have h1sq_hi : firstBesselRoot ^ 2 < (105128354081 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h2sq_lo : (142073924588 / 10 ^ 10 : ℝ) ^ 2 < secondBesselRoot ^ 2 := by nlinarith
  have h2sq_hi : secondBesselRoot ^ 2 < (142073924589 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have h5sq_lo : (242627680423 / 10 ^ 10 : ℝ) ^ 2 < fifthBesselRoot ^ 2 := by nlinarith
  have h5sq_hi : fifthBesselRoot ^ 2 < (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by nlinarith
  have hp_lo : (17808471254 / 10 ^ 14 : ℝ) * (105128354080 / 10 ^ 10 : ℝ) ^ 2 *
      (142073924588 / 10 ^ 10 : ℝ) ^ 2 * (242627680423 / 10 ^ 10 : ℝ) ^ 2 <
      besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 := by
    have h1 := mul_lt_mul'' hB_lo h1sq_lo (by norm_num) (by norm_num)
    have h2 := mul_lt_mul'' h1 h2sq_lo (by norm_num) (by norm_num)
    exact mul_lt_mul'' h2 h5sq_lo (by norm_num) (by norm_num)
  have hp_hi : besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 <
      (17808471257 / 10 ^ 14 : ℝ) * (105128354081 / 10 ^ 10 : ℝ) ^ 2 *
      (142073924589 / 10 ^ 10 : ℝ) ^ 2 * (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by
    have h1 := mul_lt_mul'' hB_hi h1sq_hi hB_pos.le (sq_nonneg _)
    have h2 := mul_lt_mul'' h1 h2sq_hi (by positivity) (sq_nonneg _)
    exact mul_lt_mul'' h2 h5sq_hi (by positivity) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Smooth radial component `G₁₃*(r) = w₀ + w₁ Ω₁₃(z₁ r) + w₂ Ω₁₃(z₂ r) + w₅ Ω₁₃(z₅ r)`. -/
def dualSmoothKernel (r : ℝ) : ℝ :=
  wZeroAtom + wFirstAtom * omegaThirteen (firstBesselRoot * r) +
    wSecondAtom * omegaThirteen (secondBesselRoot * r) +
    wFifthAtom * omegaThirteen (fifthBesselRoot * r)

/-- Full five-atom primal radial correlation kernel `F₁₃*(r)` (`= 1` at `r = 0`, `G₁₃*(r)` for `r ≠ 0`). -/
def dualNormCorr (r : ℝ) : ℝ :=
  if r = 0 then 1 else dualSmoothKernel r

@[simp] theorem dualNormCorr_zero : dualNormCorr 0 = 1 := by simp [dualNormCorr]

theorem dualSmoothKernel_zero : dualSmoothKernel 0 = 1 - wInfAtom := by
  unfold dualSmoothKernel
  simp only [mul_zero, omegaThirteen_zero, mul_one]
  linarith [wZero_add_wFirst_add_wSecond_add_wFifth_add_wInf]

theorem dualNormCorr_eq_dualSmoothKernel {r : ℝ} (hr : r ≠ 0) :
    dualNormCorr r = dualSmoothKernel r := by simp [dualNormCorr, hr]

theorem dualSmoothKernel_neg (r : ℝ) : dualSmoothKernel (-r) = dualSmoothKernel r := by
  unfold dualSmoothKernel
  rw [mul_neg, mul_neg, mul_neg, omegaThirteen_neg, omegaThirteen_neg, omegaThirteen_neg]

theorem continuous_dualSmoothKernel : Continuous dualSmoothKernel := by
  unfold dualSmoothKernel
  exact (((continuous_const.add
    (continuous_const.mul (continuous_omegaThirteen.comp (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (continuous_omegaThirteen.comp (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (continuous_omegaThirteen.comp (continuous_const.mul continuous_id))))

theorem wFirst_mul_omegaThirteen_first :
    wFirstAtom * omegaThirteen firstBesselRoot =
      -besselDualOpt * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 /
        ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) *
          (fifthBesselRoot ^ 2 - firstBesselRoot ^ 2)) := by
  rw [omegaThirteen_firstBesselRoot]
  unfold wFirstAtom lagrangeCoeffFirst
  have hR : Real.sqrt (besselRadicand firstBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hd21 : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_first_pos.ne'
  field_simp [hR, hd21, hd51]

theorem wSecond_mul_omegaThirteen_second :
    wSecondAtom * omegaThirteen secondBesselRoot =
      besselDualOpt * firstBesselRoot ^ 2 * fifthBesselRoot ^ 2 /
        ((secondBesselRoot ^ 2 - firstBesselRoot ^ 2) *
          (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2)) := by
  rw [omegaThirteen_secondBesselRoot]
  unfold wSecondAtom lagrangeCoeffSecond
  have hR : Real.sqrt (besselRadicand secondBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hd21 : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    secondBesselRoot_sq_sub_first_pos.ne'
  have hd52 : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hR, hd21, hd52]

theorem wFifth_mul_omegaThirteen_fifth :
    wFifthAtom * omegaThirteen fifthBesselRoot =
      -besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 /
        ((fifthBesselRoot ^ 2 - firstBesselRoot ^ 2) *
          (fifthBesselRoot ^ 2 - secondBesselRoot ^ 2)) := by
  rw [omegaThirteen_fifthBesselRoot]
  unfold wFifthAtom lagrangeCoeffFifth
  have hR : Real.sqrt (besselRadicand fifthBesselRoot) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hd51 : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hR, hd51, hd52]

theorem dualSmoothKernel_one : dualSmoothKernel 1 = 0 := by
  unfold dualSmoothKernel wZeroAtom
  simp only [mul_one]
  rw [wFirst_mul_omegaThirteen_first, wSecond_mul_omegaThirteen_second,
    wFifth_mul_omegaThirteen_fifth]
  have hd21 : secondBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 : fifthBesselRoot ^ 2 - firstBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 : fifthBesselRoot ^ 2 - secondBesselRoot ^ 2 ≠ 0 :=
    fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hd21, hd51, hd52]
  ring

@[simp] theorem dualNormCorr_one : dualNormCorr 1 = 0 := by
  rw [dualNormCorr_eq_dualSmoothKernel one_ne_zero, dualSmoothKernel_one]

theorem wSum_sq_omegaThirteen :
    wFirstAtom * firstBesselRoot ^ 2 * omegaThirteen firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 2 * omegaThirteen secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 2 * omegaThirteen fifthBesselRoot = 0 := by
  have h1 : wFirstAtom * firstBesselRoot ^ 2 * omegaThirteen firstBesselRoot =
      firstBesselRoot ^ 2 * (wFirstAtom * omegaThirteen firstBesselRoot) := by ring
  have h2 : wSecondAtom * secondBesselRoot ^ 2 * omegaThirteen secondBesselRoot =
      secondBesselRoot ^ 2 * (wSecondAtom * omegaThirteen secondBesselRoot) := by ring
  have h5 : wFifthAtom * fifthBesselRoot ^ 2 * omegaThirteen fifthBesselRoot =
      fifthBesselRoot ^ 2 * (wFifthAtom * omegaThirteen fifthBesselRoot) := by ring
  rw [h1, h2, h5, wFirst_mul_omegaThirteen_first, wSecond_mul_omegaThirteen_second,
    wFifth_mul_omegaThirteen_fifth]
  have hd21 := secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 := fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 := fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hd21, hd51, hd52]
  ring

theorem wSum_powFour_omegaThirteen :
    wFirstAtom * firstBesselRoot ^ 4 * omegaThirteen firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 4 * omegaThirteen secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 4 * omegaThirteen fifthBesselRoot = 0 := by
  have h1 : wFirstAtom * firstBesselRoot ^ 4 * omegaThirteen firstBesselRoot =
      firstBesselRoot ^ 4 * (wFirstAtom * omegaThirteen firstBesselRoot) := by ring
  have h2 : wSecondAtom * secondBesselRoot ^ 4 * omegaThirteen secondBesselRoot =
      secondBesselRoot ^ 4 * (wSecondAtom * omegaThirteen secondBesselRoot) := by ring
  have h5 : wFifthAtom * fifthBesselRoot ^ 4 * omegaThirteen fifthBesselRoot =
      fifthBesselRoot ^ 4 * (wFifthAtom * omegaThirteen fifthBesselRoot) := by ring
  rw [h1, h2, h5, wFirst_mul_omegaThirteen_first, wSecond_mul_omegaThirteen_second,
    wFifth_mul_omegaThirteen_fifth]
  have hd21 := secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 := fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 := fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hd21, hd51, hd52]
  ring

theorem wSum_powSix_omegaThirteen :
    wFirstAtom * firstBesselRoot ^ 6 * omegaThirteen firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 6 * omegaThirteen secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 6 * omegaThirteen fifthBesselRoot =
      -besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 := by
  have h1 : wFirstAtom * firstBesselRoot ^ 6 * omegaThirteen firstBesselRoot =
      firstBesselRoot ^ 6 * (wFirstAtom * omegaThirteen firstBesselRoot) := by ring
  have h2 : wSecondAtom * secondBesselRoot ^ 6 * omegaThirteen secondBesselRoot =
      secondBesselRoot ^ 6 * (wSecondAtom * omegaThirteen secondBesselRoot) := by ring
  have h5 : wFifthAtom * fifthBesselRoot ^ 6 * omegaThirteen fifthBesselRoot =
      fifthBesselRoot ^ 6 * (wFifthAtom * omegaThirteen fifthBesselRoot) := by ring
  rw [h1, h2, h5, wFirst_mul_omegaThirteen_first, wSecond_mul_omegaThirteen_second,
    wFifth_mul_omegaThirteen_fifth]
  have hd21 := secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 := fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 := fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hd21, hd51, hd52]
  ring

theorem wSum_powEight_omegaThirteen :
    wFirstAtom * firstBesselRoot ^ 8 * omegaThirteen firstBesselRoot +
      wSecondAtom * secondBesselRoot ^ 8 * omegaThirteen secondBesselRoot +
      wFifthAtom * fifthBesselRoot ^ 8 * omegaThirteen fifthBesselRoot =
      -besselDualOpt * firstBesselRoot ^ 2 * secondBesselRoot ^ 2 * fifthBesselRoot ^ 2 *
        (firstBesselRoot ^ 2 + secondBesselRoot ^ 2 + fifthBesselRoot ^ 2) := by
  have h1 : wFirstAtom * firstBesselRoot ^ 8 * omegaThirteen firstBesselRoot =
      firstBesselRoot ^ 8 * (wFirstAtom * omegaThirteen firstBesselRoot) := by ring
  have h2 : wSecondAtom * secondBesselRoot ^ 8 * omegaThirteen secondBesselRoot =
      secondBesselRoot ^ 8 * (wSecondAtom * omegaThirteen secondBesselRoot) := by ring
  have h5 : wFifthAtom * fifthBesselRoot ^ 8 * omegaThirteen fifthBesselRoot =
      fifthBesselRoot ^ 8 * (wFifthAtom * omegaThirteen fifthBesselRoot) := by ring
  rw [h1, h2, h5, wFirst_mul_omegaThirteen_first, wSecond_mul_omegaThirteen_second,
    wFifth_mul_omegaThirteen_fifth]
  have hd21 := secondBesselRoot_sq_sub_first_pos.ne'
  have hd51 := fifthBesselRoot_sq_sub_first_pos.ne'
  have hd52 := fifthBesselRoot_sq_sub_second_pos.ne'
  field_simp [hd21, hd51, hd52]
  ring

theorem hasDerivAt_dualSmoothKernel {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt dualSmoothKernel
      (-(r / 13) * (wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
        wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
        wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r))) r := by
  unfold dualSmoothKernel
  have hd1 : HasDerivAt (fun s : ℝ => omegaThirteen (firstBesselRoot * s))
      (-(r / 13) * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r)) r := by
    have h := hasDerivAt_omegaThirteen_scale firstBesselRoot hr
    simp only [mul_comm _ firstBesselRoot] at h
    rw [omegaEleven_sub_omegaThirteen_eq_omegaFifteen (firstBesselRoot * r)] at h
    convert h using 1
    field_simp [hr]; ring
  have hd2 : HasDerivAt (fun s : ℝ => omegaThirteen (secondBesselRoot * s))
      (-(r / 13) * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r)) r := by
    have h := hasDerivAt_omegaThirteen_scale secondBesselRoot hr
    simp only [mul_comm _ secondBesselRoot] at h
    rw [omegaEleven_sub_omegaThirteen_eq_omegaFifteen (secondBesselRoot * r)] at h
    convert h using 1
    field_simp [hr]; ring
  have hd5 : HasDerivAt (fun s : ℝ => omegaThirteen (fifthBesselRoot * s))
      (-(r / 13) * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r)) r := by
    have h := hasDerivAt_omegaThirteen_scale fifthBesselRoot hr
    simp only [mul_comm _ fifthBesselRoot] at h
    rw [omegaEleven_sub_omegaThirteen_eq_omegaFifteen (fifthBesselRoot * r)] at h
    convert h using 1
    field_simp [hr]; ring
  have htot := (((hasDerivAt_const r wZeroAtom).add (hd1.const_mul wFirstAtom)).add
    (hd2.const_mul wSecondAtom)).add (hd5.const_mul wFifthAtom)
  convert htot using 1
  ring

theorem dualSmoothKernel_antitoneOn_early :
    AntitoneOn dualSmoothKernel (Set.Icc 0 ((43 : ℝ) / 100)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r : ℝ => -(r / 13) *
      (wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
        wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
        wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r)))
    (convex_Icc _ _) continuous_dualSmoothKernel.continuousOn ?_ ?_
  · intro r hr
    have hr_mem : r ∈ Set.Ioo 0 ((43 : ℝ) / 100) := by simpa [interior_Icc] using hr
    exact (hasDerivAt_dualSmoothKernel hr_mem.1.ne').hasDerivWithinAt
  · intro r hr
    have hr_mem : r ∈ Set.Ioo 0 ((43 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := hr_mem.1
    have hr_lt : r < (43 : ℝ) / 100 := hr_mem.2
    have h1 : (105128354080 : ℝ) / 10 ^ 10 < firstBesselRoot := firstBesselRoot_gt
    have h2 : secondBesselRoot < (142073924589 : ℝ) / 10 ^ 10 := secondBesselRoot_lt
    have h5 : fifthBesselRoot < (242627680424 : ℝ) / 10 ^ 10 := fifthBesselRoot_lt
    have hz1_pos : 0 ≤ firstBesselRoot * r := mul_nonneg firstBesselRoot_pos.le hr_pos.le
    have hz2_pos : 0 ≤ secondBesselRoot * r := mul_nonneg secondBesselRoot_pos.le hr_pos.le
    have hz5_pos : 0 ≤ fifthBesselRoot * r := mul_nonneg fifthBesselRoot_pos.le hr_pos.le
    have hz1_lt : firstBesselRoot * r < firstBesselRoot :=
      mul_lt_of_lt_one_right firstBesselRoot_pos (by linarith)
    have hz2_lt : secondBesselRoot * r < firstBesselRoot := by
      nlinarith [secondBesselRoot_pos]
    have hz5_lt : fifthBesselRoot * r < firstBesselRoot := by
      nlinarith [fifthBesselRoot_pos]
    have ho1 : 0 ≤ omegaFifteen (firstBesselRoot * r) := (omegaFifteen_pos_of_lt_first hz1_pos hz1_lt).le
    have ho2 : 0 ≤ omegaFifteen (secondBesselRoot * r) := (omegaFifteen_pos_of_lt_first hz2_pos hz2_lt).le
    have ho5 : 0 ≤ omegaFifteen (fifthBesselRoot * r) := (omegaFifteen_pos_of_lt_first hz5_pos hz5_lt).le
    have hw1 := wFirstAtom_pos.le
    have hw2 := wSecondAtom_pos.le
    have hw5 := wFifthAtom_pos.le
    have hsum : 0 ≤ wFirstAtom * firstBesselRoot ^ 2 * omegaFifteen (firstBesselRoot * r) +
        wSecondAtom * secondBesselRoot ^ 2 * omegaFifteen (secondBesselRoot * r) +
        wFifthAtom * fifthBesselRoot ^ 2 * omegaFifteen (fifthBesselRoot * r) := by positivity
    nlinarith only [hr_pos, hsum]

/-! ## Section 2: Alternating Taylor Envelopes and Cauchy–Schwarz Tail of `Ω₁₃` -/

private lemma integral_one_sub_sq_powFive_mul_even (k : ℕ) :
    (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5 * u ^ (2 * k)) =
      7680 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) *
        (2 * k + 7) * (2 * k + 9) * (2 * k + 11)) := by
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ =>
        v ^ (2 * k + 1) / (2 * k + 1 : ℝ) - 5 * v ^ (2 * k + 3) / (2 * k + 3 : ℝ) +
          10 * v ^ (2 * k + 5) / (2 * k + 5 : ℝ) - 10 * v ^ (2 * k + 7) / (2 * k + 7 : ℝ) +
          5 * v ^ (2 * k + 9) / (2 * k + 9 : ℝ) - v ^ (2 * k + 11) / (2 * k + 11 : ℝ))
        ((1 - u ^ 2) ^ 5 * u ^ (2 * k)) u := by
    intro u _
    have hp1 : HasDerivAt (fun v : ℝ => v ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (u ^ (2 * k)) u := by
      have h := (hasDerivAt_pow (2 * k + 1) u).div_const (2 * k + 1 : ℝ)
      convert h using 1
      have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
      simp [Nat.cast_add, mul_div_cancel_left₀ _ hne]
    have hp3 : HasDerivAt (fun v : ℝ => 5 * v ^ (2 * k + 3) / (2 * k + 3 : ℝ))
        (5 * u ^ (2 * k + 2)) u := by
      have h := ((hasDerivAt_pow (2 * k + 3) u).const_mul 5).div_const (2 * k + 3 : ℝ)
      convert h using 1
      have hne : (2 * k + 3 : ℝ) ≠ 0 := by positivity
      rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega]
      push_cast; field_simp [hne]
    have hp5 : HasDerivAt (fun v : ℝ => 10 * v ^ (2 * k + 5) / (2 * k + 5 : ℝ))
        (10 * u ^ (2 * k + 4)) u := by
      have h := ((hasDerivAt_pow (2 * k + 5) u).const_mul 10).div_const (2 * k + 5 : ℝ)
      convert h using 1
      have hne : (2 * k + 5 : ℝ) ≠ 0 := by positivity
      rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega]
      push_cast; field_simp [hne]
    have hp7 : HasDerivAt (fun v : ℝ => 10 * v ^ (2 * k + 7) / (2 * k + 7 : ℝ))
        (10 * u ^ (2 * k + 6)) u := by
      have h := ((hasDerivAt_pow (2 * k + 7) u).const_mul 10).div_const (2 * k + 7 : ℝ)
      convert h using 1
      have hne : (2 * k + 7 : ℝ) ≠ 0 := by positivity
      rw [show 2 * k + 7 - 1 = 2 * k + 6 by omega]
      push_cast; field_simp [hne]
    have hp9 : HasDerivAt (fun v : ℝ => 5 * v ^ (2 * k + 9) / (2 * k + 9 : ℝ))
        (5 * u ^ (2 * k + 8)) u := by
      have h := ((hasDerivAt_pow (2 * k + 9) u).const_mul 5).div_const (2 * k + 9 : ℝ)
      convert h using 1
      have hne : (2 * k + 9 : ℝ) ≠ 0 := by positivity
      rw [show 2 * k + 9 - 1 = 2 * k + 8 by omega]
      push_cast; field_simp [hne]
    have hp11 : HasDerivAt (fun v : ℝ => v ^ (2 * k + 11) / (2 * k + 11 : ℝ))
        (u ^ (2 * k + 10)) u := by
      have h := (hasDerivAt_pow (2 * k + 11) u).div_const (2 * k + 11 : ℝ)
      convert h using 1
      have hne : (2 * k + 11 : ℝ) ≠ 0 := by positivity
      simp [Nat.cast_add, mul_div_cancel_left₀ _ hne]
    convert ((((hp1.sub hp3).add hp5).sub hp7).add hp9).sub hp11 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  have hneg1 : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m + 1) = -1 := fun m => by
    rw [pow_add, pow_mul, neg_one_sq]; norm_num
  have hn1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := hneg1 k
  have hn3 : (-1 : ℝ) ^ (2 * k + 3) = -1 := by convert hneg1 (k + 1) using 2
  have hn5 : (-1 : ℝ) ^ (2 * k + 5) = -1 := by convert hneg1 (k + 2) using 2
  have hn7 : (-1 : ℝ) ^ (2 * k + 7) = -1 := by convert hneg1 (k + 3) using 2
  have hn9 : (-1 : ℝ) ^ (2 * k + 9) = -1 := by convert hneg1 (k + 4) using 2
  have hn11 : (-1 : ℝ) ^ (2 * k + 11) = -1 := by convert hneg1 (k + 5) using 2
  simp only [one_pow, hn1, hn3, hn5, hn7, hn9, hn11]
  have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hk3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hk5 : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
  have hk7 : (2 * (k : ℝ) + 7) ≠ 0 := by positivity
  have hk9 : (2 * (k : ℝ) + 9) ≠ 0 := by positivity
  have hk11 : (2 * (k : ℝ) + 11) ≠ 0 := by positivity
  field_simp [hk1, hk3, hk5, hk7, hk9, hk11]
  ring

private lemma omegaThirteen_taylor_integral (x : ℝ) (N : ℕ) :
    (693 / 512 : ℝ) * ∫ u in (-1 : ℝ)..1,
      (1 - u ^ 2) ^ 5 * ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) =
      ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
          (10395 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) *
            (2 * k + 7) * (2 * k + 9) * (2 * k + 11))) := by
  have hrew : (fun u : ℝ => (1 - u ^ 2) ^ 5 * ∑ k ∈ Finset.range N,
      ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) =
      fun u : ℝ => ∑ k ∈ Finset.range N,
        (((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) *
          ((1 - u ^ 2) ^ 5 * u ^ (2 * k)) := by
    ext u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_one_sub_sq_powFive_mul_even k]
    ring
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem omegaThirteen_ge_degFourteen (x : ℝ) :
    1 - x ^ 2 / 26 + x ^ 4 / 1560 - x ^ 6 / 159120 + x ^ 8 / 24186240 -
      x ^ 10 / 5079110400 + x ^ 12 / 1401834470400 - x ^ 14 / 490642064640000 ≤
      omegaThirteen x := by
  rw [omegaThirteen_eq_integral]
  have hsum_eq : ∀ u : ℝ,
      (∑ k ∈ Finset.range 8, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) =
      1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24 - (x * u) ^ 6 / 720 + (x * u) ^ 8 / 40320 -
        (x * u) ^ 10 / 3628800 + (x * u) ^ 12 / 479001600 - (x * u) ^ 14 / 87178291200 := by
    intro u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]; ring
  have hmono :
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5 *
        ∑ k ∈ Finset.range 8, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5 * Real.cos (x * u) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro u hu
    have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    rw [hsum_eq u]
    exact mul_le_mul_of_nonneg_left (cos_ge_degFourteen (x * u)) (pow_nonneg (sub_nonneg.mpr hu1) 5)
  have heval := omegaThirteen_taylor_integral x 8
  have hrhs :
      (∑ k ∈ Finset.range 8, ((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
        (10395 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) *
          (2 * k + 7) * (2 * k + 9) * (2 * k + 11)))) =
      1 - x ^ 2 / 26 + x ^ 4 / 1560 - x ^ 6 / 159120 + x ^ 8 / 24186240 -
        x ^ 10 / 5079110400 + x ^ 12 / 1401834470400 - x ^ 14 / 490642064640000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]; ring
  rw [hrhs] at heval
  linarith

theorem omegaThirteen_le_degSixteen (x : ℝ) :
    omegaThirteen x ≤
      1 - x ^ 2 / 26 + x ^ 4 / 1560 - x ^ 6 / 159120 + x ^ 8 / 24186240 -
        x ^ 10 / 5079110400 + x ^ 12 / 1401834470400 - x ^ 14 / 490642064640000 +
          x ^ 16 / 211957371924480000 := by
  rw [omegaThirteen_eq_integral]
  have hsum_eq : ∀ u : ℝ,
      (∑ k ∈ Finset.range 9, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) =
      1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24 - (x * u) ^ 6 / 720 + (x * u) ^ 8 / 40320 -
        (x * u) ^ 10 / 3628800 + (x * u) ^ 12 / 479001600 - (x * u) ^ 14 / 87178291200 +
          (x * u) ^ 16 / 20922789888000 := by
    intro u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]; ring
  have hmono :
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5 * Real.cos (x * u) ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 5 *
        ∑ k ∈ Finset.range 9, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro u hu
    have hu1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    rw [hsum_eq u]
    exact mul_le_mul_of_nonneg_left (cos_le_degSixteen (x * u)) (pow_nonneg (sub_nonneg.mpr hu1) 5)
  have heval := omegaThirteen_taylor_integral x 9
  have hrhs :
      (∑ k ∈ Finset.range 9, ((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
        (10395 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) *
          (2 * k + 7) * (2 * k + 9) * (2 * k + 11)))) =
      1 - x ^ 2 / 26 + x ^ 4 / 1560 - x ^ 6 / 159120 + x ^ 8 / 24186240 -
        x ^ 10 / 5079110400 + x ^ 12 / 1401834470400 - x ^ 14 / 490642064640000 +
          x ^ 16 / 211957371924480000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]; ring
  rw [hrhs] at heval
  linarith

/-- Cauchy–Schwarz asymptotic envelope
`|Ω₁₃(x)| ≤ 10395 * (x⁻⁶ + 15 x⁻⁸ + 315 x⁻¹⁰ + 945 x⁻¹¹)` for `x > 0`. -/
theorem abs_omegaThirteen_le_cs_tail {x : ℝ} (hx : 0 < x) :
    |omegaThirteen x| ≤ 10395 * (1 / x ^ 6 + 15 / x ^ 8 + 315 / x ^ 10 + 945 / x ^ 11) := by
  rw [omegaThirteen_of_ne_zero hx.ne']
  let a : ℝ := 15 * x ^ 4 - 420 * x ^ 2 + 945
  let b : ℝ := -x ^ 5 + 105 * x ^ 3 - 945 * x
  have hnum_eq :
      (155925 * x ^ 4 - 4365900 * x ^ 2 + 9823275) * Real.sin x +
        (-10395 * x ^ 5 + 1091475 * x ^ 3 - 9823275 * x) * Real.cos x =
      10395 * (a * Real.sin x + b * Real.cos x) := by dsimp [a, b]; ring
  have hcs : (a * Real.sin x + b * Real.cos x) ^ 2 ≤ (x ^ 5 + 15 * x ^ 3 + 315 * x + 945) ^ 2 := by
    have htrig : (a * Real.sin x + b * Real.cos x) ^ 2 + (a * Real.cos x - b * Real.sin x) ^ 2 =
        (a ^ 2 + b ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
    rw [Real.sin_sq_add_cos_sq, mul_one] at htrig
    have hdiff : (x ^ 5 + 15 * x ^ 3 + 315 * x + 945) ^ 2 - (a ^ 2 + b ^ 2) =
        15 * x ^ 8 + 540 * x ^ 6 + 1890 * x ^ 5 + 3150 * x ^ 4 + 28350 * x ^ 3 + 595350 * x := by
      dsimp [a, b]; ring
    have hnn1 : 0 ≤ (a * Real.cos x - b * Real.sin x) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ 15 * x ^ 8 + 540 * x ^ 6 + 1890 * x ^ 5 + 3150 * x ^ 4 +
        28350 * x ^ 3 + 595350 * x := by positivity
    linarith
  have habs : |a * Real.sin x + b * Real.cos x| ≤ x ^ 5 + 15 * x ^ 3 + 315 * x + 945 := by
    have hpos : 0 ≤ x ^ 5 + 15 * x ^ 3 + 315 * x + 945 := by positivity
    exact (sq_le_sq.mp hcs).trans_eq (abs_of_nonneg hpos)
  have hrew : 10395 * (1 / x ^ 6 + 15 / x ^ 8 + 315 / x ^ 10 + 945 / x ^ 11) =
      10395 * (x ^ 5 + 15 * x ^ 3 + 315 * x + 945) / x ^ 11 := by
    field_simp [hx.ne']
  rw [hnum_eq, hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10395),
    abs_of_pos (pow_pos hx 11)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num)) (pow_pos hx 11).le

lemma omegaThirteen_cs_mono {x c : ℝ} (hc : 0 < c) (hcx : c < x) :
    |omegaThirteen x| ≤ 10395 * (1 / c ^ 6 + 15 / c ^ 8 + 315 / c ^ 10 + 945 / c ^ 11) := by
  have hx : 0 < x := hc.trans hcx
  have ht := abs_omegaThirteen_le_cs_tail hx
  have h6 : 1 / x ^ 6 ≤ 1 / c ^ 6 :=
    one_div_le_one_div_of_le (pow_pos hc 6) (pow_le_pow_left₀ hc.le hcx.le 6)
  have h8 : 15 / x ^ 8 ≤ 15 / c ^ 8 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hc 8) (pow_le_pow_left₀ hc.le hcx.le 8)
  have h10 : 315 / x ^ 10 ≤ 315 / c ^ 10 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hc 10) (pow_le_pow_left₀ hc.le hcx.le 10)
  have h11 : 945 / x ^ 11 ≤ 945 / c ^ 11 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hc 11) (pow_le_pow_left₀ hc.le hcx.le 11)
  linarith

theorem dualSmoothKernel_nonneg_tail {r : ℝ} (hr : (135 : ℝ) / 100 ≤ r) :
    0 ≤ dualSmoothKernel r := by
  unfold dualSmoothKernel
  have hz1_lo := firstBesselRoot_gt
  have hz2_lo := secondBesselRoot_gt
  have hz5_lo := fifthBesselRoot_gt
  have hx1 : (1419 : ℝ) / 100 < firstBesselRoot * r := by nlinarith only [hz1_lo, hr]
  have hx2 : (1917 : ℝ) / 100 < secondBesselRoot * r := by nlinarith only [hz2_lo, hr]
  have hx5 : (3275 : ℝ) / 100 < fifthBesselRoot * r := by nlinarith only [hz5_lo, hr]
  have ht1 := omegaThirteen_cs_mono (by norm_num) hx1
  have ht2 := omegaThirteen_cs_mono (by norm_num) hx2
  have ht5 := omegaThirteen_cs_mono (by norm_num) hx5
  have hw0 := besselDualOpt_gt; change (1780847 : ℝ) / 10 ^ 10 < wZeroAtom at hw0
  have hw1_hi := wFirstAtom_bounds.2; have hw1_pos := wFirstAtom_pos
  have hw2_hi := wSecondAtom_bounds.2; have hw2_pos := wSecondAtom_pos
  have hw5_hi := wFifthAtom_bounds.2; have hw5_pos := wFifthAtom_pos
  have h1 : -(wFirstAtom * (10395 * (1 / ((1419 / 100 : ℝ) ^ 6) + 15 / ((1419 / 100 : ℝ) ^ 8) +
      315 / ((1419 / 100 : ℝ) ^ 10) + 945 / ((1419 / 100 : ℝ) ^ 11)))) ≤
      wFirstAtom * omegaThirteen (firstBesselRoot * r) := by
    have ha := neg_abs_le (omegaThirteen (firstBesselRoot * r))
    nlinarith only [hw1_pos, ht1, ha]
  have h2 : -(wSecondAtom * (10395 * (1 / ((1917 / 100 : ℝ) ^ 6) + 15 / ((1917 / 100 : ℝ) ^ 8) +
      315 / ((1917 / 100 : ℝ) ^ 10) + 945 / ((1917 / 100 : ℝ) ^ 11)))) ≤
      wSecondAtom * omegaThirteen (secondBesselRoot * r) := by
    have ha := neg_abs_le (omegaThirteen (secondBesselRoot * r))
    nlinarith only [hw2_pos, ht2, ha]
  have h5 : -(wFifthAtom * (10395 * (1 / ((3275 / 100 : ℝ) ^ 6) + 15 / ((3275 / 100 : ℝ) ^ 8) +
      315 / ((3275 / 100 : ℝ) ^ 10) + 945 / ((3275 / 100 : ℝ) ^ 11)))) ≤
      wFifthAtom * omegaThirteen (fifthBesselRoot * r) := by
    have ha := neg_abs_le (omegaThirteen (fifthBesselRoot * r))
    nlinarith only [hw5_pos, ht5, ha]
  nlinarith only [hw0, hw1_hi, hw2_hi, hw5_hi, h1, h2, h5]

/-! ## Section 3: Sixth-Order Taylor Positivity Near `r = 1`, `ZInt` Grids, and Global Nonnegativity -/

theorem sin_firstBesselRoot :
    Real.sin firstBesselRoot =
      besselQuintic firstBesselRoot / Real.sqrt (besselRadicand firstBesselRoot) := by
  have h0 : omegaFifteenNum firstBesselRoot = 0 := omegaFifteenNum_firstBesselRoot
  unfold omegaFifteenNum at h0
  have hp6 : besselSextic firstBesselRoot ≠ 0 :=
    (besselSextic_pos_on_band (by linarith [firstBesselRoot_gt])
      (by linarith [firstBesselRoot_lt])).ne'
  rw [cos_firstBesselRoot] at h0
  have h1 : besselSextic firstBesselRoot * Real.sin firstBesselRoot =
      besselSextic firstBesselRoot *
        (besselQuintic firstBesselRoot / Real.sqrt (besselRadicand firstBesselRoot)) := by
    ring_nf at h0 ⊢; linarith
  exact mul_left_cancel₀ hp6 h1

theorem sin_secondBesselRoot :
    Real.sin secondBesselRoot =
      -besselQuintic secondBesselRoot / Real.sqrt (besselRadicand secondBesselRoot) := by
  have h0 : omegaFifteenNum secondBesselRoot = 0 := omegaFifteenNum_secondBesselRoot
  unfold omegaFifteenNum at h0
  have hp6 : besselSextic secondBesselRoot ≠ 0 :=
    (besselSextic_neg_of_ge (by linarith [secondBesselRoot_gt])).ne
  rw [cos_secondBesselRoot] at h0
  have h1 : besselSextic secondBesselRoot * Real.sin secondBesselRoot =
      besselSextic secondBesselRoot *
        (-besselQuintic secondBesselRoot / Real.sqrt (besselRadicand secondBesselRoot)) := by
    ring_nf at h0 ⊢; linarith
  exact mul_left_cancel₀ hp6 h1

theorem sin_fifthBesselRoot :
    Real.sin fifthBesselRoot =
      besselQuintic fifthBesselRoot / Real.sqrt (besselRadicand fifthBesselRoot) := by
  have h0 : omegaFifteenNum fifthBesselRoot = 0 := omegaFifteenNum_fifthBesselRoot
  unfold omegaFifteenNum at h0
  have hp6 : besselSextic fifthBesselRoot ≠ 0 :=
    (besselSextic_neg_of_ge (by linarith [fifthBesselRoot_gt])).ne
  rw [cos_fifthBesselRoot] at h0
  have h1 : besselSextic fifthBesselRoot * Real.sin fifthBesselRoot =
      besselSextic fifthBesselRoot *
        (besselQuintic fifthBesselRoot / Real.sqrt (besselRadicand fifthBesselRoot)) := by
    ring_nf at h0 ⊢; linarith
  exact mul_left_cancel₀ hp6 h1

private def cosDegEight (u : ℝ) : ℝ :=
  1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320

private def sinDegNine (u : ℝ) : ℝ :=
  u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880

private lemma abs_cos_sub_degEight_le (u : ℝ) :
    |Real.cos u - cosDegEight u| ≤ u ^ 10 / 3628800 := by
  unfold cosDegEight
  have h1 := cos_ge_degTen u
  have h2 := cos_le_degEight u
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sin_sub_degNine_le (u : ℝ) :
    |Real.sin u - sinDegNine u| ≤ |u| ^ 11 / 39916800 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    rw [Real.sin_neg, abs_neg] at h
    have hneg : |Real.sin u - sinDegNine u| = |-Real.sin u - sinDegNine (-u)| := by
      unfold sinDegNine; rw [← abs_neg]; congr 1; ring
    rw [hneg]; exact h
  unfold sinDegNine
  have h1 := sin_ge_degEleven hu
  have h2 := sin_le_degNine hu
  rw [abs_of_nonneg hu, abs_le]
  constructor <;> linarith

private lemma abs_cos_sub_degFourteen_le (u : ℝ) :
    |Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 -
      u ^ 10 / 3628800 + u ^ 12 / 479001600 - u ^ 14 / 87178291200)| ≤
      u ^ 16 / 20922789888000 := by
  have h1 := cos_ge_degFourteen u
  have h2 := cos_le_degSixteen u
  rw [abs_le]
  constructor <;> linarith

lemma abs_sin_sub_degFifteen_le (u : ℝ) :
    |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 -
      u ^ 11 / 39916800 + u ^ 13 / 6227020800 - u ^ 15 / 1307674368000)| ≤
      |u| ^ 15 / 1307674368000 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    rw [Real.sin_neg, abs_neg] at h
    have hneg : |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 -
        u ^ 11 / 39916800 + u ^ 13 / 6227020800 - u ^ 15 / 1307674368000)| =
        |-Real.sin u - (-u - (-u) ^ 3 / 6 + (-u) ^ 5 / 120 - (-u) ^ 7 / 5040 + (-u) ^ 9 / 362880 -
        (-u) ^ 11 / 39916800 + (-u) ^ 13 / 6227020800 - (-u) ^ 15 / 1307674368000)| := by
      rw [← abs_neg]; congr 1; ring
    rw [hneg]; exact h
  have h1 := sin_ge_degFifteen hu
  have h2 := sin_le_degThirteen hu
  rw [abs_of_nonneg hu, abs_le]
  constructor
  · have : 0 ≤ u ^ 15 / 1307674368000 := by positivity
    linarith
  · linarith

private def nearPolyA (z t : ℝ) : ℝ :=
  z ^ 11 +
    t * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z) +
    t ^ 2 * (10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3) +
    t ^ 3 * (10 * z ^ 11 - 945 * z ^ 9 - 6300 * z ^ 7 + 23625 * z ^ 5 + 1091475 * z ^ 3) +
    t ^ 4 * (5 * z ^ 11 - 735 * z ^ 9 + 4725 * z ^ 7 + 103950 * z ^ 5) +
    t ^ 5 * (z ^ 11 - 210 * z ^ 9 + 4725 * z ^ 7 - 10395 * z ^ 5)

private def nearPolyB (z t : ℝ) : ℝ :=
  (6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275) +
    t * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2) +
    t ^ 2 * (120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2) +
    t ^ 3 * (150 * z ^ 10 - 2205 * z ^ 8 - 47250 * z ^ 6 - 467775 * z ^ 4) +
    t ^ 4 * (90 * z ^ 10 - 3150 * z ^ 8 - 18900 * z ^ 6 + 155925 * z ^ 4) +
    t ^ 5 * (21 * z ^ 10 - 1260 * z ^ 8 + 10395 * z ^ 6)

private def nearPolyAMaj (zh : ℝ) : ℝ :=
  zh ^ 11 +
    (1 / 10) * (5 * zh ^ 11 + 105 * zh ^ 9 + 2520 * zh ^ 7 + 56700 * zh ^ 5 + 992250 * zh ^ 3 + 9823275 * zh) +
    (1 / 100) * (10 * zh ^ 11 + 525 * zh ^ 9 + 8820 * zh ^ 7 + 127575 * zh ^ 5 + 1091475 * zh ^ 3) +
    (1 / 1000) * (10 * zh ^ 11 + 945 * zh ^ 9 + 6300 * zh ^ 7 + 23625 * zh ^ 5 + 1091475 * zh ^ 3) +
    (1 / 10000) * (5 * zh ^ 11 + 735 * zh ^ 9 + 4725 * zh ^ 7 + 103950 * zh ^ 5) +
    (1 / 100000) * (zh ^ 11 + 210 * zh ^ 9 + 4725 * zh ^ 7 + 10395 * zh ^ 5)

private def nearPolyBMaj (zh : ℝ) : ℝ :=
  (6 * zh ^ 10 + 105 * zh ^ 8 + 2520 * zh ^ 6 + 56700 * zh ^ 4 + 992250 * zh ^ 2 + 9823275) +
    (1 / 10) * (45 * zh ^ 10 + 525 * zh ^ 8 + 8820 * zh ^ 6 + 127575 * zh ^ 4 + 1091475 * zh ^ 2) +
    (1 / 100) * (120 * zh ^ 10 + 105 * zh ^ 8 + 12600 * zh ^ 6 + 354375 * zh ^ 4 + 4365900 * zh ^ 2) +
    (1 / 1000) * (150 * zh ^ 10 + 2205 * zh ^ 8 + 47250 * zh ^ 6 + 467775 * zh ^ 4) +
    (1 / 10000) * (90 * zh ^ 10 + 3150 * zh ^ 8 + 18900 * zh ^ 6 + 155925 * zh ^ 4) +
    (1 / 100000) * (21 * zh ^ 10 + 1260 * zh ^ 8 + 10395 * zh ^ 6)

private lemma abs_nearPolyA_le {z zh d : ℝ} (hz0 : 0 ≤ z) (hzh : z ≤ zh) (hd : |d| ≤ 1 / 10) :
    |nearPolyA z d| ≤ nearPolyAMaj zh := by
  have hd_b := abs_le.mp hd
  have hd2 : |d| ^ 2 ≤ 1 / 100 := by nlinarith [abs_nonneg d]
  have hd3 : |d| ^ 3 ≤ 1 / 1000 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 3; norm_num at this; exact this
  have hd4 : |d| ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 4; norm_num at this; exact this
  have hd5 : |d| ^ 5 ≤ 1 / 100000 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 5; norm_num at this; exact this
  have hp : ∀ n : ℕ, 0 ≤ z ^ n ∧ z ^ n ≤ zh ^ n := fun n =>
    ⟨pow_nonneg hz0 n, pow_le_pow_left₀ hz0 hzh n⟩
  have h1 := hp 1; have h3 := hp 3; have h5 := hp 5
  have h7 := hp 7; have h9 := hp 9; have h11 := hp 11
  simp only [pow_one] at h1
  have c1 : |5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z| ≤
      5 * zh ^ 11 + 105 * zh ^ 9 + 2520 * zh ^ 7 + 56700 * zh ^ 5 + 992250 * zh ^ 3 + 9823275 * zh := by
    rw [abs_le]; constructor <;> linarith
  have c2 : |10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3| ≤
      10 * zh ^ 11 + 525 * zh ^ 9 + 8820 * zh ^ 7 + 127575 * zh ^ 5 + 1091475 * zh ^ 3 := by
    rw [abs_le]; constructor <;> linarith
  have c3 : |10 * z ^ 11 - 945 * z ^ 9 - 6300 * z ^ 7 + 23625 * z ^ 5 + 1091475 * z ^ 3| ≤
      10 * zh ^ 11 + 945 * zh ^ 9 + 6300 * zh ^ 7 + 23625 * zh ^ 5 + 1091475 * zh ^ 3 := by
    rw [abs_le]; constructor <;> linarith
  have c4 : |5 * z ^ 11 - 735 * z ^ 9 + 4725 * z ^ 7 + 103950 * z ^ 5| ≤
      5 * zh ^ 11 + 735 * zh ^ 9 + 4725 * zh ^ 7 + 103950 * zh ^ 5 := by
    rw [abs_le]; constructor <;> linarith
  have c5 : |z ^ 11 - 210 * z ^ 9 + 4725 * z ^ 7 - 10395 * z ^ 5| ≤
      zh ^ 11 + 210 * zh ^ 9 + 4725 * zh ^ 7 + 10395 * zh ^ 5 := by
    rw [abs_le]; constructor <;> linarith
  have m1 := mul_le_mul hd c1 (abs_nonneg _) (by positivity)
  have m2 := mul_le_mul hd2 c2 (abs_nonneg _) (by positivity)
  have m3 := mul_le_mul hd3 c3 (abs_nonneg _) (by positivity)
  have m4 := mul_le_mul hd4 c4 (abs_nonneg _) (by positivity)
  have m5 := mul_le_mul hd5 c5 (abs_nonneg _) (by positivity)
  rw [← abs_pow, ← abs_mul] at m2 m3 m4 m5
  rw [← abs_mul] at m1
  unfold nearPolyA nearPolyAMaj
  have htri : |z ^ 11 +
      d * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z) +
      d ^ 2 * (10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3) +
      d ^ 3 * (10 * z ^ 11 - 945 * z ^ 9 - 6300 * z ^ 7 + 23625 * z ^ 5 + 1091475 * z ^ 3) +
      d ^ 4 * (5 * z ^ 11 - 735 * z ^ 9 + 4725 * z ^ 7 + 103950 * z ^ 5) +
      d ^ 5 * (z ^ 11 - 210 * z ^ 9 + 4725 * z ^ 7 - 10395 * z ^ 5)| ≤
      |z ^ 11| +
      |d * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z)| +
      |d ^ 2 * (10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3)| +
      |d ^ 3 * (10 * z ^ 11 - 945 * z ^ 9 - 6300 * z ^ 7 + 23625 * z ^ 5 + 1091475 * z ^ 3)| +
      |d ^ 4 * (5 * z ^ 11 - 735 * z ^ 9 + 4725 * z ^ 7 + 103950 * z ^ 5)| +
      |d ^ 5 * (z ^ 11 - 210 * z ^ 9 + 4725 * z ^ 7 - 10395 * z ^ 5)| := by
    have t1 := abs_add_le (z ^ 11)
      (d * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z))
    have t2 := abs_add_le (z ^ 11 +
      d * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z))
      (d ^ 2 * (10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3))
    have t3 := abs_add_le (z ^ 11 +
      d * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z) +
      d ^ 2 * (10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3))
      (d ^ 3 * (10 * z ^ 11 - 945 * z ^ 9 - 6300 * z ^ 7 + 23625 * z ^ 5 + 1091475 * z ^ 3))
    have t4 := abs_add_le (z ^ 11 +
      d * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z) +
      d ^ 2 * (10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3) +
      d ^ 3 * (10 * z ^ 11 - 945 * z ^ 9 - 6300 * z ^ 7 + 23625 * z ^ 5 + 1091475 * z ^ 3))
      (d ^ 4 * (5 * z ^ 11 - 735 * z ^ 9 + 4725 * z ^ 7 + 103950 * z ^ 5))
    have t5 := abs_add_le (z ^ 11 +
      d * (5 * z ^ 11 - 105 * z ^ 9 - 2520 * z ^ 7 - 56700 * z ^ 5 - 992250 * z ^ 3 - 9823275 * z) +
      d ^ 2 * (10 * z ^ 11 - 525 * z ^ 9 - 8820 * z ^ 7 - 127575 * z ^ 5 - 1091475 * z ^ 3) +
      d ^ 3 * (10 * z ^ 11 - 945 * z ^ 9 - 6300 * z ^ 7 + 23625 * z ^ 5 + 1091475 * z ^ 3) +
      d ^ 4 * (5 * z ^ 11 - 735 * z ^ 9 + 4725 * z ^ 7 + 103950 * z ^ 5))
      (d ^ 5 * (z ^ 11 - 210 * z ^ 9 + 4725 * z ^ 7 - 10395 * z ^ 5))
    linarith
  rw [abs_of_nonneg h11.1] at htri
  linarith

private lemma abs_nearPolyB_le {z zh d : ℝ} (hz0 : 0 ≤ z) (hzh : z ≤ zh) (hd : |d| ≤ 1 / 10) :
    |nearPolyB z d| ≤ nearPolyBMaj zh := by
  have hd2 : |d| ^ 2 ≤ 1 / 100 := by nlinarith [abs_nonneg d, abs_le.mp hd]
  have hd3 : |d| ^ 3 ≤ 1 / 1000 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 3; norm_num at this; exact this
  have hd4 : |d| ^ 4 ≤ 1 / 10000 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 4; norm_num at this; exact this
  have hd5 : |d| ^ 5 ≤ 1 / 100000 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 5; norm_num at this; exact this
  have hp : ∀ n : ℕ, 0 ≤ z ^ n ∧ z ^ n ≤ zh ^ n := fun n =>
    ⟨pow_nonneg hz0 n, pow_le_pow_left₀ hz0 hzh n⟩
  have h2 := hp 2; have h4 := hp 4; have h6 := hp 6; have h8 := hp 8; have h10 := hp 10
  have c0 : |6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275| ≤
      6 * zh ^ 10 + 105 * zh ^ 8 + 2520 * zh ^ 6 + 56700 * zh ^ 4 + 992250 * zh ^ 2 + 9823275 := by
    rw [abs_le]; constructor <;> linarith
  have c1 : |45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2| ≤
      45 * zh ^ 10 + 525 * zh ^ 8 + 8820 * zh ^ 6 + 127575 * zh ^ 4 + 1091475 * zh ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have c2 : |120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2| ≤
      120 * zh ^ 10 + 105 * zh ^ 8 + 12600 * zh ^ 6 + 354375 * zh ^ 4 + 4365900 * zh ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have c3 : |150 * z ^ 10 - 2205 * z ^ 8 - 47250 * z ^ 6 - 467775 * z ^ 4| ≤
      150 * zh ^ 10 + 2205 * zh ^ 8 + 47250 * zh ^ 6 + 467775 * zh ^ 4 := by
    rw [abs_le]; constructor <;> linarith
  have c4 : |90 * z ^ 10 - 3150 * z ^ 8 - 18900 * z ^ 6 + 155925 * z ^ 4| ≤
      90 * zh ^ 10 + 3150 * zh ^ 8 + 18900 * zh ^ 6 + 155925 * zh ^ 4 := by
    rw [abs_le]; constructor <;> linarith
  have c5 : |21 * z ^ 10 - 1260 * z ^ 8 + 10395 * z ^ 6| ≤
      21 * zh ^ 10 + 1260 * zh ^ 8 + 10395 * zh ^ 6 := by
    rw [abs_le]; constructor <;> linarith
  have m1 := mul_le_mul hd c1 (abs_nonneg _) (by positivity)
  have m2 := mul_le_mul hd2 c2 (abs_nonneg _) (by positivity)
  have m3 := mul_le_mul hd3 c3 (abs_nonneg _) (by positivity)
  have m4 := mul_le_mul hd4 c4 (abs_nonneg _) (by positivity)
  have m5 := mul_le_mul hd5 c5 (abs_nonneg _) (by positivity)
  rw [← abs_pow, ← abs_mul] at m2 m3 m4 m5
  rw [← abs_mul] at m1
  unfold nearPolyB nearPolyBMaj
  have htri : |(6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275) +
      d * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2) +
      d ^ 2 * (120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2) +
      d ^ 3 * (150 * z ^ 10 - 2205 * z ^ 8 - 47250 * z ^ 6 - 467775 * z ^ 4) +
      d ^ 4 * (90 * z ^ 10 - 3150 * z ^ 8 - 18900 * z ^ 6 + 155925 * z ^ 4) +
      d ^ 5 * (21 * z ^ 10 - 1260 * z ^ 8 + 10395 * z ^ 6)| ≤
      |6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275| +
      |d * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2)| +
      |d ^ 2 * (120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2)| +
      |d ^ 3 * (150 * z ^ 10 - 2205 * z ^ 8 - 47250 * z ^ 6 - 467775 * z ^ 4)| +
      |d ^ 4 * (90 * z ^ 10 - 3150 * z ^ 8 - 18900 * z ^ 6 + 155925 * z ^ 4)| +
      |d ^ 5 * (21 * z ^ 10 - 1260 * z ^ 8 + 10395 * z ^ 6)| := by
    have t1 := abs_add_le (6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275)
      (d * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2))
    have t2 := abs_add_le ((6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275) +
      d * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2))
      (d ^ 2 * (120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2))
    have t3 := abs_add_le ((6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275) +
      d * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2) +
      d ^ 2 * (120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2))
      (d ^ 3 * (150 * z ^ 10 - 2205 * z ^ 8 - 47250 * z ^ 6 - 467775 * z ^ 4))
    have t4 := abs_add_le ((6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275) +
      d * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2) +
      d ^ 2 * (120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2) +
      d ^ 3 * (150 * z ^ 10 - 2205 * z ^ 8 - 47250 * z ^ 6 - 467775 * z ^ 4))
      (d ^ 4 * (90 * z ^ 10 - 3150 * z ^ 8 - 18900 * z ^ 6 + 155925 * z ^ 4))
    have t5 := abs_add_le ((6 * z ^ 10 + 105 * z ^ 8 + 2520 * z ^ 6 + 56700 * z ^ 4 + 992250 * z ^ 2 + 9823275) +
      d * (45 * z ^ 10 + 525 * z ^ 8 + 8820 * z ^ 6 + 127575 * z ^ 4 + 1091475 * z ^ 2) +
      d ^ 2 * (120 * z ^ 10 + 105 * z ^ 8 - 12600 * z ^ 6 - 354375 * z ^ 4 - 4365900 * z ^ 2) +
      d ^ 3 * (150 * z ^ 10 - 2205 * z ^ 8 - 47250 * z ^ 6 - 467775 * z ^ 4) +
      d ^ 4 * (90 * z ^ 10 - 3150 * z ^ 8 - 18900 * z ^ 6 + 155925 * z ^ 4))
      (d ^ 5 * (21 * z ^ 10 - 1260 * z ^ 8 + 10395 * z ^ 6))
    linarith
  linarith

private lemma nearPoly_rem_le {w wh z zl zh R Rl eps d M : ℝ}
    (hw0 : 0 ≤ w) (hwh : w ≤ wh)
    (hzl0 : 0 < zl) (hzl : zl ≤ z) (hzh : z ≤ zh)
    (hRl0 : 0 < Rl) (hRl : Rl ≤ R)
    (heps : |eps| = 1) (hd : |d| ≤ 1 / 10)
    (hM : wh * (10395 / (zl ^ 11 * Rl)) *
      (nearPolyAMaj zh * (zh ^ 10 * (1 / 10) ^ 4 / 3628800) +
       nearPolyBMaj zh * (zh ^ 11 * (1 / 10) ^ 5 / 39916800)) ≤ M) :
    |w * (10395 / (z ^ 11 * R)) * eps *
      (nearPolyA z d * (Real.cos (z * d) - cosDegEight (z * d)) +
       nearPolyB z d * (Real.sin (z * d) - sinDegNine (z * d)))| ≤ M * d ^ 6 := by
  have hz0 : 0 < z := hzl0.trans_le hzl
  have hR0 : 0 < R := hRl0.trans_le hRl
  have hd6_nn : 0 ≤ d ^ 6 := by positivity
  have hd6_abs : |d| ^ 6 = d ^ 6 := by
    have : |d| ^ 6 = (|d| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  have hpref : w * (10395 / (z ^ 11 * R)) ≤ wh * (10395 / (zl ^ 11 * Rl)) := by
    refine mul_le_mul hwh ?_ (by positivity) (hw0.trans hwh)
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (pow_pos hzl0 11) hRl0)
      (mul_le_mul (pow_le_pow_left₀ hzl0.le hzl 11) hRl hRl0.le (pow_nonneg hz0.le 11))
  have hrc : |Real.cos (z * d) - cosDegEight (z * d)| ≤
      (zh ^ 10 * (1 / 10) ^ 4 / 3628800) * d ^ 6 := by
    have h1 := abs_cos_sub_degEight_le (z * d)
    have hd4_abs : |d| ^ 4 = d ^ 4 := by
      have : |d| ^ 4 = (|d| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    have h2 : (z * d) ^ 10 = z ^ 10 * (|d| ^ 4 * d ^ 6) := by
      rw [mul_pow, hd4_abs]; ring
    rw [h2] at h1
    have h3 : z ^ 10 * (|d| ^ 4 * d ^ 6) / 3628800 ≤
        (zh ^ 10 * (1 / 10) ^ 4 / 3628800) * d ^ 6 := by
      have hz10 : z ^ 10 ≤ zh ^ 10 := pow_le_pow_left₀ hz0.le hzh 10
      have hd4 : |d| ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ (abs_nonneg d) hd 4
      have hm := mul_le_mul hz10 hd4 (by positivity) (pow_nonneg (hz0.le.trans hzh) 10)
      have hm6 := mul_le_mul_of_nonneg_right hm hd6_nn
      linarith
    exact h1.trans h3
  have hrs : |Real.sin (z * d) - sinDegNine (z * d)| ≤
      (zh ^ 11 * (1 / 10) ^ 5 / 39916800) * d ^ 6 := by
    have h1 := abs_sin_sub_degNine_le (z * d)
    have h2 : |z * d| ^ 11 = z ^ 11 * (|d| ^ 5 * d ^ 6) := by
      rw [abs_mul, abs_of_pos hz0, mul_pow, ← hd6_abs]; ring
    rw [h2] at h1
    have h3 : z ^ 11 * (|d| ^ 5 * d ^ 6) / 39916800 ≤
        (zh ^ 11 * (1 / 10) ^ 5 / 39916800) * d ^ 6 := by
      have hz11 : z ^ 11 ≤ zh ^ 11 := pow_le_pow_left₀ hz0.le hzh 11
      have hd5 : |d| ^ 5 ≤ (1 / 10) ^ 5 := pow_le_pow_left₀ (abs_nonneg d) hd 5
      have hm := mul_le_mul hz11 hd5 (by positivity) (pow_nonneg (hz0.le.trans hzh) 11)
      have hm6 := mul_le_mul_of_nonneg_right hm hd6_nn
      linarith
    exact h1.trans h3
  have hA := abs_nearPolyA_le hz0.le hzh hd
  have hB := abs_nearPolyB_le hz0.le hzh hd
  have hAM_nn : 0 ≤ nearPolyAMaj zh := (abs_nonneg _).trans hA
  have hBM_nn : 0 ≤ nearPolyBMaj zh := (abs_nonneg _).trans hB
  have hinner :
      |nearPolyA z d * (Real.cos (z * d) - cosDegEight (z * d)) +
       nearPolyB z d * (Real.sin (z * d) - sinDegNine (z * d))| ≤
      (nearPolyAMaj zh * (zh ^ 10 * (1 / 10) ^ 4 / 3628800) +
       nearPolyBMaj zh * (zh ^ 11 * (1 / 10) ^ 5 / 39916800)) * d ^ 6 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have p1 := mul_le_mul hA hrc (abs_nonneg _) hAM_nn
    have p2 := mul_le_mul hB hrs (abs_nonneg _) hBM_nn
    linarith
  rw [abs_mul, abs_mul, heps, mul_one, abs_of_nonneg (by positivity : 0 ≤ w * (10395 / (z ^ 11 * R)))]
  have hwh0 : 0 ≤ wh := hw0.trans hwh
  have hprod := mul_le_mul hpref hinner (abs_nonneg _) (by positivity)
  have hrew : wh * (10395 / (zl ^ 11 * Rl)) *
      ((nearPolyAMaj zh * (zh ^ 10 * (1 / 10) ^ 4 / 3628800) +
        nearPolyBMaj zh * (zh ^ 11 * (1 / 10) ^ 5 / 39916800)) * d ^ 6) =
      (wh * (10395 / (zl ^ 11 * Rl)) *
        (nearPolyAMaj zh * (zh ^ 10 * (1 / 10) ^ 4 / 3628800) +
         nearPolyBMaj zh * (zh ^ 11 * (1 / 10) ^ 5 / 39916800))) * d ^ 6 := by ring
  rw [hrew] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_right hM hd6_nn)

private def nearCancelPoly (z t : ℝ) : ℝ :=
  1 + 11 * t + (55 - z ^ 2 / 2) * t ^ 2 + (165 - 7 * z ^ 2 / 2) * t ^ 3 +
    (z ^ 4 / 24 - 25 * z ^ 2 / 2 + 330) * t ^ 4 +
    (31 * z ^ 4 / 120 - 57 * z ^ 2 / 2 + 462) * t ^ 5

private def nearTailPoly (z t : ℝ) : ℝ :=
  (-z ^ 6 / 720 + 19 * z ^ 4 / 24 - 45 * z ^ 2 + 462) +
    (-41 * z ^ 6 / 5040 + 37 * z ^ 4 / 24 - 51 * z ^ 2 + 330) * t +
    (z ^ 8 / 40320 - 23 * z ^ 6 / 1008 + 25 * z ^ 4 / 12 - 42 * z ^ 2 + 165) * t ^ 2 +
    (17 * z ^ 8 / 120960 - 121 * z ^ 6 / 3024 + 73 * z ^ 4 / 36 - 25 * z ^ 2 + 55) * t ^ 3 +
    (z ^ 8 / 2688 - 73 * z ^ 6 / 1512 + 259 * z ^ 4 / 180 - 21 * z ^ 2 / 2 + 11) * t ^ 4 +
    (z ^ 8 / 1728 - 641 * z ^ 6 / 15120 + 209 * z ^ 4 / 288 - 205 * z ^ 2 / 64 - 187 / 128) * t ^ 5 +
    (13 * z ^ 8 / 24192 - 41 * z ^ 6 / 1440 + 91 * z ^ 4 / 384 - 99 * z ^ 2 / 128) * t ^ 6 +
    (11 * z ^ 8 / 40320 - z ^ 6 / 72 + 25 * z ^ 4 / 384 + 11 * z ^ 2 / 64) * t ^ 7 +
    (z ^ 8 / 17280 - z ^ 6 / 288 + 11 * z ^ 4 / 384) * t ^ 8

private lemma nearPoly_taylor_identity (z d : ℝ) :
    nearPolyA z d * cosDegEight (z * d) + nearPolyB z d * sinDegNine (z * d) =
      z ^ 11 * (nearCancelPoly z d + d ^ 6 * nearTailPoly z d) := by
  unfold nearPolyA nearPolyB cosDegEight sinDegNine nearCancelPoly nearTailPoly
  ring

private lemma nearPoly_trig_identity {z d R eps : ℝ} (hz : z ≠ 0) (hR : R ≠ 0) (hr : 1 + d ≠ 0)
    (hcos : Real.cos z = eps * besselSextic z / R)
    (hsin : Real.sin z = -eps * besselQuintic z / R) :
    (1 + d) ^ 11 * omegaThirteen (z * (1 + d)) =
      (10395 / (z ^ 11 * R)) * eps *
        (nearPolyA z d * Real.cos (z * d) + nearPolyB z d * Real.sin (z * d)) := by
  rw [omegaThirteen_of_ne_zero (mul_ne_zero hz hr)]
  have hsa : Real.sin (z * (1 + d)) =
      Real.sin z * Real.cos (z * d) + Real.cos z * Real.sin (z * d) := by
    rw [show z * (1 + d) = z + z * d by ring, Real.sin_add]
  have hca : Real.cos (z * (1 + d)) =
      Real.cos z * Real.cos (z * d) - Real.sin z * Real.sin (z * d) := by
    rw [show z * (1 + d) = z + z * d by ring, Real.cos_add]
  rw [hsa, hca, hcos, hsin]
  unfold nearPolyA nearPolyB besselSextic besselQuintic
  field_simp [hz, hR, hr]
  ring

set_option maxHeartbeats 1600000 in
lemma dualSmoothKernel_near_one_small {d : ℝ} (hd : |d| ≤ (10 : ℝ) / 100) :
    0 ≤ dualSmoothKernel (1 + d) := by
  have hd10 : |d| ≤ 1 / 10 := by linarith
  have hr_pos : 0 < 1 + d := by linarith [(abs_le.mp hd10).1]
  have hpow_pos : 0 < (1 + d) ^ 11 := pow_pos hr_pos 11
  suffices h : 0 ≤ (1 + d) ^ 11 * dualSmoothKernel (1 + d) from
    (mul_nonneg_iff_of_pos_left hpow_pos).mp h
  let z1 := firstBesselRoot
  let z2 := secondBesselRoot
  let z5 := fifthBesselRoot
  let R1 := Real.sqrt (besselRadicand z1)
  let R2 := Real.sqrt (besselRadicand z2)
  let R5 := Real.sqrt (besselRadicand z5)
  have hz1_pos : 0 < z1 := firstBesselRoot_pos
  have hz2_pos : 0 < z2 := secondBesselRoot_pos
  have hz5_pos : 0 < z5 := fifthBesselRoot_pos
  have hR1_pos : 0 < R1 := Real.sqrt_pos.mpr (besselRadicand_pos z1)
  have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (besselRadicand_pos z2)
  have hR5_pos : 0 < R5 := Real.sqrt_pos.mpr (besselRadicand_pos z5)
  have homega1 := nearPoly_trig_identity (z := z1) (d := d) (R := R1) (eps := -1)
    hz1_pos.ne' hR1_pos.ne' hr_pos.ne'
    (by simpa [z1, R1] using cos_firstBesselRoot)
    (by simpa [z1, R1] using sin_firstBesselRoot)
  have homega2 := nearPoly_trig_identity (z := z2) (d := d) (R := R2) (eps := 1)
    hz2_pos.ne' hR2_pos.ne' hr_pos.ne'
    (by simpa [z2, R2] using cos_secondBesselRoot)
    (by simpa [z2, R2] using sin_secondBesselRoot)
  have homega5 := nearPoly_trig_identity (z := z5) (d := d) (R := R5) (eps := -1)
    hz5_pos.ne' hR5_pos.ne' hr_pos.ne'
    (by simpa [z5, R5] using cos_fifthBesselRoot)
    (by simpa [z5, R5] using sin_fifthBesselRoot)
  have hc1_eq : wFirstAtom * (10395 / (z1 ^ 11 * R1)) * (-1) * z1 ^ 11 =
      wFirstAtom * omegaThirteen z1 := by
    dsimp [z1, R1]; rw [omegaThirteen_firstBesselRoot]
    have h1 : firstBesselRoot ≠ 0 := firstBesselRoot_pos.ne'
    have h2 : Real.sqrt (besselRadicand firstBesselRoot) ≠ 0 :=
      (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
    field_simp [h1, h2]
  have hc2_eq : wSecondAtom * (10395 / (z2 ^ 11 * R2)) * 1 * z2 ^ 11 =
      wSecondAtom * omegaThirteen z2 := by
    dsimp [z2, R2]; rw [omegaThirteen_secondBesselRoot]
    have h1 : secondBesselRoot ≠ 0 := secondBesselRoot_pos.ne'
    have h2 : Real.sqrt (besselRadicand secondBesselRoot) ≠ 0 :=
      (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
    field_simp [h1, h2]
  have hc5_eq : wFifthAtom * (10395 / (z5 ^ 11 * R5)) * (-1) * z5 ^ 11 =
      wFifthAtom * omegaThirteen z5 := by
    dsimp [z5, R5]; rw [omegaThirteen_fifthBesselRoot]
    have h1 : fifthBesselRoot ≠ 0 := fifthBesselRoot_pos.ne'
    have h2 : Real.sqrt (besselRadicand fifthBesselRoot) ≠ 0 :=
      (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
    field_simp [h1, h2]
  have hsum0 : wZeroAtom + wFirstAtom * omegaThirteen z1 +
      wSecondAtom * omegaThirteen z2 + wFifthAtom * omegaThirteen z5 = 0 := by
    simpa [dualSmoothKernel, mul_one, z1, z2, z5] using dualSmoothKernel_one
  have hsum2 : wFirstAtom * z1 ^ 2 * omegaThirteen z1 +
      wSecondAtom * z2 ^ 2 * omegaThirteen z2 +
      wFifthAtom * z5 ^ 2 * omegaThirteen z5 = 0 := wSum_sq_omegaThirteen
  have hsum4 : wFirstAtom * z1 ^ 4 * omegaThirteen z1 +
      wSecondAtom * z2 ^ 4 * omegaThirteen z2 +
      wFifthAtom * z5 ^ 4 * omegaThirteen z5 = 0 := wSum_powFour_omegaThirteen
  let K6 : ℝ := besselDualOpt * z1 ^ 2 * z2 ^ 2 * z5 ^ 2
  let K8 : ℝ := K6 * (z1 ^ 2 + z2 ^ 2 + z5 ^ 2)
  have hsum6 : wFirstAtom * z1 ^ 6 * omegaThirteen z1 +
      wSecondAtom * z2 ^ 6 * omegaThirteen z2 +
      wFifthAtom * z5 ^ 6 * omegaThirteen z5 = -K6 := by
    simpa [K6, z1, z2, z5] using wSum_powSix_omegaThirteen
  have hsum8 : wFirstAtom * z1 ^ 8 * omegaThirteen z1 +
      wSecondAtom * z2 ^ 8 * omegaThirteen z2 +
      wFifthAtom * z5 ^ 8 * omegaThirteen z5 = -K8 := by
    simpa [K8, K6, z1, z2, z5] using wSum_powEight_omegaThirteen
  have hcancel :
      wZeroAtom * (1 + 11 * d + 55 * d ^ 2 + 165 * d ^ 3 + 330 * d ^ 4 + 462 * d ^ 5) +
      wFirstAtom * omegaThirteen z1 * nearCancelPoly z1 d +
      wSecondAtom * omegaThirteen z2 * nearCancelPoly z2 d +
      wFifthAtom * omegaThirteen z5 * nearCancelPoly z5 d = 0 := by
    unfold nearCancelPoly
    linear_combination
      (1 + 11 * d + 55 * d ^ 2 + 165 * d ^ 3 + 330 * d ^ 4 + 462 * d ^ 5) * hsum0 -
      (d ^ 2 / 2 + 7 * d ^ 3 / 2 + 25 * d ^ 4 / 2 + 57 * d ^ 5 / 2) * hsum2 +
      (d ^ 4 / 24 + 31 * d ^ 5 / 120) * hsum4
  have htail_comb :
      wZeroAtom * (462 + 330 * d + 165 * d ^ 2 + 55 * d ^ 3 + 11 * d ^ 4 + d ^ 5) +
      wFirstAtom * omegaThirteen z1 * nearTailPoly z1 d +
      wSecondAtom * omegaThirteen z2 * nearTailPoly z2 d +
      wFifthAtom * omegaThirteen z5 * nearTailPoly z5 d =
      (K6 / 720) +
        (41 * K6 / 5040) * d +
        (23 * K6 / 1008 - K8 / 40320) * d ^ 2 +
        (121 * K6 / 3024 - 17 * K8 / 120960) * d ^ 3 +
        (73 * K6 / 1512 - K8 / 2688) * d ^ 4 +
        ((315 / 128) * wZeroAtom + 641 * K6 / 15120 - K8 / 1728) * d ^ 5 +
        (41 * K6 / 1440 - 13 * K8 / 24192) * d ^ 6 +
        (K6 / 72 - 11 * K8 / 40320) * d ^ 7 +
        (K6 / 288 - K8 / 17280) * d ^ 8 := by
    unfold nearTailPoly
    linear_combination
      (462 + 330 * d + 165 * d ^ 2 + 55 * d ^ 3 + 11 * d ^ 4 - (187 / 128) * d ^ 5) * hsum0 +
      (-45 - 51 * d - 42 * d ^ 2 - 25 * d ^ 3 - (21 / 2) * d ^ 4 -
        (205 / 64) * d ^ 5 - (99 / 128) * d ^ 6 + (11 / 64) * d ^ 7) * hsum2 +
      ((19 / 24) + (37 / 24) * d + (25 / 12) * d ^ 2 + (73 / 36) * d ^ 3 +
        (259 / 180) * d ^ 4 + (209 / 288) * d ^ 5 + (91 / 384) * d ^ 6 +
        (25 / 384) * d ^ 7 + (11 / 384) * d ^ 8) * hsum4 +
      (-(1 / 720) - (41 / 5040) * d - (23 / 1008) * d ^ 2 - (121 / 3024) * d ^ 3 -
        (73 / 1512) * d ^ 4 - (641 / 15120) * d ^ 5 - (41 / 1440) * d ^ 6 -
        (1 / 72) * d ^ 7 - (1 / 288) * d ^ 8) * hsum6 +
      ((1 / 40320) * d ^ 2 + (17 / 120960) * d ^ 3 + (1 / 2688) * d ^ 4 +
        (1 / 1728) * d ^ 5 + (13 / 24192) * d ^ 6 + (11 / 40320) * d ^ 7 +
        (1 / 17280) * d ^ 8) * hsum8
  have hmain_eq :
      (1 + d) ^ 11 * dualSmoothKernel (1 + d) =
      d ^ 6 * (wZeroAtom * (462 + 330 * d + 165 * d ^ 2 + 55 * d ^ 3 + 11 * d ^ 4 + d ^ 5) +
        wFirstAtom * omegaThirteen z1 * nearTailPoly z1 d +
        wSecondAtom * omegaThirteen z2 * nearTailPoly z2 d +
        wFifthAtom * omegaThirteen z5 * nearTailPoly z5 d) +
      wFirstAtom * (10395 / (z1 ^ 11 * R1)) * (-1) *
        (nearPolyA z1 d * (Real.cos (z1 * d) - cosDegEight (z1 * d)) +
         nearPolyB z1 d * (Real.sin (z1 * d) - sinDegNine (z1 * d))) +
      wSecondAtom * (10395 / (z2 ^ 11 * R2)) * 1 *
        (nearPolyA z2 d * (Real.cos (z2 * d) - cosDegEight (z2 * d)) +
         nearPolyB z2 d * (Real.sin (z2 * d) - sinDegNine (z2 * d))) +
      wFifthAtom * (10395 / (z5 ^ 11 * R5)) * (-1) *
        (nearPolyA z5 d * (Real.cos (z5 * d) - cosDegEight (z5 * d)) +
         nearPolyB z5 d * (Real.sin (z5 * d) - sinDegNine (z5 * d))) := by
    unfold dualSmoothKernel
    have hm1 : (1 + d) ^ 11 * (wFirstAtom * omegaThirteen (z1 * (1 + d))) =
        wFirstAtom * ((1 + d) ^ 11 * omegaThirteen (z1 * (1 + d))) := by ring
    have hm2 : (1 + d) ^ 11 * (wSecondAtom * omegaThirteen (z2 * (1 + d))) =
        wSecondAtom * ((1 + d) ^ 11 * omegaThirteen (z2 * (1 + d))) := by ring
    have hm5 : (1 + d) ^ 11 * (wFifthAtom * omegaThirteen (z5 * (1 + d))) =
        wFifthAtom * ((1 + d) ^ 11 * omegaThirteen (z5 * (1 + d))) := by ring
    rw [mul_add, mul_add, mul_add]
    dsimp [z1, z2, z5] at hm1 hm2 hm5 homega1 homega2 homega5 hc1_eq hc2_eq hc5_eq hcancel ⊢
    rw [hm1, hm2, hm5, homega1, homega2, homega5]
    have hsplit : ∀ z : ℝ,
        nearPolyA z d * Real.cos (z * d) + nearPolyB z d * Real.sin (z * d) =
        (nearPolyA z d * cosDegEight (z * d) + nearPolyB z d * sinDegNine (z * d)) +
        (nearPolyA z d * (Real.cos (z * d) - cosDegEight (z * d)) +
         nearPolyB z d * (Real.sin (z * d) - sinDegNine (z * d))) := fun _ => by ring
    rw [hsplit firstBesselRoot, hsplit secondBesselRoot, hsplit fifthBesselRoot,
        nearPoly_taylor_identity firstBesselRoot d,
        nearPoly_taylor_identity secondBesselRoot d,
        nearPoly_taylor_identity fifthBesselRoot d]
    have hpow11 : (1 + d) ^ 11 =
        (1 + 11 * d + 55 * d ^ 2 + 165 * d ^ 3 + 330 * d ^ 4 + 462 * d ^ 5) +
        d ^ 6 * (462 + 330 * d + 165 * d ^ 2 + 55 * d ^ 3 + 11 * d ^ 4 + d ^ 5) := by ring
    linear_combination
      wZeroAtom * hpow11 + hcancel +
      (nearCancelPoly firstBesselRoot d + d ^ 6 * nearTailPoly firstBesselRoot d) * hc1_eq +
      (nearCancelPoly secondBesselRoot d + d ^ 6 * nearTailPoly secondBesselRoot d) * hc2_eq +
      (nearCancelPoly fifthBesselRoot d + d ^ 6 * nearTailPoly fifthBesselRoot d) * hc5_eq
  rw [hmain_eq, htail_comb]
  -- Bound K6 in (23387/10, 23388/10) and K8 in (2107295, 2107296)
  have hK6_bounds : (23387 : ℝ) / 10 < K6 ∧ K6 < (23388 : ℝ) / 10 := by
    have hInf := wInfAtom_bounds
    have hK6_eq : K6 = 10395 * wInfAtom := by
      dsimp [K6, z1, z2, z5]; unfold wInfAtom; ring
    rw [hK6_eq]
    exact ⟨by linarith [hInf.1], by linarith [hInf.2]⟩
  have hK8_bounds : (2107295 : ℝ) < K8 ∧ K8 < (2107296 : ℝ) := by
    dsimp [K8]
    have hz1_lo := firstBesselRoot_gt; have hz1_hi := firstBesselRoot_lt
    have hz2_lo := secondBesselRoot_gt; have hz2_hi := secondBesselRoot_lt
    have hz5_lo := fifthBesselRoot_gt; have hz5_hi := fifthBesselRoot_lt
    have hs_lo : (105128354080 / 10 ^ 10 : ℝ) ^ 2 + (142073924588 / 10 ^ 10 : ℝ) ^ 2 +
        (242627680423 / 10 ^ 10 : ℝ) ^ 2 < z1 ^ 2 + z2 ^ 2 + z5 ^ 2 := by
      dsimp [z1, z2, z5]; nlinarith only [hz1_lo, hz2_lo, hz5_lo]
    have hs_hi : z1 ^ 2 + z2 ^ 2 + z5 ^ 2 <
        (105128354081 / 10 ^ 10 : ℝ) ^ 2 + (142073924589 / 10 ^ 10 : ℝ) ^ 2 +
        (242627680424 / 10 ^ 10 : ℝ) ^ 2 := by
      dsimp [z1, z2, z5]; nlinarith only [hz1_hi, hz2_hi, hz5_hi, firstBesselRoot_pos, secondBesselRoot_pos, fifthBesselRoot_pos]
    have hInf := wInfAtom_bounds
    have hK6_eq : K6 = 10395 * wInfAtom := by
      dsimp [K6, z1, z2, z5]; unfold wInfAtom; ring
    have hK6_lo : (10395 : ℝ) * (22498383 / 10 ^ 8) < K6 := by linarith [hInf.1]
    have hK6_hi : K6 < (10395 : ℝ) * (22498384 / 10 ^ 8) := by linarith [hInf.2]
    have hm_lo := mul_lt_mul'' hK6_lo hs_lo (by norm_num) (by norm_num)
    have hm_hi := mul_lt_mul'' hK6_hi hs_hi (by linarith) (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hw0_bounds : 0 < wZeroAtom ∧ wZeroAtom < 1 / 1000 :=
    ⟨wZeroAtom_pos, lt_trans besselDualOpt_lt (by norm_num)⟩
  have hpoly_lb : d ^ 6 ≤ d ^ 6 *
      ((K6 / 720) +
        (41 * K6 / 5040) * d +
        (23 * K6 / 1008 - K8 / 40320) * d ^ 2 +
        (121 * K6 / 3024 - 17 * K8 / 120960) * d ^ 3 +
        (73 * K6 / 1512 - K8 / 2688) * d ^ 4 +
        ((315 / 128) * wZeroAtom + 641 * K6 / 15120 - K8 / 1728) * d ^ 5 +
        (41 * K6 / 1440 - 13 * K8 / 24192) * d ^ 6 +
        (K6 / 72 - 11 * K8 / 40320) * d ^ 7 +
        (K6 / 288 - K8 / 17280) * d ^ 8) := by
    have hd6_nn : 0 ≤ d ^ 6 := by positivity
    nth_rw 1 [← mul_one (d ^ 6)]
    refine mul_le_mul_of_nonneg_left ?_ hd6_nn
    generalize K6 = k6 at hK6_bounds ⊢
    generalize K8 = k8 at hK8_bounds ⊢
    generalize wZeroAtom = w0 at hw0_bounds ⊢
    have hd_b := abs_le.mp hd10
    have hd2_le : d ^ 2 ≤ 1 / 100 := by nlinarith only [hd_b.1, hd_b.2]
    have hd3_b : -(1 / 1000 : ℝ) ≤ d ^ 3 ∧ d ^ 3 ≤ 1 / 1000 := by
      have := abs_le.mp ((abs_pow d 3).le.trans (pow_le_pow_left₀ (abs_nonneg d) hd10 3))
      norm_num at this; exact this
    have hd4_b : 0 ≤ d ^ 4 ∧ d ^ 4 ≤ 1 / 10000 :=
      ⟨by positivity, by have := pow_le_pow_left₀ (by positivity) hd2_le 2; ring_nf at this ⊢; exact this⟩
    have hd5_b : -(1 / 100000 : ℝ) ≤ d ^ 5 ∧ d ^ 5 ≤ 1 / 100000 := by
      have := abs_le.mp ((abs_pow d 5).le.trans (pow_le_pow_left₀ (abs_nonneg d) hd10 5))
      norm_num at this; exact this
    have hd6_b : 0 ≤ d ^ 6 ∧ d ^ 6 ≤ 1 / 1000000 :=
      ⟨hd6_nn, by have := pow_le_pow_left₀ (by positivity) hd2_le 3; ring_nf at this ⊢; exact this⟩
    have hd7_b : -(1 / 10000000 : ℝ) ≤ d ^ 7 ∧ d ^ 7 ≤ 1 / 10000000 := by
      have := abs_le.mp ((abs_pow d 7).le.trans (pow_le_pow_left₀ (abs_nonneg d) hd10 7))
      norm_num at this; exact this
    have hd8_b : 0 ≤ d ^ 8 ∧ d ^ 8 ≤ 1 / 100000000 :=
      ⟨by positivity, by have := pow_le_pow_left₀ (by positivity) hd2_le 4; ring_nf at this ⊢; exact this⟩
    have t1 : -(191 : ℝ) / 100 ≤ (41 * k6 / 5040) * d := by
      nlinarith only [hK6_bounds.1, hK6_bounds.2, hd_b.1, hd_b.2]
    have t2 : 0 ≤ (23 * k6 / 1008 - k8 / 40320) * d ^ 2 :=
      mul_nonneg (by linarith only [hK6_bounds.1, hK8_bounds.2]) (sq_nonneg d)
    have t3 : -(203 : ℝ) / 1000 ≤ (121 * k6 / 3024 - 17 * k8 / 120960) * d ^ 3 := by
      nlinarith only [hK6_bounds.1, hK6_bounds.2, hK8_bounds.1, hK8_bounds.2, hd3_b.1, hd3_b.2]
    have t4 : -(672 : ℝ) / 10000 ≤ (73 * k6 / 1512 - k8 / 2688) * d ^ 4 := by
      nlinarith only [hK6_bounds.1, hK6_bounds.2, hK8_bounds.1, hK8_bounds.2, hd4_b.1, hd4_b.2]
    have t5 : -(1121 : ℝ) / 100000 ≤
        ((315 / 128) * w0 + 641 * k6 / 15120 - k8 / 1728) * d ^ 5 := by
      nlinarith only [hw0_bounds.1, hw0_bounds.2, hK6_bounds.1, hK6_bounds.2, hK8_bounds.1, hK8_bounds.2, hd5_b.1, hd5_b.2]
    have t6 : -(1066 : ℝ) / 1000000 ≤ (41 * k6 / 1440 - 13 * k8 / 24192) * d ^ 6 := by
      nlinarith only [hK6_bounds.1, hK6_bounds.2, hK8_bounds.1, hK8_bounds.2, hd6_b.1, hd6_b.2]
    have t7 : -(543 : ℝ) / 10000000 ≤ (k6 / 72 - 11 * k8 / 40320) * d ^ 7 := by
      nlinarith only [hK6_bounds.1, hK6_bounds.2, hK8_bounds.1, hK8_bounds.2, hd7_b.1, hd7_b.2]
    have t8 : -(114 : ℝ) / 100000000 ≤ (k6 / 288 - k8 / 17280) * d ^ 8 := by
      nlinarith only [hK6_bounds.1, hK6_bounds.2, hK8_bounds.1, hK8_bounds.2, hd8_b.1, hd8_b.2]
    linarith only [hK6_bounds.1, t1, t2, t3, t4, t5, t6, t7, t8]
  have hr1 := nearPoly_rem_le (w := wFirstAtom) (wh := 707 / 10000)
    (z := z1) (zl := 105 / 10) (zh := 106 / 10) (R := R1) (Rl := 1515000) (eps := -1) (d := d)
    (M := 1 / 100) wFirstAtom_pos.le (by linarith [wFirstAtom_bounds.2])
    (by norm_num) (by dsimp [z1]; linarith [firstBesselRoot_gt])
    (by dsimp [z1]; linarith [firstBesselRoot_lt])
    (by norm_num) (by dsimp [R1, z1]; linarith [sqrt_besselRadicand_first_bounds.1])
    (by norm_num) hd10 (by unfold nearPolyAMaj nearPolyBMaj; norm_num)
  have hr2 := nearPoly_rem_le (w := wSecondAtom) (wh := 2749 / 10000)
    (z := z2) (zl := 142 / 10) (zh := 143 / 10) (R := R2) (Rl := 8711000) (eps := 1) (d := d)
    (M := 2 / 100) wSecondAtom_pos.le (by linarith [wSecondAtom_bounds.2])
    (by norm_num) (by dsimp [z2]; linarith [secondBesselRoot_gt])
    (by dsimp [z2]; linarith [secondBesselRoot_lt])
    (by norm_num) (by dsimp [R2, z2]; linarith [sqrt_besselRadicand_second_bounds.1])
    (by norm_num) hd10 (by unfold nearPolyAMaj nearPolyBMaj; norm_num)
  have hr5 := nearPoly_rem_le (w := wFifthAtom) (wh := 4294 / 10000)
    (z := z5) (zl := 242 / 10) (zh := 243 / 10) (R := R5) (Rl := 207800000) (eps := -1) (d := d)
    (M := 10 / 100) wFifthAtom_pos.le (by linarith [wFifthAtom_bounds.2])
    (by norm_num) (by dsimp [z5]; linarith [fifthBesselRoot_gt])
    (by dsimp [z5]; linarith [fifthBesselRoot_lt])
    (by norm_num) (by dsimp [R5, z5]; linarith [sqrt_besselRadicand_fifth_bounds.1])
    (by norm_num) hd10 (by unfold nearPolyAMaj nearPolyBMaj; norm_num)
  have ha1 := neg_abs_le (wFirstAtom * (10395 / (z1 ^ 11 * R1)) * (-1) *
    (nearPolyA z1 d * (Real.cos (z1 * d) - cosDegEight (z1 * d)) +
     nearPolyB z1 d * (Real.sin (z1 * d) - sinDegNine (z1 * d))))
  have ha2 := neg_abs_le (wSecondAtom * (10395 / (z2 ^ 11 * R2)) * 1 *
    (nearPolyA z2 d * (Real.cos (z2 * d) - cosDegEight (z2 * d)) +
     nearPolyB z2 d * (Real.sin (z2 * d) - sinDegNine (z2 * d))))
  have ha5 := neg_abs_le (wFifthAtom * (10395 / (z5 ^ 11 * R5)) * (-1) *
    (nearPolyA z5 d * (Real.cos (z5 * d) - cosDegEight (z5 * d)) +
     nearPolyB z5 d * (Real.sin (z5 * d) - sinDegNine (z5 * d))))
  have hd6_nn : 0 ≤ d ^ 6 := by positivity
  linarith only [hpoly_lb, hr1, hr2, hr5, ha1, ha2, ha5, hd6_nn]

/-! ### Fixed-Point `10¹⁸`-Scaled Integer Interval Arithmetic (`decide +kernel`) -/


end

end TruthMines.UnitDistanceDensityThirteenDim
