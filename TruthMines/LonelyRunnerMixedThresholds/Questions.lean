import TruthMines.LonelyRunnerMixedThresholds.NonFiniteDetermination
import TruthMines.LonelyRunnerMixedThresholds.BoundaryConvexHull
import TruthMines.LonelyRunnerMixedThresholds.NonConvexStaircase
import TruthMines.LonelyRunnerMixedThresholds.ShiftedNonConvex

set_option autoImplicit false

/-!
# Mixed Loneliness Parameter Spaces: Settled Questions and Open Frontier

Kernel-checked resolutions of Questions 2, 3 (`k = 3`), 4, and 5 from Alathea Jensen, *Mixed
thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 27, 2026), Section 5,
pp. 20–21, together with open frontier questions on unshifted and shifted mixed loneliness
parameter spaces.
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open MeasureTheory Set

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 2, p. 20)** —
For every `k ≥ 3`, `mixedLonelinessParamSpace k` is non-convex and is not equal to any finite union
of convex subsets of `ℝ^k`. -/
def MixedLonelinessNonConvexAndNoFiniteConvexUnion : Prop :=
  (∀ k : ℕ, 3 ≤ k → ¬ Convex ℝ (mixedLonelinessParamSpace k)) ∧
  (∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Set (Fin k → ℝ)),
    (∀ C ∈ F, Convex ℝ C) → mixedLonelinessParamSpace k ≠ ⋃ C ∈ F, C)

theorem mixedLonelinessNonConvexAndNoFiniteConvexUnion_proved :
    MixedLonelinessNonConvexAndNoFiniteConvexUnion :=
  ⟨fun _ hk ↦ mlps_not_convex hk,
   fun _ hk F hconv ↦ mlps_not_finite_union_of_convex hk F hconv⟩

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 3 at `k = 3`, p. 20)** —
In dimension `k = 3`, the classical Lonely Runner threshold vector `c₃ = (1/4, 1/4, 1/4)` lies in
the convex hull of three pairwise distinct boundary points `b₁, b₂, b₃ ∈ MLPS_3 \ {c₃}` (lying on
both `IsCoordUpperBoundary` and `frontier (mixedLonelinessParamSpace 3)`). -/
def ClassicalLrcThreeInConvexHullOfOtherBoundary : Prop :=
  let c3 : Fin 3 → ℝ := fun _ => 1 / 4
  ∃ b1 b2 b3 : Fin 3 → ℝ,
    b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
    b1 ≠ c3 ∧ b2 ≠ c3 ∧ b3 ≠ c3 ∧
    IsCoordUpperBoundary b1 ∧ IsCoordUpperBoundary b2 ∧ IsCoordUpperBoundary b3 ∧
    b1 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    b2 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    b3 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    (1 / 3 : ℝ) • b1 + (1 / 3 : ℝ) • b2 + (1 / 3 : ℝ) • b3 = c3 ∧
    c3 ∈ convexHull ℝ ({b1, b2, b3} : Set (Fin 3 → ℝ))

theorem classicalLrcThreeInConvexHullOfOtherBoundary_proved :
    ClassicalLrcThreeInConvexHullOfOtherBoundary :=
  classical_lrc_three_in_convexHull_other_boundary

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 4, p. 21)** —
For every `k ≥ 3` and every finite collection `F` of ordered `k`-tuples of speeds, `MLPS_k` is not
cut out by `F`: there exists `d ∈ (0, 1/2]^k \ MLPS_k` satisfying mixed loneliness on every
distinct-speed tuple `s ∈ F` (note that closing under coordinate permutations subsumes any finite
collection of unordered `k`-element speed sets). -/
def MixedLonelinessNotFinitelyDetermined : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Fin k → ℕ),
    ∃ d : Fin k → ℝ, IsValidThresholdVec d ∧
      (∀ s ∈ F, IsDistinctPosSpeeds s →
        ∃ t : ℝ, ∀ i : Fin k, d i ≤ TruthMines.LonelyRunnerSpectralGap.distInt ((s i : ℝ) * t)) ∧
      d ∉ mixedLonelinessParamSpace k

theorem mixedLonelinessNotFinitelyDetermined_proved :
    MixedLonelinessNotFinitelyDetermined :=
  fun _ hk F ↦ mlps_not_finitely_determined hk F

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 5 — Zonotope Equivalence & `k = 2`
Invariance, p. 21)** —
Every primitive `(n + 1)`-tuple of speeds admits a unimodular integer kernel projection `U`, for
which shifted mixed loneliness on `s` at `d ∈ (0, 1/2]^{n+1}` is equivalent to the mixed Lonely
Runner `n`-zonotope `Z(U, d)` covering `ℝ^n / ℤ^n`; moreover, at `k = 2` arbitrary initial runner
positions leave the mixed parameter space unchanged (`SMLPS_2 = MLPS_2`). -/
def ShiftedMixedZonotopeCharacterizationAndTwoDimInvariance : Prop :=
  (∀ (n : ℕ) (s : Fin (n + 1) → ℕ),
    (Finset.univ : Finset (Fin (n + 1))).gcd s = 1 →
    ∃ U : Matrix (Fin n) (Fin (n + 1)) ℤ, IsUnimodularKernelProj U s) ∧
  (∀ (n : ℕ) (d : Fin (n + 1) → ℝ) (s : Fin (n + 1) → ℕ)
    (U : Matrix (Fin n) (Fin (n + 1)) ℤ),
    IsValidThresholdVec d → IsUnimodularKernelProj U s →
    (HoldsShiftedMixedLRCOn d s ↔ mixedZonotopeCoversTorus U d)) ∧
  shiftedMixedLonelinessParamSpace 2 = mixedLonelinessParamSpace 2

theorem shiftedMixedZonotopeCharacterizationAndTwoDimInvariance_proved :
    ShiftedMixedZonotopeCharacterizationAndTwoDimInvariance :=
  ⟨fun _ _ hprim ↦ exists_unimodularKernelProj_of_gcd_eq_one hprim,
   fun _ _ _ _ hd hU ↦ holdsShiftedMixedLRCOn_iff_mixedZonotope_covers_torus hd hU,
   smlps_two_eq_mlps_two⟩

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 5 vs. Question 3 at `k = 3`,
pp. 20–21)** —
Under arbitrary initial runner positions in dimension `k = 3`, the classical 4-runner Lonely Runner
threshold vector `c₃ = (1/4, 1/4, 1/4)` belongs to `SMLPS_3`, lies on both
`IsShiftedCoordUpperBoundary` and `frontier (SMLPS_3)`, uniquely maximizes `d₀ + d₁ + d₂ ≤ 3/4`
over `SMLPS_3`, and — reversing the unshifted Question 3 phenomenon — does **not** lie in
`convexHull ℝ (SMLPS_3 \ {c₃})`. -/
def ShiftedClassicalLrcThreeUniqueSumMaximizerAndNotInConvexHull : Prop :=
  let c3 : Fin 3 → ℝ := fun _ => 1 / 4
  c3 ∈ shiftedMixedLonelinessParamSpace 3 ∧
  IsShiftedCoordUpperBoundary c3 ∧
  c3 ∈ frontier (shiftedMixedLonelinessParamSpace 3) ∧
  (∀ d ∈ shiftedMixedLonelinessParamSpace 3, d 0 + d 1 + d 2 ≤ 3 / 4) ∧
  (∀ d ∈ shiftedMixedLonelinessParamSpace 3, (d 0 + d 1 + d 2 = 3 / 4 ↔ d = c3)) ∧
  c3 ∉ convexHull ℝ (shiftedMixedLonelinessParamSpace 3 \ {c3})

theorem shiftedClassicalLrcThreeUniqueSumMaximizerAndNotInConvexHull_proved :
    ShiftedClassicalLrcThreeUniqueSumMaximizerAndNotInConvexHull :=
  ⟨classical_lrc_three_mem_smlps,
   classical_lrc_three_isShiftedCoordUpperBoundary,
   classical_lrc_three_mem_frontier_smlps,
   fun _ hd ↦ smlps_three_sum_le_three_fourths hd,
   fun _ hd ↦ smlps_three_sum_eq_iff hd,
   classical_lrc_three_not_in_convexHull_other_smlps⟩

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 5 vs. Question 2 for `k ≥ 3`,
pp. 20–21)** —
For every dimension `k ≥ 3`, allowing arbitrary initial runner positions strictly shrinks the mixed
parameter space (`SMLPS_k ⊂ MLPS_k`, in contrast to `SMLPS_2 = MLPS_2`), yet non-convexity persists
in all dimensions `k ≥ 3` (`¬ Convex ℝ SMLPS_k`). -/
def ShiftedMixedLonelinessStrictSubsetAndNonConvex : Prop :=
  (∀ k : ℕ, 3 ≤ k → shiftedMixedLonelinessParamSpace k ⊂ mixedLonelinessParamSpace k) ∧
  (∀ k : ℕ, 3 ≤ k → ¬ Convex ℝ (shiftedMixedLonelinessParamSpace k))

theorem shiftedMixedLonelinessStrictSubsetAndNonConvex_proved :
    ShiftedMixedLonelinessStrictSubsetAndNonConvex :=
  ⟨fun _ hk ↦ smlps_ssubset_mlps hk,
   fun _ hk ↦ smlps_not_convex hk⟩

/-! ### Open Frontier Questions -/

/-- **Open Frontier (Jensen `arXiv:2605.27941v1`, Section 5, Question 3 for `k ≥ 4`, p. 20)** —
Does the classical Lonely Runner threshold point `c_k = (1 / (k + 1), …, 1 / (k + 1))` lie in the
convex hull of coordinatewise upper boundary points (`IsCoordUpperBoundary`, following Jensen's
Section 5 upper-boundary notion) of `MLPS_k` distinct from `c_k` for every `k ≥ 4`? -/
def ClassicalLrcHigherDimInConvexHullOfOtherBoundary : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    let ck : Fin k → ℝ := fun _ => 1 / ((k + 1 : ℕ) : ℝ)
    ck ∈ convexHull ℝ ({b : Fin k → ℝ | IsCoordUpperBoundary b ∧ b ≠ ck})

/-- **Open Frontier (Jensen `arXiv:2605.27941v1`, Section 5, Question 4 & Question 5 for `SMLPS_3`,
p. 21)** —
Unlike unshifted `MLPS_3` (`mlps_not_finitely_determined`), is the 3-dimensional shifted mixed
loneliness parameter space `SMLPS_3` finitely determined — i.e., cut out inside `(0, 1/2]^3` by
finitely many distinct positive speed triples (for instance, the coordinate permutations of the
five primitive triples `{1, 2, 3}`, `{1, 2, 4}`, `{1, 2, 5}`, `{1, 3, 4}`, `{2, 3, 5}` of maximum
speed `≤ 5`)? -/
def ShiftedMixedLonelinessThreeFinitelyDetermined : Prop :=
  ∃ F : Finset (Fin 3 → ℕ),
    ∀ d : Fin 3 → ℝ,
      (d ∈ shiftedMixedLonelinessParamSpace 3 ↔
        IsValidThresholdVec d ∧
        ∀ s ∈ F, IsDistinctPosSpeeds s → HoldsShiftedMixedLRCOn d s)

end TruthMines.LonelyRunnerMixedThresholds
