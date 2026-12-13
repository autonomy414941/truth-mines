import TruthMines.LonelyRunnerSpectralGap.Defs

set_option autoImplicit false

/-!
# Mixed Loneliness Parameter Spaces

Core definitions and shared interval helpers for the Mixed Lonely Runner Conjecture (`MLRC(d)`),
the `k`-dimensional mixed loneliness parameter space (`MLPS_k`), and its coordinatewise upper
boundary, following Alathea Jensen, *Mixed thresholds in the Lonely Runner Conjecture*,
`arXiv:2605.27941v1` (May 2026), Section 2.1 and Section 5.
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open TruthMines.LonelyRunnerSpectralGap

/-- A threshold vector `d : Fin k → ℝ` lies in `(0, 1 / 2]^k` (strictly off all coordinate
hyperplanes `d i = 0`, matching Jensen, `arXiv:2605.27941v1`, Definitions 1–2). -/
def IsValidThresholdVec {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, 0 < d i ∧ d i ≤ 1 / 2

/-- A `k`-tuple of distinct positive integer speeds `(s_0, …, s_{k - 1})`. -/
def IsDistinctPosSpeeds {k : ℕ} (s : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, 0 < s i) ∧ Function.Injective s

/-- **Mixed Lonely Runner Conjecture predicate (`MLRC(d)`)**: for every `k`-tuple of distinct
positive integer speeds `s`, there exists a real time `t` such that `‖s_i t‖ ≥ d_i` for every `i`
(Jensen, `arXiv:2605.27941v1`, Section 2.1, Definition 1). -/
def HoldsMixedLRC {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ s : Fin k → ℕ, IsDistinctPosSpeeds s →
    ∃ t : ℝ, ∀ i : Fin k, d i ≤ distInt ((s i : ℝ) * t)

/-- **`k`-dimensional mixed loneliness parameter space (`MLPS_k`)**:
`{d ∈ (0, 1 / 2]^k : MLRC(d) holds}` (Jensen, `arXiv:2605.27941v1`, Section 2.1, Definition 2). -/
def mixedLonelinessParamSpace (k : ℕ) : Set (Fin k → ℝ) :=
  {d | IsValidThresholdVec d ∧ HoldsMixedLRC d}

/-- **Coordinatewise upper boundary of `MLPS_k`**: `d ∈ MLPS_k` and increasing any single
coordinate `d i` by any `ε > 0` leaves `MLPS_k` (Jensen, `arXiv:2605.27941v1`, Section 5, p. 20:
*"it is impossible to increase any of its coordinates without leaving the space"*). -/
def IsCoordUpperBoundary {k : ℕ} (d : Fin k → ℝ) : Prop :=
  d ∈ mixedLonelinessParamSpace k ∧
    ∀ (i : Fin k) (ε : ℝ), 0 < ε →
      Function.update d i (d i + ε) ∉ mixedLonelinessParamSpace k

/-! ### Shared interval-distance and 1D overlap helpers -/

/-- If `x ∈ [m + d, m + 1 - d]` for an integer `m`, then `d ≤ distInt x`. -/
lemma distInt_ge_of_Icc {x d : ℝ} (m : ℤ)
    (hlo : (m : ℝ) + d ≤ x) (hhi : x ≤ (m : ℝ) + 1 - d) :
    d ≤ distInt x := by
  rw [le_distInt_iff_forall_int]
  intro z
  by_cases hzm : z ≤ m
  · have hzf : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzm
    have hdiff : d ≤ x - (z : ℝ) := by linarith
    exact le_trans hdiff (le_abs_self _)
  · have hz1 : m + 1 ≤ z := by omega
    have hzf : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz1
    have hdiff : d ≤ (z : ℝ) - x := by linarith
    rw [← abs_neg, neg_sub]
    exact le_trans hdiff (le_abs_self _)

/-- Length of the 1D interval intersection `[A, B] ∩ [C, D]`. -/
def ovLen (A B C D : ℝ) : ℝ :=
  max 0 (min B D - max A C)

lemma ovLen_nonneg (A B C D : ℝ) : 0 ≤ ovLen A B C D :=
  le_max_left 0 _

end TruthMines.LonelyRunnerMixedThresholds
