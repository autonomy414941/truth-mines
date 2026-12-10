import Mathlib.Topology.Instances.Real.Lemmas
import TruthMines.Frontier
import TruthMines.QueensCompletionThreshold.AsymptoticUpperBound

/-!
# Named Questions and Frontier for the `n`-Queens Completion Threshold `qc(n)`

The **`n`-queens completion problem** (introduced by Franz Nauck in 1850 and proved NP-complete by
Gent, Jefferson, and Nightingale, *J. Artif. Intell. Res.* 59:815–848, 2017) asks whether a given
partial configuration of mutually non-attacking queens on an `n × n` chessboard can be extended to
a full `n`-queens configuration.

Glock, Munhá Correia, Sudakov, and Vukadinović (2022) introduced the **`n`-queens completion
threshold** `qc(n)` (`queensCompletionThreshold n`)—the largest integer `k < n` such that every
partial `n`-queens configuration of size at most `k` is completable—and proved that
`n / 60 ≤ qc(n) ≤ 0.241 n` asymptotically. Hugo Møller Nielsen (`arXiv:2606.24400v1`, June 2026)
improved the asymptotic upper bound to `qc(n) < 0.216 n` (`54 / 250 · n`) via a piecewise-linear
W-wave / tent line weighting around Glock et al.'s central `2`-segment knight `m`-queens block
(whose normalized `L∞` moment is `κ = 2 / 3`).

This module registers:
* our settled asymptotic upper bound `qc(n) < (53 / 250) n = 0.212 n` (proved unconditionally for
  all `n ≥ 2500000` via Pólya blowups `T₁₃ ⊗ S_{6q+1}` achieving `κ = 320 / 507`),
* our settled universal `5 / 8` `L∞`-moment barrier `5 m² ≤ 8 · queensLinfMoment m Q + 5` for all
  full `m`-queens configurations `Q`,
* our settled Pólya modular-knight product theorem for queens configurations, and
* two open frontier questions: breaking the `qc(n) < (1 / 5) n = 0.20 n` barrier beyond central-box
  line weightings, and establishing the existence of the asymptotic limit `lim_{n → ∞} qc(n) / n`.
-/

set_option autoImplicit false

namespace TruthMines.QueensCompletionThreshold

/-! ## Settled questions -/

/-- **Sub-`0.212 n` Asymptotic Upper Bound on the `n`-Queens Completion Threshold**:
For all sufficiently large `n`, `(queensCompletionThreshold n : ℝ) < (53 / 250 : ℝ) * n`
(`qc(n) < 0.212 n`), strictly improving Hugo Møller Nielsen's June 2026 bound `qc(n) < 0.216 n`
(`arXiv:2606.24400v1`, Theorem 2) and Glock, Munhá Correia, Sudakov, and Vukadinović's bound
`qc(n) ≤ 0.241 n` (2022). -/
@[open_question, search_keys "n-queens completion threshold" "queens completion threshold" "qc(n)" "arXiv:2606.24400" "Hugo Moller Nielsen"]
def QueensCompletionThresholdSubPointTwoOneTwo : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (queensCompletionThreshold n : ℝ) < (53 / 250 : ℝ) * (n : ℝ)

/-- Proof of `QueensCompletionThresholdSubPointTwoOneTwo`. -/
theorem queensCompletionThresholdSubPointTwoOneTwo_proved :
    QueensCompletionThresholdSubPointTwoOneTwo :=
  eventually_queensCompletionThreshold_lt_fiftyThree_over_twoHundredFifty

/-- **Universal Five-Eighths `L∞`-Moment Barrier for Full `m`-Queens Configurations**:
Every full `m`-queens configuration `Q` on `{0, ..., m - 1}²` satisfies
`5 * m² ≤ 8 * queensLinfMoment m Q + 5`, showing that the normalized `L∞` moment `κ(Q)` of any
central `m`-queens block satisfies `liminf κ(Q) ≥ 5 / 8 = 0.625` (establishing the theoretical
floor `(3 - √3) / 6 ≈ 0.211325` of the central-box tent/W-wave weighting method). -/
@[open_question, search_keys "queens L-infinity moment" "central queens block moment" "n-queens line weighting barrier" "five eighths queens bound"]
def CentralQueensLinfMomentFiveEighthsBarrier : Prop :=
  ∀ (m : ℕ) (Q : Finset (ℕ × ℕ)), IsFullQueensConfig m Q →
    5 * (m : ℤ) ^ 2 ≤ 8 * queensLinfMoment m Q + 5

/-- Proof of `CentralQueensLinfMomentFiveEighthsBarrier`. -/
theorem centralQueensLinfMomentFiveEighthsBarrier_proved :
    CentralQueensLinfMomentFiveEighthsBarrier :=
  fun _ _ hQ => five_eighths_linf_moment_lower_bound hQ

/-- **Pólya Modular-Knight Product for Full Queens Configurations**:
For every full `L`-queens configuration `T` and every `q : ℕ` (`k = 6 * q + 1`), replacing each
queen `(A, B) ∈ T` by the modular knight block `{(A*k + r, B*k + (2*r) % k) : 0 ≤ r < k}` produces
a full `(L * k)`-queens configuration. -/
@[open_question, search_keys "Polya product n-queens" "compound n-queens construction" "modular knight queens blowup" "lexicographic product queens"]
def PolyaModularKnightQueensProduct : Prop :=
  ∀ (L : ℕ) (T : Finset (ℕ × ℕ)), IsFullQueensConfig L T → ∀ q : ℕ,
    IsFullQueensConfig (L * (6 * q + 1)) (polyaProductQueens (6 * q + 1) T)

/-- Proof of `PolyaModularKnightQueensProduct`. -/
theorem polyaModularKnightQueensProduct_proved :
    PolyaModularKnightQueensProduct :=
  fun _ _ hT q => isFullQueensConfig_polyaProduct hT q

/-! ## Open next questions in the vein -/

/-- **Sub-`0.20 n` (`1 / 5`) Upper Bound on the `n`-Queens Completion Threshold**:
Does `queensCompletionThreshold n < (1 / 5) * n` hold for all sufficiently large `n`?
Because `CentralQueensLinfMomentFiveEighthsBarrier` proves `κ(Q) ≥ 5 / 8 - o(1)` (and by LP
duality every central-box `m`-queens configuration of size `m ≤ 0.2113 n` admits a fractional
`n`-queens completion), crossing below `(3 - √3) / 6 · n ≈ 0.211325 n`—and in particular reaching
`0.20 n`—requires either non-central partial configurations without fractional completions or
integrality obstructions beyond fractional line-covering duality. -/
@[open_question, search_keys "n-queens completion threshold 0.20" "queens completion fractional barrier" "qc(n) upper bound" "Glock Munha Correia Sudakov"]
def QueensCompletionThresholdSubOneFifth : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (queensCompletionThreshold n : ℝ) < (1 / 5 : ℝ) * (n : ℝ)

/-- **Existence of the Asymptotic `n`-Queens Completion Ratio `lim_{n → ∞} qc(n) / n`**:
Does the normalized `n`-queens completion threshold `qc(n) / n` converge to a limit
`c ∈ [1 / 60, 53 / 250]` as `n → ∞`? -/
@[open_question, search_keys "n-queens completion threshold limit" "asymptotic queens completion constant" "lim qc(n)/n" "Glock Sudakov n-queens completion"]
def QueensCompletionThresholdAsymptoticLimitExists : Prop :=
  ∃ c : ℝ, Filter.Tendsto
    (fun n : ℕ => (queensCompletionThreshold n : ℝ) / (n : ℝ))
    Filter.atTop (nhds c)

end TruthMines.QueensCompletionThreshold
