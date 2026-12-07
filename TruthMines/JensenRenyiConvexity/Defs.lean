import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Jensen–Rényi entropy difference

Definitions for the classical Jensen–Rényi entropy difference of
`experiments/jensen-renyi-convexity/README.md`.

* `ProbVec ι` is the set of probability vectors on a finite alphabet `ι`.
* `renyiEntropy α p = log (∑ i, p i ^ α) / (1 - α)` for `α ≠ 1`, and the Shannon entropy
  `∑ i, negMulLog (p i)` (with `0 log 0 = 0`) for `α = 1`. Logarithms are natural.
* `jensenRenyi α p q = H_α((p + q) / 2) - (H_α p + H_α q) / 2`, the equal-weight entropy difference.
* `logCoshGap b m = b⁻¹ log cosh ((b / 2) log m)`, the function `L_b(m)` of the source.
* `convexityDefects α ι` is the set of all finite-mixture joint-convexity defects
  `J_α(∑ w_k P_k, ∑ w_k Q_k) - ∑ w_k J_α(P_k, Q_k)`, and `maxConvexityDefect α ι` is its supremum
  `D_α(d)`.
* `jensenRenyiValues α ι` is the set of values of `J_α`, and `maxJensenRenyi α ι` is its supremum
  `M_α(d)`.
-/

namespace TruthMines.JensenRenyiConvexity

open Real

variable {ι : Type*} [Fintype ι]

/-- Probability vectors on the finite alphabet `ι`: nonnegative entries summing to one. -/
def ProbVec (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The Rényi entropy of order `α` (natural logarithm); at `α = 1` it is the Shannon entropy. -/
noncomputable def renyiEntropy (α : ℝ) (p : ι → ℝ) : ℝ :=
  if α = 1 then ∑ i, negMulLog (p i) else log (∑ i, p i ^ α) / (1 - α)

/-- At order one the Rényi entropy is the Shannon entropy `-∑ p_i log p_i`. -/
lemma renyiEntropy_one (p : ι → ℝ) : renyiEntropy 1 p = ∑ i, negMulLog (p i) := by
  simp [renyiEntropy]

/-- The equal-weight Jensen–Rényi entropy difference
`J_α(p, q) = H_α((p + q) / 2) - (H_α(p) + H_α(q)) / 2`. -/
noncomputable def jensenRenyi (α : ℝ) (p q : ι → ℝ) : ℝ :=
  renyiEntropy α (fun i => (p i + q i) / 2) - (renyiEntropy α p + renyiEntropy α q) / 2

/-- The function `L_b(m) = b⁻¹ log cosh ((b / 2) log m)`. -/
noncomputable def logCoshGap (b m : ℝ) : ℝ :=
  log (cosh (b / 2 * log m)) / b

/-- All finite-mixture defects of joint convexity of `J_α` on probability vectors over `ι`:
`J_α(∑ w_k P_k, ∑ w_k Q_k) - ∑ w_k J_α(P_k, Q_k)` for probability weights `w`. -/
def convexityDefects (α : ℝ) (ι : Type*) [Fintype ι] : Set ℝ :=
  {x | ∃ (n : ℕ) (w : Fin n → ℝ) (P Q : Fin n → ι → ℝ),
    w ∈ ProbVec (Fin n) ∧ (∀ k, P k ∈ ProbVec ι) ∧ (∀ k, Q k ∈ ProbVec ι) ∧
    x = jensenRenyi α (∑ k, w k • P k) (∑ k, w k • Q k) - ∑ k, w k * jensenRenyi α (P k) (Q k)}

/-- The largest joint-convexity defect `D_α(d)`, the supremum of `convexityDefects α ι`. -/
noncomputable def maxConvexityDefect (α : ℝ) (ι : Type*) [Fintype ι] : ℝ :=
  sSup (convexityDefects α ι)

/-- All values of `J_α` on pairs of probability vectors over `ι`. -/
def jensenRenyiValues (α : ℝ) (ι : Type*) [Fintype ι] : Set ℝ :=
  {x | ∃ p q : ι → ℝ, p ∈ ProbVec ι ∧ q ∈ ProbVec ι ∧ x = jensenRenyi α p q}

/-- The largest value `M_α(d)` of `J_α`, the supremum of `jensenRenyiValues α ι`. -/
noncomputable def maxJensenRenyi (α : ℝ) (ι : Type*) [Fintype ι] : ℝ :=
  sSup (jensenRenyiValues α ι)

/-- The uniform distribution on a finset `S` (the point mass at `a` is `uniformOn {a}`). -/
noncomputable def uniformOn [DecidableEq ι] (S : Finset ι) : ι → ℝ :=
  fun i => if i ∈ S then (S.card : ℝ)⁻¹ else 0

end TruthMines.JensenRenyiConvexity
