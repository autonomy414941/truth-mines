module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Statements for Joint Convexity of the Classical Jensen–Rényi Divergence

Definitions for the classical equal-weight Jensen–Rényi entropy difference on a finite alphabet
and the four headline claims:
* `Claim.jensenRenyiJointConvexityClassification_proved` (Theorem 1, classical),
* `Claim.benHamzaKrimConvexityRefuted_proved`,
* `Claim.jensenRenyiConvexityDefectBounds_proved` (Theorem 2, classical),
* `Claim.jensenRenyiConvexityDefectAsymptotics_proved`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.InformationTheory.JensenRenyiConvexity

open Real

section Defs

variable {ι : Type*} [Fintype ι]

/-- Probability vectors on the finite alphabet `ι`: nonnegative entries summing to one. -/
def ProbVec (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The Rényi entropy of order `α` (natural logarithm); at `α = 1` it is the Shannon entropy. -/
noncomputable def renyiEntropy (α : ℝ) (p : ι → ℝ) : ℝ :=
  if α = 1 then ∑ i, negMulLog (p i) else log (∑ i, p i ^ α) / (1 - α)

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

end Defs

/-- Joint convexity classification of the Jensen–Rényi divergence (classical). -/
def Claim.jensenRenyiJointConvexityClassification_proved : Prop :=
  ∀ (ι : Type) [Fintype ι], 3 ≤ Fintype.card ι → ∀ α : ℝ, 0 < α →
    (ConvexOn ℝ (ProbVec ι ×ˢ ProbVec ι) (fun x => jensenRenyi α x.1 x.2) ↔ α = 1)

/-- Refutation of the Ben Hamza–Krim convexity and point-mass maximum claims for `0 < α < 1`. -/
def Claim.benHamzaKrimConvexityRefuted_proved : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 3 ≤ Fintype.card ι → ∀ α : ℝ, 0 < α → α < 1 →
    (∃ p ∈ ProbVec ι, ¬ ConvexOn ℝ (ProbVec ι) (fun q => jensenRenyi α p q)) ∧
      ∃ p ∈ ProbVec ι, ∃ q ∈ ProbVec ι, ∀ i j : ι,
        jensenRenyi α (uniformOn {i}) (uniformOn {j}) < jensenRenyi α p q

/-- Two-sided bounds on the largest joint-convexity defect `D_α(d)` and maximum value `M_α(d)`. -/
def Claim.jensenRenyiConvexityDefectBounds_proved : Prop :=
  ∀ (ι : Type) [Fintype ι], 2 ≤ Fintype.card ι → ∀ α : ℝ,
    (0 < α → α < 1 →
      (logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ≤ maxConvexityDefect α ι ∧
        maxConvexityDefect α ι ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι)) ∧
      (log 2 + logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ≤ maxJensenRenyi α ι ∧
        maxJensenRenyi α ι ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι))) ∧
    (1 < α →
      logCoshGap (α - 1) ((Fintype.card ι / 2 : ℕ) : ℝ) ≤ maxConvexityDefect α ι ∧
        maxConvexityDefect α ι ≤ log (Fintype.card ι) / 2 + α * log 2 / (α - 1))

/-- Growth of the largest joint-convexity defect: `D_α(d) = (1 / 2) log d + O_α(1)`. -/
def Claim.jensenRenyiConvexityDefectAsymptotics_proved : Prop :=
  ∀ α : ℝ, 0 < α → α ≠ 1 → ∃ C : ℝ, ∀ (ι : Type) [Fintype ι], 2 ≤ Fintype.card ι →
    |maxConvexityDefect α ι - log (Fintype.card ι) / 2| ≤ C

end TruthMines.InformationTheory.JensenRenyiConvexity
