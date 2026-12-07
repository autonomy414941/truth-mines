import TruthMines.Frontier
import TruthMines.JensenRenyiConvexity.FailureSize

/-!
# Named questions for the joint convexity of the Jensen–Rényi divergence

Ben Hamza and Krim (2003) and He, Ben Hamza and Krim (2003) state that for orders `0 < α < 1` the
Jensen–Rényi divergence is a convex function of its input distributions and attains its maximum at
degenerate distributions; joint convexity of the entropy difference has been treated as an open
issue since. This module registers the classical results of
`experiments/jensen-renyi-convexity/README.md`, all proved here for probability vectors on a finite
alphabet with natural logarithms and the equal-weight entropy difference
`J_α(P, Q) = H_α((P + Q) / 2) - (H_α(P) + H_α(Q)) / 2`:

* `JensenRenyiJointConvexityClassification` (Theorem 1, classical): with at least three symbols,
  `J_α` is jointly convex if and only if `α = 1`;
* `BenHamzaKrimConvexityRefuted`: for `0 < α < 1`, convexity already fails with the first argument
  fixed, and some pair exceeds every pair of point masses;
* `JensenRenyiConvexityDefectBounds` (Theorem 2, classical): two-sided bounds on the largest
  joint-convexity defect `D_α(d)` and on the maximum value `M_α(d)`;
* `JensenRenyiConvexityDefectAsymptotics`: `D_α(d) = ½ log d + O_α(1)`.
-/

set_option autoImplicit false

namespace TruthMines.JensenRenyiConvexity

open Real

/-- **Joint convexity classification of the Jensen–Rényi divergence (classical)**:
on every finite alphabet with at least three symbols and for every order `α > 0`, the
equal-weight Jensen–Rényi entropy difference is jointly convex on pairs of probability vectors
if and only if `α = 1`. -/
@[open_question, search_keys "Jensen-Renyi divergence" "joint convexity" "Renyi entropy"
  "Jensen-Renyi entropy difference" "Ben Hamza Krim"]
def JensenRenyiJointConvexityClassification : Prop :=
  ∀ (ι : Type) [Fintype ι], 3 ≤ Fintype.card ι → ∀ α : ℝ, 0 < α →
    (ConvexOn ℝ (ProbVec ι ×ˢ ProbVec ι) (fun x => jensenRenyi α x.1 x.2) ↔ α = 1)

theorem jensenRenyiJointConvexityClassification_proved :
    JensenRenyiJointConvexityClassification :=
  fun _ _ hι _ hα => jensenRenyi_convexOn_iff hα hι

/-- **Ben Hamza–Krim convexity and maximum claims fail for two equal-weight inputs**:
for `0 < α < 1` and at least three symbols, `q ↦ J_α(p, q)` is not convex for some fixed
probability vector `p`, and some pair of probability vectors has a larger value than every pair
of point masses `uniformOn {i}`, `uniformOn {j}`. -/
@[open_question, search_keys "Jensen-Renyi divergence" "Ben Hamza Krim"
  "He Ben Hamza Krim" "degenerate distributions" "convexity"]
def BenHamzaKrimConvexityRefuted : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 3 ≤ Fintype.card ι → ∀ α : ℝ, 0 < α → α < 1 →
    (∃ p ∈ ProbVec ι, ¬ ConvexOn ℝ (ProbVec ι) (fun q => jensenRenyi α p q)) ∧
      ∃ p ∈ ProbVec ι, ∃ q ∈ ProbVec ι, ∀ i j : ι,
        jensenRenyi α (uniformOn {i}) (uniformOn {j}) < jensenRenyi α p q

theorem benHamzaKrimConvexityRefuted_proved : BenHamzaKrimConvexityRefuted :=
  fun _ _ _ hι _ hα0 hα1 =>
    ⟨exists_not_convexOn_jensenRenyi_fixed_left hα0 hα1 hι,
      exists_gt_jensenRenyi_point_masses hα0 hα1 hι⟩

/-- **Size of the failure of joint convexity (classical)**: with `d ≥ 2` symbols and
`L_b(m) = b⁻¹ log cosh ((b / 2) log m)`, for `0 < α < 1`
`L_{1-α}(d - 1) ≤ D_α(d) ≤ log 2 + L_{1-α}(d)` and
`log 2 + L_{1-α}(d - 1) ≤ M_α(d) ≤ log 2 + L_{1-α}(d)`, and for `α > 1`
`L_{α-1}(⌊d / 2⌋) ≤ D_α(d) ≤ ½ log d + α log 2 / (α - 1)`. -/
@[open_question, search_keys "Jensen-Renyi divergence" "joint convexity" "convexity defect"
  "Renyi entropy"]
def JensenRenyiConvexityDefectBounds : Prop :=
  ∀ (ι : Type) [Fintype ι], 2 ≤ Fintype.card ι → ∀ α : ℝ,
    (0 < α → α < 1 →
      (logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ≤ maxConvexityDefect α ι ∧
        maxConvexityDefect α ι ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι)) ∧
      (log 2 + logCoshGap (1 - α) ((Fintype.card ι : ℝ) - 1) ≤ maxJensenRenyi α ι ∧
        maxJensenRenyi α ι ≤ log 2 + logCoshGap (1 - α) (Fintype.card ι))) ∧
    (1 < α →
      logCoshGap (α - 1) ((Fintype.card ι / 2 : ℕ) : ℝ) ≤ maxConvexityDefect α ι ∧
        maxConvexityDefect α ι ≤ log (Fintype.card ι) / 2 + α * log 2 / (α - 1))

theorem jensenRenyiConvexityDefectBounds_proved : JensenRenyiConvexityDefectBounds :=
  fun _ _ hd _ =>
    ⟨fun hα0 hα1 => ⟨maxConvexityDefect_bounds_of_lt_one hα0 hα1 hd,
      maxJensenRenyi_bounds_of_lt_one hα0 hα1 hd⟩,
    fun hα1 => maxConvexityDefect_bounds_of_one_lt hα1 hd⟩

/-- **Growth of the largest joint-convexity defect (classical)**: for every order `α > 0`,
`α ≠ 1`, there is a constant `C` with `|D_α(d) - ½ log d| ≤ C` on every finite alphabet with
`d ≥ 2` symbols. -/
@[open_question, search_keys "Jensen-Renyi divergence" "joint convexity" "convexity defect"
  "Renyi entropy"]
def JensenRenyiConvexityDefectAsymptotics : Prop :=
  ∀ α : ℝ, 0 < α → α ≠ 1 → ∃ C : ℝ, ∀ (ι : Type) [Fintype ι], 2 ≤ Fintype.card ι →
    |maxConvexityDefect α ι - log (Fintype.card ι) / 2| ≤ C

theorem jensenRenyiConvexityDefectAsymptotics_proved : JensenRenyiConvexityDefectAsymptotics :=
  fun _ hα0 hα1 => by
    obtain ⟨C, hC⟩ := exists_abs_maxConvexityDefect_sub_le hα0 hα1
    exact ⟨C, fun ι _ hd => hC ι hd⟩

end TruthMines.JensenRenyiConvexity
