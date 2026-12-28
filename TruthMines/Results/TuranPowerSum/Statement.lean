module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Statements for Turán's Pure Power-Sum Constants (`R_n ≥ 101 / 200` and `C_42 ≥ 101 / 200`)

Canonical definitions and headline claims for Turán's pure power-sum problem
(Turán 1953/1984; Erdős Problem #519; `teorth/optimizationproblems` Constant `42a`):

* `Claim.maxPowerSum_gt_101_200`
* `Claim.maxPowerSum_gt_101_200_of_maxCoordNorm`
* `Claim.turanR_ge_101_200`
* `Claim.turanR_le_one`
* `Claim.turanC42_ge_101_200`
* `Claim.turanC42_le_one`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

open scoped BigOperators

/-- The `k`-th pure power sum `∑_{i=0}^{n-1} z_i^k` of a complex `n`-tuple. -/
def powerSum {n : ℕ} (z : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, z i ^ k

/-- The maximum modulus `max_{1 ≤ k ≤ n} ‖∑_i z_i^k‖` for `n ≥ 1`. -/
noncomputable def maxPowerSum {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : ℝ :=
  (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩ (fun k => ‖powerSum z k‖)

/-- The maximum coordinate modulus `max_{i : Fin n} ‖z_i‖` for `n ≥ 1`. -/
noncomputable def maxCoordNorm {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖)

/-- The `n`-th Turán pure power-sum minimax constant
`R_n = inf_{max_i ‖z_i‖ = 1} max_{1 ≤ k ≤ n} ‖∑_i z_i^k‖`. -/
noncomputable def turanR (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  sInf {M : ℝ | ∃ z : Fin n → ℂ, maxCoordNorm hn z = 1 ∧ M = maxPowerSum hn z}

/-- Turán's asymptotic pure power-sum constant `C_42 = limsup_{n → ∞} R_n` (Erdős Problem #519). -/
noncomputable def turanC42 : ℝ :=
  Filter.limsup (fun n : ℕ => if h : 1 ≤ n then turanR n h else 0) Filter.atTop

end TruthMines.TuranPowerSum

namespace TruthMines.Results.TuranPowerSum

open TruthMines.TuranPowerSum

/-- **Strict Power-Sum Lower Bound (`q = 101 / 200 = 0.505`)**:
for every `n ≥ 1` and every `z : Fin n → ℂ` with `z_0 = 1`, there exists `1 ≤ k ≤ n`
with `‖∑_{i=0}^{n-1} z_i^k‖ > 101 / 200`. -/
def Claim.maxPowerSum_gt_101_200 : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ),
    z ⟨0, hn⟩ = 1 → (101 / 200 : ℝ) < maxPowerSum hn z

/-- **Strict Power-Sum Lower Bound under Unit Maximum Coordinate Modulus (`max_i ‖z_i‖ = 1`)**:
for every `n ≥ 1` and every `z : Fin n → ℂ` with `max_i ‖z_i‖ = 1`,
`101 / 200 < max_{1 ≤ k ≤ n} ‖∑_{i=0}^{n-1} z_i^k‖`. -/
def Claim.maxPowerSum_gt_101_200_of_maxCoordNorm : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ),
    maxCoordNorm hn z = 1 → (101 / 200 : ℝ) < maxPowerSum hn z

/-- **Uniform World-Record Lower Bound on Turán's Minimax Constant `R_n`**:
for every integer `n ≥ 1`, `101 / 200 ≤ R_n ≤ 1`. -/
def Claim.turanR_ge_101_200 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n), (101 / 200 : ℝ) ≤ turanR n hn

/-- Evaluating at `(1, 0, …, 0)` gives the trivial universal upper bound `R_n ≤ 1`. -/
def Claim.turanR_le_one : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n), turanR n hn ≤ 1

/-- **World-Record Lower Bound on Turán's Asymptotic Pure Power-Sum Constant `C_42`**
(Turán 1953/1984; Erdős Problem #519; `teorth/optimizationproblems` Constant `42a`):
`101 / 200 ≤ C_42 = limsup_{n → ∞} R_n`. -/
def Claim.turanC42_ge_101_200 : Prop :=
  (101 / 200 : ℝ) ≤ turanC42

/-- Universal upper bound `C_42 ≤ 1` confirming finiteness and non-degeneracy of `turanC42`. -/
def Claim.turanC42_le_one : Prop :=
  turanC42 ≤ 1

end TruthMines.Results.TuranPowerSum
