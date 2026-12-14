import TruthMines.Frontier
import TruthMines.TuranPowerSum.MainTheorem

/-!
# Named Questions and Frontier for Turán's Pure Power-Sum Constants (`R_n` and `C_42`)

Registers our unconditional world-record lower bounds `R_n ≥ 101 / 200 = 0.505` (uniformly for all
`n ≥ 1`) and `C_42 = limsup_{n → ∞} R_n ≥ 101 / 200 = 0.505` on Turán's First Main Problem
(Turán 1953/1984; Erdős Problem #519; Terence Tao's Optimization Problems Constant `42a`), together
with the next open lower-bound threshold `C_42 ≥ 51 / 100 = 0.51`.
-/

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

/-- **Turán's Asymptotic Pure Power-Sum Constant Lower Bound (`C_42 ≥ 101 / 200 = 0.505`)**
(Erdős Problem #519; `teorth/optimizationproblems` Constant `42a`):
`101 / 200 ≤ C_42 ≤ 1`, where `C_42 = limsup_{n → ∞} R_n` and
`R_n = inf_{max_i ‖z_i‖ = 1} max_{1 ≤ k ≤ n} ‖∑_{i=0}^{n-1} z_i^k‖`. -/
@[open_question, search_keys "Turan power sum" "Erdos Problem 519" "constant 42a" "C_42" "101/200" "Biro"]
def TuranC42LowerBound101Div200 : Prop :=
  (101 / 200 : ℝ) ≤ turanC42 ∧ turanC42 ≤ 1

theorem turanC42LowerBound101Div200_proved : TuranC42LowerBound101Div200 :=
  ⟨turanC42_ge_101_200, turanC42_le_one⟩

/-- **Uniform All-`n` Turán Pure Power-Sum Minimax Lower Bound (`R_n ≥ 101 / 200 = 0.505`)**
(Turán's First Main Problem, 1953/1984):
for every `n ≥ 1`, `101 / 200 ≤ R_n ≤ 1`, and every complex tuple `z : Fin n → ℂ` normalized by
`max_i ‖z_i‖ = 1` satisfies `101 / 200 < max_{1 ≤ k ≤ n} ‖∑_{i=0}^{n-1} z_i^k‖`. -/
@[open_question, search_keys "Turan first main problem" "pure power sum" "R_n" "Erdos 519" "101/200"]
def TuranUniformMinimaxLowerBound101Div200 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n),
    (101 / 200 : ℝ) ≤ turanR n hn ∧
      turanR n hn ≤ 1 ∧
      ∀ z : Fin n → ℂ, maxCoordNorm hn z = 1 → (101 / 200 : ℝ) < maxPowerSum hn z

theorem turanUniformMinimaxLowerBound101Div200_proved :
    TuranUniformMinimaxLowerBound101Div200 :=
  fun n hn => ⟨turanR_ge_101_200 n hn, turanR_le_one hn, maxPowerSum_gt_101_200_of_maxCoordNorm hn⟩

/-- **Open Frontier Threshold on Turán's Pure Power-Sum Constant (`C_42 ≥ 51 / 100 = 0.51`)**:
Does Turán's asymptotic pure power-sum constant satisfy `51 / 100 ≤ C_42` (narrowing the gap toward
the candidate asymptotic upper bound `0.6863607438`)? -/
@[open_question, search_keys "Turan power sum" "Erdos Problem 519" "constant 42a" "C_42" "51/100"]
def TuranC42OpenThreshold51Div100 : Prop :=
  (51 / 100 : ℝ) ≤ turanC42

end TruthMines.TuranPowerSum
