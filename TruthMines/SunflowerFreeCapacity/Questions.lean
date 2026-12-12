import TruthMines.Frontier
import TruthMines.SunflowerFreeCapacity.MainTheorem

/-! # Erdős–Szemerédi 3-sunflower-free capacity in the frontier registry -/

set_option autoImplicit false

namespace TruthMines.SunflowerFreeCapacity

/-- Existence of the Erdős–Szemerédi 3-sunflower-free capacity limit `lim_{n → ∞} f(n)^{1/n}`
and the improved constructive lower bound `μ₃^S > 1.567868755905883` via the 62-point
recursive two-pendant tree chain. -/
@[open_question, search_keys "Erdos-Szemeredi 3-sunflower-free capacity" "sunflower-free capacity" "optimizationproblems 49a" "DEGKM opposite-port gluing"]
def SunflowerFreeCapacity3Tree62RecordBound : Prop :=
  Filter.Tendsto sunflowerFreeRate Filter.atTop (nhds sunflowerFreeCapacity3) ∧
  ((282764720300 : ℝ) + Real.sqrt (57759669485300289993008 : ℝ)) ^ ((1 : ℝ) / (60 : ℝ)) ≤
    sunflowerFreeCapacity3 ∧
  (1567868755905883 : ℝ) / (10 : ℝ) ^ 15 < sunflowerFreeCapacity3

theorem sunflowerFreeCapacity3Tree62RecordBound_proved :
    SunflowerFreeCapacity3Tree62RecordBound :=
  ⟨tendsto_sunflowerFreeRate, sunflowerFreeCapacity3_ge_tree62_radical,
    sunflowerFreeCapacity3_gt_record⟩

/-- Open threshold problem toward closing the gap between constructive lower bounds on the
Erdős–Szemerédi 3-sunflower-free capacity `μ₃^S` and the Naslund–Sawin polynomial-method
upper bound `3 / 2^{2/3} ≈ 1.8898815748`: does `μ₃^S > 8 / 5 = 1.6` hold? -/
@[open_question, search_keys "Erdos-Szemeredi sunflower-free capacity" "Naslund-Sawin" "3-sunflower-free lower bound" "mu_3^S > 1.6"]
def SunflowerFreeCapacity3AboveEightFifths : Prop :=
  (8 : ℝ) / 5 < sunflowerFreeCapacity3

end TruthMines.SunflowerFreeCapacity
