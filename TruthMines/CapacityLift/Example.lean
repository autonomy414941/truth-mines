import TruthMines.CapacityLift.Capacity
import TruthMines.CapacityLift.Certificate

/-! The example in Lavi and Sason, Section 5, Example 5.1. -/

noncomputable section

open scoped Classical
open Finset SimpleGraph Real TruthMines.Switching
open TruthMines.ShannonCapacitySevenCycle
namespace TruthMines.CapacityLift.Wheel

theorem upper_wheel : orCapacity graph ≤ 1 + √5 := by
  apply upper _ (by positivity)
  intro n I _ w h
  exact bound w h

/-- A nonattained case of Question 2. Equality with any
finite-length independence root is ruled out at the power level. -/
theorem example_5_1 :
    orCapacity graph = 1 + √5 ∧
    (∀ n : ℕ, 0 < n →
      ((strongPower graphᶜ n).indepNum : ℝ) ≠ orCapacity graph ^ n) ∧
    orCapacity graph < orCapacity (M graph) := by
  have pair := join_gain (U := Msg) (d := 2) sep size ge_one count_msg inner labels code
  rw [sum_size] at pair
  have he := upper_wheel.antisymm pair.1
  rw [he]
  exact ⟨rfl,fun n hn => (no_integer n hn _).symm,pair.2⟩

end TruthMines.CapacityLift.Wheel
