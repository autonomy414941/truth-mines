module

public import TruthMines.Results.VacuumHarmonicContinuation.ModelClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite critical root budget on the nonflat example -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Kasner
namespace Model

theorem pair {a : ℝ} (ha : |a| ≤ 1/10) (x y : ℝ) :
    x * a * y ≤ (x ^ 2 + y ^ 2) / 20 := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha
    (abs_nonneg x)) (abs_nonneg y)
  refine h.trans ?_
  have hh := sq_nonneg (|x| - |y|)
  rw [sub_sq,sq_abs,sq_abs] at hh
  linarith only [hh]

theorem block {A : Fin 3 → Fin 3 → ℝ} (ha : ∀ i j, |A i j| ≤ 1/10)
    (x : Fin 3 → ℝ) : 0 ≤ quadratic A 1 x := by
  have ht : 7/10 ≤ (∑ i, A i i) + 1 := by
    rw [Fin.sum_univ_three]
    linarith only [(abs_le.mp (ha 0 0)).1,(abs_le.mp (ha 1 1)).1,
      (abs_le.mp (ha 2 2)).1]
  have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : (∑ i, ∑ j, x i * A i j * x j) ≤ 3/10 * ∑ i, x i ^ 2 := calc
    _ ≤ ∑ i, ∑ j, (x i ^ 2 + x j ^ 2) / 20 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => pair (ha i j) (x i) (x j)
    _ = _ := by simp only [Fin.sum_univ_three]; ring
  unfold quadratic
  linarith only [hh,hs,mul_le_mul_of_nonneg_right ht hs]

theorem critical (p : V) : criticalBound gK p 1 := by
  intro e he u v
  simp only [alternating,lapse_spatial he,zero_mul,add_zero,mul_zero]
  exact add_nonneg (block (entries he) u) (block (entries he) v)

theorem budget : integrated gK 1 := by
  refine ⟨fun _ => 1,continuousOn_const,fun _ _ => zero_le_one,⟨1,?_⟩,fun p _ => critical p⟩
  intro t ht
  rw [intervalIntegral.integral_const,smul_eq_mul]
  linarith only [ht.2]

end Model

end TruthMines.Results.VacuumHarmonicContinuation
