module

public import TruthMines.OddRamifiedKugaSatake.Normalization
public import Mathlib.Tactic.Linarith

/-!
# The distinguished eigenspace and the real period pairing

Twice the projection onto the positive embedding has a simple formula
over the reals. Its pairing with a rational vector detects the
corresponding component of the field-valued polarization.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open RM
open scoped QuadraticAlgebra

/-- The real embedding singled out by the holomorphic plane. -/
def sigma : E ℚ →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨s, by rw [← sq, s_sq]; norm_num [Rat.smul_def]⟩

theorem sigma_apply (a : E ℚ) : sigma a = (a.re : ℝ) + s * (a.im : ℝ) := by
  rw [sigma, QuadraticAlgebra.lift_apply_apply]
  simp [Rat.smul_def, mul_comm]

@[simp] theorem sigma_root : sigma (root ℚ) = s := by simp [sigma_apply, root]

theorem sigma_one_lt : 1 < s := by nlinarith [s_sq, s_pos]

theorem sig_trace (a : E ℚ) :
    ((QuadraticAlgebra.trace a : ℚ) : ℝ) + (s / 2) * ((QuadraticAlgebra.trace (root ℚ * a) : ℚ) : ℝ) =
      2 * sigma a := by
  rw [sigma_apply]
  simp [QuadraticAlgebra.trace_def, root]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

/-- Twice the projector onto the positive eigenspace. -/
def plus (x : V) := inc x + (s / 2) • inc (act V x)

theorem plus_eigen (x : V) : action V (plus x) = s • plus x := by
  unfold plus
  rw [map_add, map_smul, action_inc, action_inc, act_twice, two_smul ℚ, map_add,
    smul_add s, smul_smul s, show s * (s / 2) = 1 by linear_combination s_sq / 2]
  module

theorem polar_original (Q : QuadraticForm (E ℚ) V) (x y : V) :
    QuadraticMap.polar (original Q) x y = QuadraticAlgebra.trace (QuadraticMap.polar Q x y) := by
  simp [QuadraticMap.polar, original_value]

theorem plus_pairing (Q : QuadraticForm (E ℚ) V) (x y : V) :
    QuadraticMap.polar (realForm (original Q)) (plus x) (inc y) =
      2 * sigma (QuadraticMap.polar Q x y) := by
  rw [plus, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
    polar_inc, polar_inc, polar_original, polar_original, act_apply,
    QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul]
  exact sig_trace _

theorem plus_polar (Q : QuadraticForm (E ℚ) V) (x y : V) :
    QuadraticMap.polar (realForm (original Q)) (plus x) (plus y) =
      4 * sigma (QuadraticMap.polar Q x y) := by
  rw [show plus y = inc y + (s / 2) • inc (act V y) from rfl,
    QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
    plus_pairing, plus_pairing, act_apply, QuadraticMap.polar_smul_right,
    smul_eq_mul, smul_eq_mul, map_mul, sigma_root]
  linear_combination sigma (QuadraticMap.polar Q x y) * s_sq

theorem plus_value (Q : QuadraticForm (E ℚ) V) (x : V) :
    realForm (original Q) (plus x) = 4 * sigma (Q x) := by
  have h := plus_polar Q x x
  rw [QuadraticMap.polar_self, QuadraticMap.polar_self, two_smul, two_smul, map_add] at h
  linarith only [h]

end KS

end TruthMines.OddRamifiedKugaSatake
