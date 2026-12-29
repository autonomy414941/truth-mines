/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpCalabiProfile.Window
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpCalabiProfile
noncomputable section

namespace Window

variable (w : Window)

/-- A logarithmic primitive of the optimal square-root curvature. -/
def primitive (x : ℝ) : ℝ :=
  (log (w.p - w.v x) - log (w.p + w.v x)) / 2

theorem primitive_deriv {x : ℝ} (hx : x ∈ w.band) :
    HasDerivAt w.primitive (w.m x) x := by
  obtain ⟨hd, hs⟩ := w.bounds_v hx
  have hp := (w.P_pos hx).ne'
  convert ((((w.dv x).const_sub w.p).log hd.ne').sub
    (((w.dv x).const_add w.p).log hs.ne')).div_const 2 using 1
  · rfl
  · unfold m
    field_simp
    linear_combination -2 * w.p * w.disc x

private theorem ratio_products :
    (w.p - w.v w.b) * (w.p + w.v w.a) =
      (w.b - w.a) * w.h * (w.B + w.p) ∧
    (w.p + w.v w.b) * (w.p - w.v w.a) =
      (w.b - w.a) * w.h * (w.B - w.p) := by
  have hv : w.v w.a - w.v w.b = (w.b - w.a) * w.h := by unfold v; ring
  have hd : w.p ^ 2 - w.v w.a * w.v w.b = (w.b - w.a) * w.h * w.B := by
    rw [w.p_sq]
    unfold v B h
    ring
  constructor
  · linear_combination hd + w.p * hv
  · linear_combination hd - w.p * hv

private theorem primitive_difference :
    w.primitive w.b - w.primitive w.a = log ((w.B + w.p) / (w.B - w.p)) / 2 := by
  obtain ⟨ha₁, ha₂⟩ := w.bounds_v w.atA
  obtain ⟨hb₁, hb₂⟩ := w.bounds_v w.atB
  have hc : (w.b - w.a) * w.h ≠ 0 := (mul_pos (sub_pos.2 w.hab) w.h_pos).ne'
  obtain ⟨h₁, h₂⟩ := w.ratio_products
  rw [← mul_div_mul_left (w.B + w.p) (w.B - w.p) hc, ← h₁, ← h₂,
    log_div (mul_pos hb₁ ha₂).ne' (mul_pos hb₂ ha₁).ne',
    log_mul hb₁.ne' ha₂.ne', log_mul hb₂.ne' ha₁.ne']
  unfold primitive
  ring

private theorem log_ratio :
    log ((w.B + w.p) / (w.B - w.p)) / 2 = arcosh √(w.B / w.A) := by
  have hA := w.A_pos
  have hB := w.B_pos
  have hd : 0 < w.B - w.A := w.BA ▸ sub_pos.mpr w.hab
  have hQ : 0 < w.B / w.A := div_pos hB hA
  have hU : 0 < w.B / w.A - 1 := by
    rw [div_sub_one hA.ne']
    exact div_pos hd hA
  let u := √(w.B / w.A)
  let z := √(w.B / w.A - 1)
  have hu : u ^ 2 = w.B / w.A := sq_sqrt hQ.le
  have hz : z ^ 2 = w.B / w.A - 1 := sq_sqrt hU.le
  have hu' : 0 < u := Real.sqrt_pos.2 hQ
  have hz' : 0 < z := Real.sqrt_pos.2 hU
  have hs : w.p ^ 2 = w.B * (w.B - w.A) := by rw [w.BA, w.p_sq]
  have he : w.p = w.A * u * z := by
    apply (sq_eq_sq₀ w.p_pos.le (by positivity)).mp
    rw [mul_pow, mul_pow, hu, hz, hs]
    field_simp
  have hdiff : 0 < w.B - w.p := by
    by_contra! hh
    nlinarith [mul_pos hA hB, (sq_le_sq₀ hB.le w.p_pos.le).mpr
      (show w.B ≤ w.p by linarith)]
  have hrat : (w.B + w.p) / (w.B - w.p) = (u + z) ^ 2 := by
    rw [add_sq, hu, hz, show 2 * u * z = 2 * w.p / w.A by rw [he]; field_simp]
    field_simp
    linear_combination 2 * hs
  rw [hrat, log_pow, arcosh, sq_sqrt hQ.le]
  change (↑(2 : ℕ) * log (u + z)) / 2 = log (u + z)
  push_cast
  ring

theorem mass_formula :
    (∫ x in w.a..w.b, w.m x) = bound w.r w.a w.b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := w.primitive) (fun x hx => w.primitive_deriv
      (by rw [uIcc_of_le w.hab.le] at hx; exact hx))
    (w.m_cts.intervalIntegrable_of_Icc w.hab.le), w.primitive_difference, w.log_ratio]
  rfl

end Window

end
end TruthMines.Results.SharpCalabiProfile
