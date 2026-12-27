module

public import TruthMines.Results.KerrDeSitterContact.Statement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public noncomputable section
open Set Filter Topology

namespace TruthMines.Results.KerrDeSitterContact.Model

variable {k : Model} {r x : ℝ}

theorem Shell.radialPos (h : k.Shell) (hr : r ∈ Ioo k.b k.c) : 0 < r :=
  h.left.trans hr.1

theorem band (hx : x ∈ Ioo (-1) 1) : 0 < 1 - x^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]

theorem Shell.angular (h : k.Shell) (hx : x ∈ Ioo (-1) 1) : 0 < k.J x := by
  have := h.cosmological
  exact mul_pos (band hx) (by positivity)

theorem Shell.normSign (h : k.Shell) (hr : r ∈ Ioo k.b k.c) :
    0 ≤ k.norm r x ↔ 0 ≤ k.B r x := by
  have hd := h.positive r hr
  have hs : 0 < r ^ 2 + k.a ^ 2 * x ^ 2 := by
    have := h.radialPos hr
    positivity
  have e : k.norm r x = k.D r * k.B r x / (r^2 + k.a^2*x^2) := by
    unfold norm B R
    field_simp
  rw [e, le_div_iff₀ hs, zero_mul, ← mul_zero (k.D r), mul_le_mul_iff_right₀ hd, mul_zero]

theorem Shell.nonvanish (h : k.Shell) (hr : r ∈ Ioo k.b k.c) (hb : 0 ≤ k.B r x) :
    k.U r ≠ 0 := by
  intro hz
  have hw : k.W x = 0 := by
    simp only [B, R, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, mul_zero, zero_sub] at hb
    nlinarith [sq_nonneg (k.W x)]
  have e : (r^2 + k.a^2) * k.W x - k.a*(1-x^2)*k.U r = r^2 + k.a^2*x^2 := by
    unfold W U
    ring
  rw [hw, hz, mul_zero, mul_zero, sub_zero] at e
  have := h.radialPos hr
  exact (show 0 < r^2 + k.a^2*x^2 by positivity).ne e

theorem diffD (k : Model) (r : ℝ) : DifferentiableAt ℝ k.D r := by unfold D; fun_prop
theorem diffU (k : Model) (r : ℝ) : DifferentiableAt ℝ k.U r := by unfold U; fun_prop
theorem diffJ (k : Model) (x : ℝ) : DifferentiableAt ℝ k.J x := by unfold J; fun_prop
theorem diffB (k : Model) (r x : ℝ) : DifferentiableAt ℝ (k.B r) x := by
  unfold B J W
  fun_prop

theorem diffR (hd : k.D r ≠ 0) : DifferentiableAt ℝ k.R r :=
  ((diffU k r).pow 2).div (diffD k r) hd

theorem Shell.datum (h : k.Shell) (hr : r ∈ Ioo k.b k.c) (hb : 0 ≤ k.B r x) :
    0 < k.R r := div_pos (sq_pos_of_ne_zero (h.nonvanish hr hb)) (h.positive r hr)

end TruthMines.Results.KerrDeSitterContact.Model
