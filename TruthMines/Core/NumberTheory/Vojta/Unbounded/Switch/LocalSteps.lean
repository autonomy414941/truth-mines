-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.Arith.Gauge.NFLaws
public import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import TruthMines.Core.NumberTheory.Arith.Place.Product

/-!
# Arithmetic facts used in the separated case
-/

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

open TruthMines.Core.NumberTheory.Vojta.Geometry TruthMines.Core.NumberTheory.Arith

variable {K : Type} [Field K] [NumberField K]

/-- Discreteness, and zero step at infinity. -/
public lemma log_add_step_le {v : Place K} {x y : K}
    (hx : x ≠ 0) (h : v.abv x < v.abv y) :
    Real.log (v.abv x) + ArithmeticJacobian.step v ≤ Real.log (v.abv y) := by
  have hx' := v.abv.pos hx
  cases v with
  | inf v => exact (add_zero _).trans_le (Real.log_le_log hx' h.le)
  | fin v =>
    simp only [Place.abv_fin] at hx' h ⊢
    have hdiv : v.step ≤ v.abv (y / x) := by
      rw [← not_lt, v.abv_lt_step_iff, not_le, map_div₀, one_lt_div hx']
      exact h
    rw [map_div₀, le_div_iff₀' hx'] at hdiv
    rw [ArithmeticJacobian.step_eq_log, ← Real.log_mul hx'.ne' v.step_pos.ne']
    exact Real.log_le_log (mul_pos hx' v.step_pos) hdiv

variable (K)

/-- Mean of an adèlic error from downstairs, independent of number field.
Compare `TruthMines.Core.NumberTheory.Vojta.Geometry.PlaceBound.weighted_sub_le`. -/
public lemma hasMean_base (C : Option Nat.Primes →₀ ℝ) :
    Gauge.HasMean (fun v : Place K => C v.base) (∑ᶠ b, C b) :=
  ⟨Place.hasFiniteSupport_base C.hasFiniteSupport, Place.weighted_base K C.hasFiniteSupport⟩

end TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch
