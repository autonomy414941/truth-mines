/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth

/-!
# Pole-cleared Riemann zeta

The normalized numerator is the native conductor-one trivial-character
instance of the entire `poleFreeLFunction`: it equals `(s - 1) * riemannZeta s`
away from the pole and takes value one at the pole.
-/
@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Analytic

open DirichletCharacter

noncomputable section

/-! ## 1. Entire Pole-Cleared Riemann Zeta Function `(s - 1) ζ(s)` -/

/-- Pole-cleared Riemann zeta, the conductor-one trivial instance of the native
pole-free Dirichlet L-function. -/
abbrev zetaMulSubOne : ℂ → ℂ :=
  poleFreeLFunction (1 : DirichletCharacter ℂ 1)

/-- The native conductor-one regularization agrees with the point-updated
residue formula for Riemann zeta at every complex argument. -/
theorem zetaMulSubOne_eq_update :
    zetaMulSubOne = Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1 := by
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · simp [zetaMulSubOne, poleFreeLFunction, LFunctionTrivChar₁]
  · rw [Function.update_of_ne hs]
    rw [zetaMulSubOne, poleFreeLFunction, ite_eq_left rfl, LFunctionTrivChar₁,
      Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]

@[simp]
lemma zetaMulSubOne_one : zetaMulSubOne 1 = 1 := by
  rw [zetaMulSubOne_eq_update, Function.update_self]

lemma zetaMulSubOne_eq_of_ne {s : ℂ} (hs : s ≠ 1) :
    zetaMulSubOne s = (s - 1) * riemannZeta s := by
  rw [zetaMulSubOne_eq_update, Function.update_of_ne hs]

lemma riemannZeta_eq_zetaMulSubOne_div {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s = zetaMulSubOne s / (s - 1) := by
  rw [zetaMulSubOne_eq_of_ne hs, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)]

theorem differentiable_zetaMulSubOne : Differentiable ℂ zetaMulSubOne :=
  differentiable_poleFreeLFunction (1 : DirichletCharacter ℂ 1)

theorem continuous_zetaMulSubOne : Continuous zetaMulSubOne :=
  differentiable_zetaMulSubOne.continuous

end

end TruthMines.Core.NumberTheory.Analytic
