/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Growth
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Conductor-one Dirichlet growth and Riemann zeta

Identify the native pole-free Dirichlet L-function at conductor one with
Mathlib's entire `riemannZeta₁`, including the value at the pole.
-/
@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Analytic

open DirichletCharacter

/-- The conductor-one trivial character regularization is Mathlib's
pole-cleared Riemann zeta function. -/
theorem poleFreeLFunction_modOne_eq_riemannZeta₁ :
    poleFreeLFunction (1 : DirichletCharacter ℂ 1) = riemannZeta₁ := by
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · rw [riemannZeta₁_one]
    simp [poleFreeLFunction, LFunctionTrivChar₁]
  · rw [poleFreeLFunction, ite_eq_left rfl, LFunctionTrivChar₁,
      Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]
    exact (eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr hs)).mp
      (riemannZeta_eq_inv_sub_mul hs)

end TruthMines.Core.NumberTheory.Analytic
