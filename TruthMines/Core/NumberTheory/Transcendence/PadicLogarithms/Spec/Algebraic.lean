-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines to group interface lemmas with their definitions.
module
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Spec.Main
public import Mathlib.NumberTheory.Height.NumberField
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Defs
import TruthMines.Core.NumberTheory.Arith.AlgHeight.Basic

/-! Specification: complement to the measure theorem. -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

/-- `setup:algebraic`, uniformity in bounded-degree coefficients.

The hypothesis uses mathlib's multiplicative height in `K`. As usual, the
absolute multiplicative Weil height is the dth root of this height, where
d is the degree of K. -/
def AlgebraicMeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∀ D : ℕ,
      ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
        ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ_[p]),
          Module.finrank ℚ K ≤ D → ∀ A : MvPolynomial ι K, A ≠ 0 → A.totalDegree ≤ k →
          (∀ m, Height.mulHeight₁ (A.coeff m) ≤ H ^ Module.finrank ℚ K) →
            let v := eval₂ σ (log ∘ a) A
            v ≠ 0 ∧ -Real.logb 2 ‖v‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)

open Arith

lemma AlgebraicMeasureBound.coeff_estimates
    {K L : Type} [Field K] [Field L] [NumberField K] [CharZero L] (σ : K →+* L) (x : K)
    {H : ℝ} (hH : 0 < H) (hx : Height.mulHeight₁ x ≤ H ^ Module.finrank ℚ K) (D : ℕ)
    (hd : Module.finrank ℚ K ≤ D) :
    (minpoly ℚ (σ x)).natDegree ≤ D ∧ Real.exp (height (σ x)) ≤ H := by
  constructor
  · rw [show minpoly ℚ (σ x) = _ from minpoly.algHom_eq σ.toRatAlgHom σ.injective x]
    exact (minpoly.natDegree_le x).trans hd
  · rw [height_map, height_eq, ← Real.le_log_iff_exp_le hH, Height.logHeight₁_eq_log_mulHeight₁,
      div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (Height.mulHeight₁_pos _) hx

end TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms
