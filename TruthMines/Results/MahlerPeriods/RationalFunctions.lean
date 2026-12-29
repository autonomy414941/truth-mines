module

public import TruthMines.Results.MahlerPeriods.Regular
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Differentiating regular coefficients

The quotient rule squares a denominator that is already nonzero on
the given open set. The same set therefore works at every order.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.RationalOn

open Core.NumberTheory.Transcendence Polynomial Topology Filter

variable {U : Set ℂ} {f g : ℂ → ℂ} {x : ℂ}

theorem zero : RationalOn U 0 :=
  ⟨0, 1, fun _ _ => by simp⟩

theorem mul (h : RationalOn U f) (j : RationalOn U g) : RationalOn U (f * g) := by
  obtain ⟨P, Q, h⟩ := h
  obtain ⟨R, S, j⟩ := j
  refine ⟨P * R, Q * S, fun z hz => ?_⟩
  rw [map_mul, map_mul, Pi.mul_apply, (h z hz).2, (j z hz).2, div_mul_div_comm]
  exact ⟨mul_ne_zero (h z hz).1 (j z hz).1, rfl⟩

theorem powerFactor (q : ℕ) : RationalOn U (fun z => q * z ^ (q - 1)) := by
  refine ⟨(q : Polynomial qbar) * X ^ (q - 1), 1, fun z _ => ?_⟩
  simp

private theorem quotient {P Q : Polynomial qbar}
    (h : ∀ z ∈ U, aeval z Q ≠ (0 : ℂ) ∧ f z = aeval z P / aeval z Q)
    (ho : IsOpen U) (hx : x ∈ U) :
    HasDerivAt f ((aeval x (derivative P) * aeval x Q - aeval x P * aeval x (derivative Q)) /
      (aeval x Q) ^ 2) x := by
  apply ((P.hasDerivAt_aeval x).div (Q.hasDerivAt_aeval x) (h x hx).1).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with z hz using (h z hz).2

theorem differentiableAt (h : RationalOn U f) (ho : IsOpen U) (hx : x ∈ U) :
    DifferentiableAt ℂ f x := by
  obtain ⟨P, Q, h⟩ := h
  exact (quotient h ho hx).differentiableAt

theorem deriv (h : RationalOn U f) (ho : IsOpen U) : RationalOn U (deriv f) := by
  obtain ⟨P, Q, h⟩ := h
  refine ⟨derivative P * Q - P * derivative Q, Q ^ 2, fun z hz => ?_⟩
  rw [map_pow, map_sub, map_mul, map_mul]
  exact ⟨pow_ne_zero _ (h z hz).1, (quotient h ho hz).deriv⟩

end TruthMines.MahlerPeriods.RationalOn
