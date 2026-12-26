module

public import TruthMines.Results.TwistDivisors.Arch.Horizontal
public import TruthMines.Results.TwistDivisors.Boundary.Adjustment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The multiplier and the regularized side of the functional equation -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar

/-- In a centered variable, the conductor and archimedean factors
control the modulus across the central strip. -/
structure Frame (L : ℕ) (h : ℝ) where
  factor : Twist → ℂ → ℂ
  phase : Twist → ℂ
  unit : ∀ i, ‖phase i‖ = 1
  dual_phase : ∀ i, phase (dual i) = conj (phase i)
  dual_factor : ∀ i z, factor (dual i) (conj z) = conj (factor i z)
  regular : ∀ i z, lo < z.re → DifferentiableAt ℂ (factor i) z ∧ factor i z ≠ 0
  slope : ∀ i z, |z.re| ≤ h →
    (5/(4*h) + 1/8) * ℓ L i z.im ≤ (logDeriv (factor i) z).re

variable {L : ℕ} {h : ℝ}

lemma Frame.cancel (F : Frame L h) (i : Twist) : F.phase i * F.phase (dual i) = 1 := by
  rw [F.dual_phase, mul_conj', F.unit]
  simp

namespace System
variable (A : System L h) (F : Frame L h) (V : Profile)

/-- One summand of the completion in the central strip. -/
def side (i : Twist) (z : ℂ) :=
  F.factor i z * cexp (A.adjustment V i z)

lemma side_diff (i : Twist) {z : ℂ} (hz : lo < z.re) :
    DifferentiableAt ℂ (A.side F V i) z :=
  (F.regular i z hz).1.mul (A.adjustment_diff V i hz).cexp

lemma side_ne (i : Twist) {z : ℂ} (hz : lo < z.re) :
    A.side F V i z ≠ 0 :=
  mul_ne_zero (F.regular i z hz).2 (exp_ne_zero _)

lemma side_conj (i : Twist) {z : ℂ} (hz : lo < z.re) :
    A.side F V (dual i) (conj z) = conj (A.side F V i z) := by
  rw [side, side, F.dual_factor, A.adjustment_conj V i hz.le, map_mul, exp_conj]

lemma side_slope (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    5/(4*h) * ℓ L i z.im ≤ (logDeriv (A.side F V i) z).re := by
  have hr := F.regular i z (A.strip hz)
  have hd := A.adjustment_diff V i (A.strip hz)
  have he : logDeriv (fun w => cexp (A.adjustment V i w)) z = deriv (A.adjustment V i) z := by
    rw [← Function.comp_def, logDeriv_comp (g := A.adjustment V i)
      (f := cexp) Complex.differentiableAt_exp hd, Complex.logDeriv_exp, Pi.one_apply, one_mul]
  unfold side
  rw [logDeriv_fun_mul (g := fun w => cexp (A.adjustment V i w)) z hr.2 (exp_ne_zero _) hr.1 hd.cexp, he, add_re]
  have hb := (abs_re_le_norm _).trans (A.adjustment_deriv V i hz)
  linarith [(abs_le.mp hb).1,F.slope i z hz]

lemma slope_positive (i : Twist) {z : ℂ} (hz : |z.re| ≤ h) :
    0 < (logDeriv (A.side F V i) z).re := by
  have := A.pos
  have hl := A.base.one i z.im
  exact lt_of_lt_of_le (by positivity) (A.side_slope F V i hz)

end System

end TruthMines.Results.TwistDivisors.Boundary
