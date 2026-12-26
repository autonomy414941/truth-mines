module

public import TruthMines.Results.StabilizerBarrier.System
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal expectations and spectral coordinates
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

@[simp] theorem diag_apply (h : Ω → ℝ) (v : Vec Ω) (x : Ω) :
    diag h v x = (h x : ℂ) * v x := rfl

theorem diag_add (a b : Ω → ℝ) :
    diag (fun x => a x + b x) = diag a + diag b := by
  ext v x
  simp [add_mul]

theorem diagonal_energy (h : Ω → ℝ) (v : Vec Ω) :
    energy (diag h) v = ∑ x, h x * ‖v x‖ ^ 2 := by
  simp only [energy, PiLp.inner_apply, RCLike.inner_apply, diag_apply, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul,
    Complex.ofReal_re]

theorem diagonal_norm (h : Ω → ℝ) (v : Vec Ω) :
    ‖diag h v‖ ^ 2 = ∑ x, (h x)^2 * ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem diagonal_bound (h : Ω → ℝ) {a : ℝ} (ha : 0 ≤ a) (hh : ∀ x, |h x| ≤ a)
    (v : Vec Ω) : ‖diag h v‖ ≤ a * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _))).mp
  rw [diagonal_norm, mul_pow, EuclideanSpace.norm_sq_eq, mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    ((sq_abs (h x)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hh x) 2)) (sq_nonneg _)

theorem total_energy (M : Model Ω l m) (v : Vec Ω) :
    energy (diag M.total) v = ∑ i, energy (diag (M.h i)) v := by
  simp only [diagonal_energy, Model.total, sum_mul]
  exact sum_comm

theorem effect_bound (M : Model Ω l m) (i : Fin m) (v : Vec Ω) :
    ‖diag (M.h i) v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using diagonal_bound (M.h i) zero_le_one
    (fun x => (abs_of_nonneg (M.effect i x).1).le.trans (M.effect i x).2) v

@[simp] theorem scale_energy (H : Op Ω) (c : ℂ) (v : Vec Ω) :
    energy H (c • v) = ‖c‖ ^ 2 * energy H v := by
  simp only [energy, map_smul, inner_smul_left, inner_smul_right]
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul]

end TruthMines.Results.StabilizerBarrier
