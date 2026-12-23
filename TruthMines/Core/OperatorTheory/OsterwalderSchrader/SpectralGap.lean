module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.BoundedOrbit
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Exponential spectral bounds from dense families of temporal matrix coefficients

The prefactors may depend on the vector. Only the rate is common.
-/

@[expose] public section

noncomputable section

open RCLike ContinuousLinearMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem squared_norm_eq_even_coefficient (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (n : ℕ) (x : H) : ‖(T ^ n) x‖ ^ 2 = ‖inner ℂ x ((T ^ (n+n)) x)‖ := by
  have hs := (hT.pow n).isSymmetric
  calc
    _ = ‖inner ℂ ((T^n) x) ((T^n) x)‖ := by rw [inner_self_eq_norm_sq_to_K]; norm_num
    _ = ‖inner ℂ x ((T^n) ((T^n) x))‖ := congrArg norm (hs x ((T^n) x))
    _ = _ := by rw [pow_add]; rfl

theorem decay_at_implies_norm_at (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (x : H) {r : ℝ} (hr : 0 < r) (C : ℝ)
    (hc : ∀ n : ℕ, ‖inner ℂ x ((T^n) x)‖ ≤ C * r^n) : ‖T x‖ ≤ r * ‖x‖ := by
  let S : H →L[ℂ] H := r⁻¹ • T
  have hS : IsSelfAdjoint S := by
    change star (r⁻¹ • T) = r⁻¹ • T
    rw [star_smul, star_trivial, hT.star_eq]
  have hscaled (k : ℕ) : ‖(S^k) x‖ = (r^k)⁻¹ * ‖(T^k) x‖ := by
    simp [S, smul_pow, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hb (k : ℕ) : ‖(S^k) x‖ ^ 2 ≤ C := by
    calc
      _ = ((r^k)⁻¹)^2 * ‖(T^k) x‖^2 := by rw [hscaled, mul_pow]
      _ ≤ ((r^k)⁻¹)^2 * (C * r^(k+k)) := by
        rw [squared_norm_eq_even_coefficient T hT k x]
        exact mul_le_mul_of_nonneg_left (hc (k+k)) (sq_nonneg _)
      _ = _ := by rw [pow_add]; field_simp
  have hpow (n : ℕ) : S.toLinearMap^[n] x = (S^n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      rfl
  have hf := norm_apply_le_of_symmetric_bounded_orbit S.toLinearMap hS.isSymmetric x
    ⟨C+1, fun n => by rw [hpow]; nlinarith [hb n, sq_nonneg (‖(S^n) x‖ - 1)]⟩
  have h1 : r⁻¹ * ‖T x‖ ≤ ‖x‖ := by simpa [S, norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hf
  simpa [mul_comm] using (inv_mul_le_iff₀ hr).mp h1

end TruthMines.Core.OperatorTheory.OsterwalderSchrader
