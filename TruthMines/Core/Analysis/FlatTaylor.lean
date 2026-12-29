/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Taylor jets and quantitative bounds for flat curves

Zero jets give finite-order norm bounds on a compact interval, and
all-order power control of a smooth curve forces every jet to vanish.
-/

@[expose] public section
noncomputable section
open Filter Set Real Asymptotics
open scoped ContDiff Topology

namespace TruthMines.Core.Analysis.FlatTaylor

/-- Every ordinary derivative of a real-parameter curve vanishes at zero. -/
def IsFlat1D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : Prop :=
  ∀ m : ℕ, iteratedDeriv m f 0 = 0

/-- The Taylor mean-remainder estimate with all lower-order jets zero.
This form uses ordinary derivatives and is uniform in the upper
evaluation point inside the interval of derivative control. -/
theorem norm_le_mul_pow_of_zero_jets {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {n : ℕ} {R C x : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hf : ContDiff ℝ (n+1) f) (hx : x ∈ Icc 0 R)
    (hzero : ∀ j ≤ n, iteratedDeriv j f 0 = 0)
    (hbound : ∀ y ∈ Icc 0 R, ‖iteratedDeriv (n+1) f y‖ ≤ C) :
    ‖f x‖ ≤ C * x^(n+1) := by
  have hu := uniqueDiffOn_Icc hR
  have hTaylor : taylorWithinEval f n (Icc 0 R) 0 x = 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.of_le (by exact_mod_cast hj'.trans (Nat.le_succ n))).contDiffAt)
      (left_mem_Icc.mpr hR.le)]
    rw [hzero j hj', smul_zero]
  have hWithin : ∀ y ∈ Icc 0 R,
      ‖iteratedDerivWithin (n+1) f (Icc 0 R) y‖ ≤ C := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hy]
    exact hbound y hy
  have hRem := taylor_mean_remainder_bound hR.le hf.contDiffOn hx hWithin
  rw [hTaylor, sub_zero, sub_zero] at hRem
  have hFac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact hRem.trans (div_le_self (mul_nonneg hC (pow_nonneg hx.1 _)) hFac)

/-- A smooth curve with an all-order asymptotic power bound has zero Taylor jets. -/
theorem isFlat1D_of_isBigO_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (h : ∀ n : ℕ, f =O[𝓝 (0 : ℝ)] fun r => r ^ n) :
    IsFlat1D f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := iteratedDeriv n f 0
    have ht := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := n) (hf.of_le (by simp))
    simp only [sub_zero] at ht
    have hpoly : (fun r => taylorWithinEval f n univ 0 r) =
        fun r => ((n.factorial : ℝ)⁻¹ * r ^ n) • q := by
      funext r
      rw [taylor_within_apply, Finset.sum_range_succ]
      simp only [iteratedDerivWithin_univ, sub_zero]
      have hs : (∑ k ∈ Finset.range n,
          ((k.factorial : ℝ)⁻¹ * r ^ k) • iteratedDeriv k f 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [ih k (Finset.mem_range.mp hk), smul_zero]
      rw [hs, zero_add]
    have hsmall := (h (n+1)).trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (Nat.lt_succ_self n))
    have hpolysmall : (fun r => ((n.factorial : ℝ)⁻¹ * r ^ n) • q) =o[𝓝 0]
        fun r : ℝ => r ^ n := by
      rw [← hpoly]
      refine (hsmall.sub ht).congr_left ?_
      intro r
      simp
    change q = 0
    by_contra hq
    have hfac : 0 < (n.factorial : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.factorial_pos n)
    let a : ℝ := (n.factorial : ℝ)⁻¹ * ‖q‖
    have ha : 0 < a := mul_pos hfac (norm_pos_iff.mpr hq)
    have hh := hpolysmall.bound (show 0 < a/2 by positivity)
    have he : ∀ᶠ r in 𝓝[≠] (0 : ℝ), r ≠ 0 ∧
        ‖((n.factorial : ℝ)⁻¹ * r ^ n) • q‖ ≤ (a/2) * ‖r ^ n‖ := by
      filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with r hr hb
      exact ⟨by simpa using hr, hb⟩
    obtain ⟨r, hr, hb⟩ := he.exists
    have hpos : 0 < ‖r ^ n‖ := norm_pos_iff.mpr (pow_ne_zero _ hr)
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hfac.le, mul_right_comm] at hb
    change a * ‖r ^ n‖ ≤ (a/2) * ‖r ^ n‖ at hb
    have hc := le_of_mul_le_mul_right hb hpos
    linarith

end TruthMines.Core.Analysis.FlatTaylor
end
