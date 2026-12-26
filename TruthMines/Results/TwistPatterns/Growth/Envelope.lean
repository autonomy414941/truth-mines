module

public import TruthMines.Results.TwistPatterns.Growth.Gamma
public import TruthMines.Results.TwistPatterns.Arch.Gamma
public import TruthMines.Results.TwistPatterns.Arch.Decay

/-! # A common bound in vertical strips of varying width -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Growth

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Finset

def V (n L : ℕ) : ℝ := L + n + 5
def cost (n L : ℕ) (i : Twist) :=
  coeff (Real.log i.q * n) + n * gammaCost (V n L)

variable {R : ℝ} {n L : ℕ}

lemma factors_le (hL : 2 ≤ (L : ℝ)) (hn : 1 ≤ n) {w : ℂ} (hw : 0 < w.re)
    (hR : 0 ≤ R) (hb : w.re ≤ 1 + R) :
    ‖factors n L w‖ ≤ Real.exp (n * gammaCost (V n L) * scale R) * (1 + w.im ^ 2)⁻¹ := by
  let x := gammaCost (V n L) * scale R
  let y := (1 + w.im ^ 2)⁻¹
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := by
    rw [show y = 1 / (1 + w.im ^ 2) by simp [y], div_le_one (by positivity)]
    linarith [sq_nonneg w.im]
  have hf (j : ℕ) (hj : j ∈ range n) :
      ‖Gammaℂ (w + (shift L j : ℂ))‖ ≤ Real.exp x * y := by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hj).le
    have h₁ : 1 ≤ (w + (shift L j : ℂ)).re := by
      simp only [add_re, ofReal_re, shift]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have h₂ : (w + (shift L j : ℂ)).re + 2 ≤ V n L + R := by
      simp only [add_re, ofReal_re, shift, V]
      linarith
    have h := gamma_line h₁ h₂
    rw [add_im, ofReal_im, add_zero] at h
    have hv : 1 ≤ V n L := by unfold V; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (gamma_exp hv hR)) hy)
  rw [factors, norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) hf).trans ?_
  rw [prod_const, card_range, mul_pow, ← Real.exp_nat_mul, mul_assoc (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hy hy' (by omega)) (Real.exp_pos _).le

lemma conductor_le (n : ℕ) (i : Twist) {w : ℂ}
    (hR : 0 ≤ R) (hb : w.re ≤ 1 + R) :
    ‖conductor n i w‖ ≤ Real.exp (coeff (Real.log i.q * n) * scale R) := by
  rw [conductor, Complex.norm_natCast_cpow_of_pos i.pos, mul_re, natCast_re, natCast_im,
    zero_mul, sub_zero, Real.rpow_def_of_pos (q_pos i), ← mul_assoc]
  have hlog := Real.log_nonneg (q_one i)
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hb (by positivity)).trans
    (affine_le _ hR))

lemma G_le (hL : 2 ≤ (L : ℝ)) (hn : 1 ≤ n) (i : Twist) {w : ℂ} (hw : 0 < w.re)
    (hR : 0 ≤ R) (hb : w.re ≤ 1 + R) :
    ‖G n L i w‖ ≤ Real.exp (cost n L i * scale R) * (1 + w.im ^ 2)⁻¹ := by
  rw [G, Pi.mul_apply, norm_mul, cost, add_mul, Real.exp_add, mul_assoc]
  exact mul_le_mul (conductor_le n i hR hb) (factors_le hL hn hw hR hb) (norm_nonneg _)
    (Real.exp_pos _).le

def preFactor (L : ℕ) (i : Twist) :=
  2 * Real.exp (Cth (1 / 6)) * i.q * (L + (1 : ℝ))

lemma preFactor_pos (L : ℕ) (i : Twist) : 0 < preFactor L i := by
  have := q_pos i
  unfold preFactor; positivity

lemma shift_weight (hL : 2 ≤ (L : ℝ)) (i : Twist) (t : ℝ) :
    Real.exp (Cth (1 / 6) + 1 / 8 * ℓ L i t) * (1 + t ^ 2)⁻¹ ≤
      Real.exp (Cth (1 / 6)) * i.q * (L + (1 : ℝ)) := by
  have hq := q_pos i
  have hl : 0 ≤ ℓ L i t := le_trans (Real.log_nonneg (by linarith : (1 : ℝ) ≤ L))
    (ℓ_lower hL i t)
  have he : Real.exp (1 / 8 * ℓ L i t) ≤ (i.q : ℝ) * (L + |t|) := by
    apply (Real.exp_le_exp.mpr (by linarith : 1 / 8 * ℓ L i t ≤ ℓ L i t)).trans_eq
    exact Real.exp_log (by positivity)
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hb : (L + |t|) * (1 + t ^ 2)⁻¹ ≤ L + (1 : ℝ) := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sq_nonneg t)]
  rw [Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    (by positivity : 0 ≤ (1 + t ^ 2)⁻¹)).trans ?_
  rw [← mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end TruthMines.Results.TwistPatterns.Growth
