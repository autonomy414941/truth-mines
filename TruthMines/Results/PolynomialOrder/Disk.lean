module

public import TruthMines.Results.PolynomialOrder.Statement
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical
namespace TruthMines.Results.PolynomialOrder

/-!
## A disk estimate independent of degree

For a polynomial bounded by M on the circle of radius t, each distinct
root in [0,u], with u < t, costs a factor of at most u/t at any point
of [0,u]. Reflect one linear factor at a time across the circle.
-/

theorem on_circle (p : ℝ[X]) (h : ∀ i, 0 ≤ p.coeff i) (t : ℝ) :
    Bounded p t (p.eval t) := by
  intro z hz
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h i), norm_pow, hz]

theorem Bounded.inside {t M x : ℝ} {p : ℝ[X]} (hp : Bounded p t M)
    (hx : 0 ≤ x) (hxt : x < t) : |p.eval x| ≤ M := by
  have ht := hx.trans_lt hxt
  have hd := (p.differentiable_aeval (𝕜 := ℂ)).diffContOnCl (s := Metric.ball (0 : ℂ) t)
  have he : ‖aeval (x : ℂ) p‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
    · rw [frontier_ball 0 ht.ne']
      intro z hz
      exact hp z (by simpa [Metric.mem_sphere] using hz)
    · apply subset_closure
      simpa [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using hxt
  have hh : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
    exact eval₂_at_apply (algebraMap ℝ ℂ) x
  simpa only [hh, Complex.norm_real, Real.norm_eq_abs] using he

theorem reflect_circle {t : ℝ} (ht : 0 < t) (y : ℝ) (z : ℂ) (hz : ‖z‖ = t) :
    ‖(t : ℂ) ^ 2 - y * z‖ = t * ‖z - y‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
  have hn := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at hn
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
  linear_combination (t ^ 2 - y ^ 2) * hn

theorem interval_ratio {t u x y : ℝ} (hxt : 0 ≤ x) (hxu : x ≤ u)
    (hyt : 0 ≤ y) (hyu : y ≤ u) (hut : u < t) :
    t ^ 2 * |x - y| ≤ u * |t ^ 2 - y * x| := by
  have hu := hxt.trans hxu
  have ht := hu.trans_lt hut
  have hx : u * x ≤ t ^ 2 := by rw [sq]; exact mul_le_mul hut.le (hxu.trans hut.le) hxt ht.le
  have hy : u * y ≤ t ^ 2 := by rw [sq]; exact mul_le_mul hut.le (hyu.trans hut.le) hyt ht.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self (t ^ 2 - y * x)) hu)
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left hxu (sq_nonneg t),
      mul_le_mul_of_nonneg_left hx hyt]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left hyu (sq_nonneg t),
      mul_le_mul_of_nonneg_left hy hxt]

theorem root_bound {t u x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hut : u < t)
    (s : Finset ℝ) {p : ℝ[X]} {M : ℝ} (hb : Bounded p t M)
    (hs : ∀ y ∈ s, y ∈ Set.Icc 0 u ∧ p.eval y = 0) :
    |p.eval x| ≤ (u / t) ^ s.card * M := by
  have hu := hx.trans hxu
  have ht := hu.trans_lt hut
  induction s using Finset.induction_on generalizing p M with
  | empty => simpa using hb.inside hx (hxu.trans_lt hut)
  | @insert y s hy ih =>
    obtain ⟨⟨hy₀, hyu⟩, he⟩ := hs y (mem_insert_self _ _)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot y from he)
    let r := (C (t ^ 2) - C y * X) * q
    have hr : Bounded r t (t * M) := by
      intro z hz
      specialize hb z hz
      simp only [r, map_mul, map_sub, aeval_C, aeval_X,
        Complex.coe_algebraMap, Complex.ofReal_pow, norm_mul] at hb ⊢
      rw [reflect_circle ht y z hz, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb ht.le
    have hz (w : ℝ) (hw : w ∈ s) : w ∈ Set.Icc 0 u ∧ r.eval w = 0 := by
      obtain ⟨hw', hr'⟩ := hs w (mem_insert_of_mem hw)
      have hn : w ≠ y := by rintro rfl; exact hy hw
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hr'
      have hq := (mul_eq_zero.mp hr').resolve_left (sub_ne_zero.mpr hn)
      exact ⟨hw', by simp [r, hq]⟩
    have h₁ := ih hr hz
    have h₂ : t ^ 2 * |((X - C y) * q).eval x| ≤ u * |r.eval x| := by
      simp only [r, eval_mul, eval_sub, eval_X, eval_C, abs_mul (x - y),
        abs_mul (t ^ 2 - y * x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (interval_ratio hx hxu hy₀ hyu hut) (abs_nonneg _)
    rw [card_insert_of_notMem hy, pow_succ]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    apply (h₂.trans (mul_le_mul_of_nonneg_left h₁ hu)).trans_eq
    field_simp

end TruthMines.Results.PolynomialOrder
