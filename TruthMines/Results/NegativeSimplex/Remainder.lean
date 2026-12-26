module

public import TruthMines.Results.NegativeSimplex.Concentration

/-!
# An exponential remainder controlled on the scale of the maximum
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Finset

/-- Dominate all orders starting from degree two by one fixed exponential moment. -/
theorem exp_remainder {u z s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : s ≤ 1) (hz : |z| ≤ s*u) :
    exp z ≤ 1 + z + s^2*exp u := by
  have H (x : ℝ) : HasSum (fun n : ℕ => x^n / n.factorial) (exp x) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h (x : ℝ) : HasSum (fun n : ℕ => x^(n+2) / (n+2).factorial) (exp x - (1+x)) := by
    simpa [sum_range_succ] using (hasSum_nat_add_iff' 2).mpr (H x)
  have he (n : ℕ) : z^(n+2) ≤ s^2 * u^(n+2) := by
    calc
      _ ≤ |z|^(n+2) := by rw [← abs_pow]; exact le_abs_self _
      _ ≤ (s*u)^(n+2) := pow_le_pow_left₀ (abs_nonneg _) hz _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs hs' (by omega)) (by positivity)
  have hh := hasSum_le (fun n => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (he n) (by positivity)) (h z) ((h u).mul_left (s^2))
  linarith [sq_nonneg s, mul_nonneg (sq_nonneg s) hu]

theorem rate_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/107) :
    t ≤ rate t ∧ rate t ≤ 11/10 * t := by
  have h : 0 < 1-t := by linarith
  rw [rate, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith

private theorem abs_pair {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    |x*y-a^2| ≤ size a x + size a y := by
  rw [show x*y-a^2 = a*(x-a) + a*(y-a) + (x-a)*(y-a) by ring]
  refine (abs_add_le ..).trans ((add_le_add_left (abs_add_le ..) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha]
  unfold size
  linarith [sq_nonneg (|x-a|-|y-a|), sq_abs (x-a), sq_abs (y-a)]

private theorem abs_square {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |x^2-a^2| ≤ 2 * size a x := by
  simpa [sq, two_mul] using abs_pair ha x x

def deviation (a t : ℝ) (z : ℝ × ℝ) := energy t z.1 z.2 + rate t * a^2

theorem deviation_abs {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 1/107) (x y : ℝ) :
    |deviation a t (x,y)| ≤ rate t * (size a x + size a y) := by
  let d := 2*(1-t^2)
  have hd : 0 < d := by unfold d; nlinarith
  have ht' : 0 < 1-t := by linarith
  have he : rate t * d = 2*t+2*t^2 := by
    unfold rate d
    field_simp
    ring
  have hh : deviation a t (x,y) * d =
      -(2*t*(x*y-a^2) + t^2*((x^2-a^2)+(y^2-a^2))) := by
    unfold deviation energy
    rw [add_mul, mul_right_comm (rate t), he, div_mul_cancel₀ _ hd.ne']
    simp only [Real.inner_apply, norm_eq_abs, sq_abs]
    ring
  apply le_of_mul_le_mul_right _ hd
  rw [mul_right_comm (rate t), he, ← abs_of_pos hd, ← abs_mul, hh, abs_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul (t^2), abs_of_nonneg (by positivity : 0 ≤ 2*t), abs_of_nonneg (sq_nonneg t)]
  have hs := (abs_add_le (x^2-a^2) (y^2-a^2)).trans (add_le_add (abs_square ha x)
    (abs_square ha y))
  linarith only [mul_le_mul_of_nonneg_left (abs_pair ha x y) ht,
    mul_le_mul_of_nonneg_left hs (sq_nonneg t)]

theorem deviation_exp {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 1/107) (z : ℝ × ℝ) :
    exp (deviation a t z) ≤ 1 + deviation a t z +
      44*t^2*(exp (size a z.1/6)*exp (size a z.2/6)) := by
  have hr := rate_bounds ht hu
  have hh := exp_remainder (u := size a z.1/6 + size a z.2/6) (s := 6*rate t)
    (add_nonneg (by linarith [size_nonneg ha z.1]) (by linarith [size_nonneg ha z.2]))
    (by linarith) (by linarith) (show |deviation a t z| ≤ _ by
      exact (deviation_abs ha ht hu z.1 z.2).trans_eq (by ring))
  rw [exp_add] at hh
  exact hh.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t] : (6*rate t)^2 ≤ 44*t^2)
      (by positivity)) _)

theorem energy_scalar {t : ℝ} (ht : t^2 < 1) (x y : ℝ) :
    energy t x y ≤ -rate t * (x*y) := by
  have hp := sub_pos.mpr ht
  have hh : 0 < 1-t := by nlinarith
  simp only [energy, Real.inner_apply, norm_eq_abs, sq_abs]
  calc
    _ ≤ -(2*t*(x*y) + t^2*(2*(x*y))) / (2*(1-t^2)) := by
      exact div_le_div_of_nonneg_right
        (neg_le_neg (add_le_add_right (mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg t)) _)) (by positivity)
    _ = _ := by unfold rate; field_simp; ring

theorem scalar_normalizer {t : ℝ} (ht : t^2 < 1) :
    (normalizer ℝ t)⁻¹ ≤ exp (fee t / 4) := by
  have h : (∫ x, ‖x‖^2 ∂stdGaussian ℝ) = 1 := by
    simpa [Real.inner_apply, sq, sq_abs] using pair_mean (1:ℝ) 1
  have hi := IsGaussian.memLp_two_id (μ := stdGaussian ℝ) |>.norm.integrable_sq
  have he := exp_average (((show Integrable (fun x : ℝ => ‖x‖^2) (stdGaussian ℝ) from hi).const_mul
    (t^2)).neg.div_const (2*(1-t^2))) (radial_int ht)
  simp only [Pi.neg_apply] at he
  rw [integral_div, integral_neg, integral_const_mul, h, mul_one] at he
  rw [← inv_inv (exp _), inv_le_inv₀ (normalizer_pos ht) (by positivity), ← exp_neg]
  have hw : -(fee t/4) = -(t^2)/(2*(1-t^2)) := by
    have := sub_pos.mpr ht
    unfold fee
    field_simp
    ring
  rw [hw]
  exact he
