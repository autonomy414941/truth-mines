import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Doubling a stress correlation

The statements separate the polynomial identities used in the Lorentz calculation,
the midplane estimate after spatial integration, and the scalar iteration. In
particular, the recurrence and the smallness condition are input hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace StressDoubling
open Real Filter Topology

/-- The two transverse spectral weights with independent nonnegative densities.
The light-cone weight has the same ratio of row norm to total norm at x = 1. -/
theorem polarization_bound {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ 1) :
    0 ≤ (1 - 5*x) * (a*(3 - 2*x + 3*x^2) + b*(5 - 10*x/3 + x^2)) +
        8 * (a*(x + x^2) + b*(5*x/3 - x^2/3)) := by
  have h : 0 ≤ 1 - x := sub_nonneg.mpr hx
  have h₁ : 0 ≤ 3 - 6*x + 15*x^2 := by nlinarith [sq_nonneg (5*x - 1)]
  convert add_nonneg (mul_nonneg (mul_nonneg ha h) h₁)
    (mul_nonneg (mul_nonneg hb (by norm_num : (0:ℝ) ≤ 5)) (pow_nonneg h 3)) using 1
  ring

/-- The coefficient after bounding the integrated flux. Here v and w are the
positive square roots of the stress two-point functions at lengths t and 2t. -/
theorem flux_step {t v w K : ℝ} (hw : 0 < w)
    (h : 6*w^2 ≤ (π^2/32) * K * (2*t)^4 * w * v^2) :
    (2*t)^4 * w ≤ (4*π^2/3)*K*(t^4 * v)^2 := by
  apply le_of_mul_le_mul_left _ hw
  linear_combination (8/3 * t^4) * h

/-- A loss that grows geometrically in the step number is polynomial in length. -/
theorem geometric_loss {A q : ℝ} {x : ℕ → ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hx : ∀ n, 0 ≤ x n)
    (h : ∀ n, x (n+1) ≤ A * q^n * (x n)^2) (n : ℕ) :
    A * q^(n+1) * x n ≤ (A*q*x 0)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ A * q^(n+1+1) * (A*q^n*(x n)^2) :=
        mul_le_mul_of_nonneg_left (h n) (by positivity)
      _ = (A * q^(n+1) * x n)^2 := by ring
      _ ≤ ((A*q*x 0)^(2^n))^2 :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (hx n)) ih _
      _ = _ := by rw [← pow_mul, pow_succ 2 n]

/-- Arbitrary nonconstant losses with an upper bound on their finite discounted sums. -/
theorem log_budget {x K : ℕ → ℝ} (hx : ∀ n, 0 < x n) (hK : ∀ n, 0 < K n)
    (h : ∀ n, x (n+1) ≤ K n * x n ^ 2) (n : ℕ) :
    log (x n) ≤ 2^n * (log (x 0) +
      ∑ i ∈ Finset.range n, log (K i) / 2^(i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlog := log_le_log (hx _) (h n)
    rw [log_mul (hK n).ne' (pow_ne_zero _ (hx n).ne'), log_pow] at hlog
    push_cast at hlog
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, mul_div_cancel₀ _ (by positivity),
      pow_succ]
    linarith

/-- If the discounted logarithmic losses leave a positive margin c, the
observable at the nth doubled separation is bounded by exp(-c * 2^n). -/
theorem budget_decay {x K : ℕ → ℝ} {c : ℝ}
    (hx : ∀ n, 0 < x n) (hK : ∀ n, 0 < K n)
    (h : ∀ n, x (n+1) ≤ K n * x n ^ 2)
    (hb : ∀ n, log (x 0) + (∑ i ∈ Finset.range n, log (K i) / 2^(i+1)) ≤ -c)
    (n : ℕ) : x n ≤ exp (-c * 2^n) := by
  rw [← log_le_iff_le_exp (hx _)]
  apply (log_budget hx hK h n).trans
  rw [mul_comm (-c)]
  exact mul_le_mul_of_nonneg_left (hb n) (by positivity)

/-- Lower exponential bands test the physical rate. This separate comparison
avoids assuming a point in the support has nonzero spectral weight. -/
theorem detected_rate {x : ℕ → ℝ} {a b C D : ℝ}
    (hp : 0 < D) (hu : ∀ n, x n ≤ C * exp (-a * 2^n))
    (hl : ∀ n, D * exp (-b * 2^n) ≤ x n) :
    a ≤ b := by
  by_contra! h
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hn : Tendsto (fun n : ℕ => (b-a)*2^n) atTop atBot :=
    hpow.const_mul_atTop_of_neg (by linarith : b-a < 0)
  have ht : Tendsto (fun n : ℕ => C * exp ((b-a)*2^n)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp hn).const_mul C
  apply (not_le_of_gt hp)
  apply ge_of_tendsto ht
  filter_upwards with n
  apply le_of_mul_le_mul_right _ (exp_pos (-b*2^n))
  calc
    _ ≤ _ := (hl n).trans (hu n)
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

/-- Finite scalar reduction of the sharp quadratic Wick estimate. The weights
h are sums of squared matrix entries and the diagonal bound is 3/2. -/
theorem quadratic_weight {ι : Type*} [Fintype ι] (h : ι → ι → ℝ) (u : ι → ℝ)
    (hh : ∀ i j, 0 ≤ h i j) (hu : ∀ i, 0 ≤ u i)
    (hd : ∀ i, 3/2 ≤ h i i) :
    (∑ i, ∑ j, h i j * (u i)^2 * (u j)^2) ≤
      2/3 * (∑ i, ∑ j, h i j * u i * u j)^2 := by
  let Q := ∑ i, ∑ j, h i j * u i * u j
  have hz (i j) : 0 ≤ h i j * u i * u j :=
    mul_nonneg (mul_nonneg (hh i j) (hu i)) (hu j)
  have hs (i : ι) : u i ^ 2 ≤ (2/3) * Q := by
    have h₁ : h i i * u i * u i ≤ ∑ j, h i j * u i * u j :=
      Finset.single_le_sum (f := fun j => h i j * u i * u j)
        (fun j _ => hz i j) (Finset.mem_univ i)
    have h₂ : (∑ j, h i j * u i * u j) ≤ Q :=
      Finset.single_le_sum (f := fun i => ∑ j, h i j * u i * u j)
        (fun k _ => Finset.sum_nonneg (fun j _ => hz k j)) (Finset.mem_univ i)
    have h₃ := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (u i))
    linarith
  have hc (i j : ι) : u i * u j ≤ (2/3) * Q := by
    linarith [hs i, hs j, sq_nonneg (u i-u j)]
  calc
    _ ≤ ∑ i, ∑ j, (h i j * u i * u j) * (2/3 * Q) := by
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      exact (show h i j * u i ^ 2 * u j ^ 2 = h i j * u i * u j * (u i * u j)
        by ring).le.trans (mul_le_mul_of_nonneg_left (hc i j) (hz i j))
    _ = _ := by simp only [← Finset.sum_mul]; unfold Q; ring

/-- Quantitative scalar gap criterion. At separation s * 2^n, a band below
energy b in the summed stress spectral measure would give the lower bound hl,
with x n equal to t^4 times the square root of that two-point function.
Here A already includes the spatial-integration coefficient. -/
theorem band_threshold {x : ℕ → ℝ} {A q s b D : ℝ}
    (hs : 0 < s) (hA : 0 < A) (hq : 1 ≤ q) (hx : ∀ n, 0 < x n)
    (h : ∀ n, x (n+1) ≤ A * q^n * (x n)^2)
    (hp : 0 < D) (hl : ∀ n, D * exp (-(s*b/2) * 2^n) ≤ x n) :
    -2 * log (A*q*x 0)/s ≤ b := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hxp : 0 < A*q*x 0 := mul_pos (mul_pos hA hqp) (hx _)
  have hu (n : ℕ) : x n ≤ A⁻¹ * exp (-(-log (A*q*x 0)) * 2^n) := by
    rw [neg_neg, inv_mul_eq_div, le_div_iff₀ hA, mul_comm (x n)]
    calc
      _ ≤ A * q^(n+1) * x n := by
        have hv := one_le_pow₀ hq (n := n+1)
        have hm := mul_le_mul_of_nonneg_left hv hA.le
        rw [mul_one] at hm
        exact mul_le_mul_of_nonneg_right hm (hx n).le
      _ ≤ (A*q*x 0)^(2^n) := geometric_loss hA.le hqp.le (fun k => (hx k).le) h n
      _ = _ := by
        have ht := exp_nat_mul (log (A*q*x 0)) (2^n)
        rw [exp_log hxp] at ht
        push_cast at ht
        rw [mul_comm (log _) _, ht]
  have hr := detected_rate hp hu hl
  rw [div_le_iff₀ hs]
  linarith

end StressDoubling
