module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform sums of truncated nonnegative distances

The geometric weights give summable bounds, so Mathlib's uniform series
and Tannery theorems apply directly. Truncation never changes the
distinction between a zero and a positive distance.
-/

@[expose] public noncomputable section
open Filter
open scoped Topology
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A convergent weighted sum of the distances truncated at one. -/
def distanceSum (d : ℕ → ℝ) : ℝ :=
  ∑' n, (1/2 : ℝ)^n * min 1 (d n)

private theorem weight_summable : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
  summable_geometric_of_norm_lt_one (by norm_num)

private theorem term_nonneg {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (n : ℕ) :
    0 ≤ (1/2 : ℝ)^n * min 1 (d n) :=
  mul_nonneg (by positivity) (le_min (by norm_num) (hd n))

private theorem term_bound {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (n : ℕ) :
    ‖(1/2 : ℝ)^n * min 1 (d n)‖ ≤ (1/2 : ℝ)^n := by
  rw [Real.norm_of_nonneg (term_nonneg hd n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (d n))
    (by positivity : 0 ≤ (1/2 : ℝ)^n)

private theorem term_summable {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) :
    Summable (fun n => (1/2 : ℝ)^n * min 1 (d n)) :=
  weight_summable.of_norm_bounded (term_bound hd)

/-- The sum is positive as soon as any one of the genuine distances
is positive. -/
theorem distanceSum_pos {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    {i : ℕ} (hi : 0 < d i) : 0 < distanceSum d :=
  (term_summable hd).tsum_pos (term_nonneg hd) i
    (mul_pos (by positivity) (lt_min (by norm_num) hi))

/-- The sum respects all coordinatewise increases of distance. -/
theorem distanceSum_mono {d e : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (h : ∀ n, d n ≤ e n) : distanceSum d ≤ distanceSum e := by
  have he : ∀ n, 0 ≤ e n := fun n => (hd n).trans (h n)
  exact (term_summable hd).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (min_le_min le_rfl (h n)) (by positivity))
    (term_summable he)

/-- If the entire family increases and some distance changes from zero
to positive, the sum increases strictly even with truncation. -/
theorem distanceSum_strict {d e : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (h : ∀ n, d n ≤ e n) {i : ℕ} (zero : d i = 0) (positive : 0 < e i) :
    distanceSum d < distanceSum e := by
  have he : ∀ n, 0 ≤ e n := fun n => (hd n).trans (h n)
  refine (term_summable hd).tsum_lt_tsum (i := i)
    (fun n => mul_le_mul_of_nonneg_left (min_le_min le_rfl (h n)) (by positivity)) ?_ (term_summable he)
  rw [zero,min_eq_right (by norm_num : (0:ℝ) ≤ 1),mul_zero]
  exact mul_pos (by positivity) (lt_min (by norm_num) positive)

/-- Joint continuity follows from the geometric uniform bound. -/
theorem distanceSum_continuous {X : Type*} [TopologicalSpace X] {d : ℕ → X → ℝ}
    (cd : ∀ n, Continuous (d n)) (hd : ∀ n x, 0 ≤ d n x) :
    Continuous (fun x => distanceSum (fun n => d n x)) :=
  continuous_tsum (fun n => continuous_const.mul (continuous_const.min (cd n)))
    weight_summable (fun n x => term_bound (fun n => hd n x) n)

/-- If every distance vanishes eventually along a filter, the bounded
weighted sum tends to zero. There is no uniform vanishing index
assumption. -/
theorem distanceSum_tendsto_zero {X : Type*} {l : Filter X} {d : X → ℕ → ℝ}
    (hd : ∀ x n, 0 ≤ d x n) (hz : ∀ n, ∀ᶠ x in l, d x n = 0) :
    Tendsto (fun x => distanceSum (d x)) l (𝓝 0) := by
  have lim (n : ℕ) : Tendsto (fun x => (1/2 : ℝ)^n * min 1 (d x n)) l (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hz n] with x hx
    simp [hx]
  have h := tendsto_tsum_of_dominated_convergence (f := fun x n => (1/2 : ℝ)^n * min 1 (d x n))
    (g := fun _ => (0:ℝ)) weight_summable lim
    (Eventually.of_forall fun x n => term_bound (hd x) n)
  simpa only [tsum_zero,distanceSum] using h

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
