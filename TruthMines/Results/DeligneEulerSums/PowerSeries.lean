module

public import TruthMines.Results.DeligneEulerSums.Indices
public import TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogDeriv
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Complex endpoint power series

The Taylor coefficients are the ordinary binary coefficients of the
Hoffman expansion at parameter one. Evaluating them at a complex endpoint
changes the sign or phase according to the *outermost summation variable*.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums.Expansion

open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Confluence
open Filter Topology Finset Metric

variable {b : Bool} {w : List Bool} {z : ℂ} {r : ℝ}

def coeff (w : List Bool) (n : ℕ) : ℂ := f 1 (w.map aux) n
def grad (w : List Bool) (n : ℕ) : ℂ := (n+1 : ℂ) * coeff w (n+1)
def value (w : List Bool) (z : ℂ) : ℂ := ∑' n, coeff w n * z^n
def gradient (w : List Bool) (z : ℂ) : ℂ := ∑' n, grad w n * z^n

@[simp] theorem coeff_zero (w) : coeff w 0 = if w = [] then 1 else 0 := by
  cases w <;> simp [coeff]

theorem bound (w) (n) : ‖coeff w n‖ ≤ major w.length n := by
  simpa [coeff] using abs_f_le (by simp : (1:ℝ) ∈ Set.Icc 0 1) (w.map aux) n

theorem uniform (w) (n) : ‖coeff w n‖ ≤ 4^w.length := by
  apply (bound _ _).trans
  exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (by simp))

theorem summable (w) (hz : ‖z‖ < 1) : Summable fun n => coeff w n * z^n := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left (4^w.length))
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (uniform w n) (by positivity)

theorem major_grad (w : List Bool) (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun n : ℕ => ((n:ℝ)+1) * (4^w.length) * r^n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hr] : ‖r‖ < 1)
  convert (h.add (summable_geometric_of_lt_one hr hr')).mul_left (4^w.length) using 1
  ext n
  simp only [pow_one]
  ring

theorem grad_bound (w : List Bool) (n : ℕ) (hz : ‖z‖ ≤ r) :
    ‖grad w n * z^n‖ ≤ ((n:ℝ)+1) * (4^w.length) * r^n := by
  rw [grad, norm_mul, norm_mul, norm_pow, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  gcongr
  exact uniform _ _

theorem summable_grad (w) (hz : ‖z‖ < 1) : Summable fun n => grad w n * z^n :=
  Summable.of_norm_bounded (major_grad w (norm_nonneg _) hz) fun n => grad_bound _ n le_rfl

theorem deriv (w) (hz : ‖z‖ < 1) : HasDerivAt (value w) (gradient w z) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  have h0 := (norm_nonneg _).trans_lt hzr
  let g (n : ℕ) (z : ℂ) := coeff w (n+1) * z^(n+1)
  let d (n : ℕ) (z : ℂ) := grad w n * z^n
  have hg (n : ℕ) (y : ℂ) (_ : y ∈ ball (0:ℂ) r) : HasDerivAt (g n) (d n y) y := by
    unfold g d grad
    convert ((hasDerivAt_id' y).pow (n+1)).const_mul (coeff w (n+1)) using 1
    simp
    ring
  have hd := hasDerivAt_tsum_of_isPreconnected (major_grad w h0.le hr)
    isOpen_ball (convex_ball (0:ℂ) r).isPreconnected hg
    (fun n y hy => grad_bound w n (by simpa using (mem_ball_zero_iff.mp hy).le))
    (mem_ball_self h0) (by simp [g]) (mem_ball_zero_iff.mpr hzr)
  apply (hd.add_const (coeff w 0)).congr_of_eventuallyEq
  filter_upwards [isOpen_lt continuous_norm (continuous_const (y := (1:ℝ))) |>.mem_nhds hz]
    with y hy
  rw [value, (summable w hy).tsum_eq_zero_add]
  simp [g, add_comm]

/-- Coefficient recurrence for the differential equation. -/
theorem step (h : (b::w).getLast? ≠ some false) (n : ℕ) :
    (n:ℂ) * coeff (b::w) n - (if b then 1 else 0) * grad (b::w) n = coeff w n := by
  have hs := congrFun (step_f (one_ne_zero : (1:ℝ) ≠ 0) (legal_aux h).ok) n
  have he := congrArg Complex.ofReal hs
  cases b <;> simpa [grad, coeff, step_apply, dz, pole, aux] using he

theorem equation (h : (b::w).getLast? ≠ some false) (hz : ‖z‖ < 1) :
    (z - if b then 1 else 0) * gradient (b::w) z = value w z := by
  let u := b::w
  have hd : HasSum (fun n => grad u n * z^n) (gradient u z) := (summable_grad u hz).hasSum
  have hx : HasSum (fun n : ℕ => (n:ℂ) * coeff u n * z^n) (z * gradient u z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add_one]
    convert hd.mul_left z using 1
    ext n
    rw [grad, pow_succ]
    ring
  have he := hx.sub (hd.mul_left (if b then (1:ℂ) else 0))
  rw [sub_mul]
  symm
  unfold value
  apply HasSum.tsum_eq
  exact he.congr_fun (fun n => by rw [← mul_assoc, ← sub_mul, step h])

end TruthMines.Results.DeligneEulerSums.Expansion
