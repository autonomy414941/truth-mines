module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Scalar Inequalities for Bipartite Strong Self-Permanent Bounds

Elementary real-analytic inequalities used in the proof of the strong self-conjugate permanent
inequality on bipartite supports:

* `log_one_add_ge_nat`: `log (1 + k) ≥ k log 2 - k (k - 1) / 2 · log (4 / 3)` for all `k : ℕ`.
* `log_four_thirds_lt`: `log (4 / 3) < 47 / 162`.
* `log_two_lt`: `log 2 < 3 / 4`.
* `row_scalar_gap`: for `0 ≤ r ≤ 1` and `0 ≤ s ≤ r ^ 2`,
  `r log 2 - (r ^ 2 - s) log (4 / 3) - log (1 + 5 r / 12 + 7 s / 12) ≥ r (1 - r) / 96 + (r ^ 2 - s) / 648`.
* `row_scalar_gap_edge`: the simplified lower bound `(r - s) / 648`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CholletBipartiteCorrelations

/-- Rational upper bound `log (4 / 3) < 47 / 162` via the cubic Taylor lower bound for `exp`. -/
theorem log_four_thirds_lt : Real.log (4 / 3 : ℝ) < 47 / 162 := by
  have hexp : ∑ i ∈ Finset.range 4, (47 / 162 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp (47 / 162 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hnum : (4 / 3 : ℝ) < ∑ i ∈ Finset.range 4, (47 / 162 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlt : (4 / 3 : ℝ) < Real.exp (47 / 162 : ℝ) := lt_of_lt_of_le hnum hexp
  calc
    Real.log (4 / 3 : ℝ) < Real.log (Real.exp (47 / 162 : ℝ)) :=
      Real.log_lt_log (by norm_num) hlt
    _ = 47 / 162 := Real.log_exp _

/-- Rational upper bound `log 2 < 3 / 4` via the quadratic Taylor lower bound for `exp`. -/
theorem log_two_lt : Real.log (2 : ℝ) < 3 / 4 := by
  have hexp : ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp (3 / 4 : ℝ) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 3
  have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 3, (3 / 4 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) := lt_of_lt_of_le hnum hexp
  calc
    Real.log (2 : ℝ) < Real.log (Real.exp (3 / 4 : ℝ)) :=
      Real.log_lt_log (by norm_num) hlt
    _ = 3 / 4 := Real.log_exp _

/-- Integer logarithmic minorant: for every natural number `k`,
`log (1 + k) ≥ k log 2 - (k (k - 1) / 2) log (4 / 3)`. -/
theorem log_one_add_ge_nat (k : ℕ) :
    (k : ℝ) * Real.log 2 - ((k : ℝ) * ((k : ℝ) - 1) / 2) * Real.log (4 / 3) ≤
      Real.log (1 + (k : ℝ)) := by
  let a : ℕ → ℝ := fun n =>
    Real.log (1 + (n : ℝ)) - (n : ℝ) * Real.log 2 +
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * Real.log (4 / 3)
  suffices h : 0 ≤ a k by
    dsimp [a] at h
    linarith
  have hd_step : ∀ n : ℕ, a (n + 1) - a n ≤ a (n + 2) - a (n + 1) := by
    intro n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hdiff : (a (n + 2) - a (n + 1)) - (a (n + 1) - a n) =
        Real.log ((4 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) / (3 * ((n : ℝ) + 2) ^ 2)) := by
      have hlog_eq :
          Real.log ((4 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) / (3 * ((n : ℝ) + 2) ^ 2)) =
          Real.log (4 / 3 : ℝ) + Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 3) -
            2 * Real.log ((n : ℝ) + 2) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) h3.ne', Real.log_mul (by norm_num) h1.ne',
          Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_div (by norm_num) (by norm_num)]
        push_cast
        ring
      rw [hlog_eq]
      dsimp only [a]
      push_cast
      have h_eq1 : (1 : ℝ) + ((n : ℝ) + 2) = (n : ℝ) + 3 := by ring
      have h_eq2 : (1 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 2 := by ring
      have h_eq3 : (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 := by ring
      rw [h_eq1, h_eq2, h_eq3]
      ring
    have hratio : (1 : ℝ) ≤ (4 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) / (3 * ((n : ℝ) + 2) ^ 2) := by
      rw [one_le_div (by positivity)]
      nlinarith
    have hnonneg : 0 ≤ (a (n + 2) - a (n + 1)) - (a (n + 1) - a n) := by
      rw [hdiff]
      exact Real.log_nonneg hratio
    linarith
  have hd_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1) - a n := by
    intro n
    induction n with
    | zero =>
      dsimp only [a]
      norm_num
    | succ m ih =>
      exact le_trans ih (hd_step m)
  induction k with
  | zero =>
    dsimp only [a]
    norm_num
  | succ m ih =>
    linarith [hd_nonneg m]

/-- Curvature bound on `[0, 1]`: `2^r - (1 + 5 r / 12 + 7 r^2 / 12) ≥ r (1 - r) / 48`. -/
theorem exp_mul_log_two_sub_quad_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r * (1 - r) / 48 ≤ Real.exp (r * Real.log 2) - (1 + 5 / 12 * r + 7 / 12 * r ^ 2) := by
  let f : ℝ → ℝ := fun x =>
    (1 + 5 / 12 * x + 7 / 12 * x ^ 2 + x * (1 - x) / 48) - Real.exp (x * Real.log 2)
  let f' : ℝ → ℝ := fun x =>
    (5 / 12 + 7 / 6 * x + (1 - 2 * x) / 48) - Real.log 2 * Real.exp (x * Real.log 2)
  let f'' : ℝ → ℝ := fun x =>
    9 / 8 - (Real.log 2) ^ 2 * Real.exp (x * Real.log 2)
  have hf1 : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hp : HasDerivAt (fun t : ℝ => 1 + 5 / 12 * t + 7 / 12 * t ^ 2 + t * (1 - t) / 48)
        (5 / 12 + 7 / 6 * x + (1 - 2 * x) / 48) x := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + 5 / 12 * t) (0 + 5 / 12 * 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul (5 / 12 : ℝ))
      have h2 : HasDerivAt (fun t : ℝ => 7 / 12 * t ^ 2) (7 / 12 * (2 * x ^ (2 - 1))) x :=
        (hasDerivAt_pow 2 x).const_mul (7 / 12 : ℝ)
      have hsub : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      have h3 : HasDerivAt (fun t : ℝ => t * (1 - t) / 48)
          ((1 * (1 - x) + x * (0 - 1)) / 48) x :=
        ((hasDerivAt_id' x).fun_mul hsub).div_const (48 : ℝ)
      have hsum := (h1.fun_add h2).fun_add h3
      convert hsum using 1
      ring
    have he : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log 2))
        (Real.log 2 * Real.exp (x * Real.log 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ => t * Real.log 2) (1 * Real.log 2) x :=
        (hasDerivAt_id' x).mul_const (Real.log 2)
      convert hlin.exp using 1
      ring
    exact hp.fun_sub he
  have hf2 : ∀ x : ℝ, HasDerivAt f' (f'' x) x := by
    intro x
    have hp : HasDerivAt (fun t : ℝ => 5 / 12 + 7 / 6 * t + (1 - 2 * t) / 48) (9 / 8) x := by
      have h1 : HasDerivAt (fun t : ℝ => (5 / 12 : ℝ) + 7 / 6 * t) (0 + 7 / 6 * 1) x :=
        (hasDerivAt_const x (5 / 12 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul (7 / 6 : ℝ))
      have hlin : HasDerivAt (fun t : ℝ => (1 : ℝ) - 2 * t) (0 - 2 * 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).const_mul (2 : ℝ))
      have hsum := h1.fun_add (hlin.div_const (48 : ℝ))
      convert hsum using 1
      norm_num
    have he : HasDerivAt (fun t : ℝ => Real.log 2 * Real.exp (t * Real.log 2))
        ((Real.log 2) ^ 2 * Real.exp (x * Real.log 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ => t * Real.log 2) (1 * Real.log 2) x :=
        (hasDerivAt_id' x).mul_const (Real.log 2)
      convert hlin.exp.const_mul (Real.log 2) using 1
      ring
    exact hp.fun_sub he
  have hderiv1 : deriv f = f' := funext fun x => (hf1 x).deriv
  have hderiv2 : deriv (deriv f) = f'' := by
    rw [hderiv1]
    exact funext fun x => (hf2 x).deriv
  have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) f := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x =>
        (hf1 x).differentiableAt.continuousAt).continuousOn
    · exact fun x _ => (hf1 x).differentiableAt.differentiableWithinAt
    · rw [hderiv1]
      exact fun x _ => (hf2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [hderiv2]
      dsimp only [f'']
      have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hlog_lt : Real.log (2 : ℝ) < 3 / 4 := log_two_lt
      have hexp_le : Real.exp (x * Real.log 2) ≤ 2 := by
        calc
          Real.exp (x * Real.log 2) ≤ Real.exp (1 * Real.log 2) :=
            Real.exp_le_exp.mpr (by nlinarith [hx.2])
          _ = 2 := by rw [one_mul, Real.exp_log (by norm_num)]
      have hsq_le : (Real.log (2 : ℝ)) ^ 2 ≤ 9 / 16 := by nlinarith
      have hprod_le : (Real.log (2 : ℝ)) ^ 2 * Real.exp (x * Real.log 2) ≤ 9 / 8 := by
        nlinarith [Real.exp_pos (x * Real.log 2)]
      linarith
  have hf0 : f 0 = 0 := by
    dsimp only [f]
    norm_num
  have hf1_val : f 1 = 0 := by
    dsimp only [f]
    have hexp2 : Real.exp (1 * Real.log (2 : ℝ)) = 2 := by
      rw [one_mul, Real.exp_log (by norm_num)]
    rw [hexp2]
    norm_num
  have hfr : f r ≤ 0 := by
    have hcomb := hconv.2 (Set.left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (sub_nonneg.mpr hr1) hr0 (by ring : (1 - r) + r = 1)
    have hpt : (1 - r) • (0 : ℝ) + r • (1 : ℝ) = r := by simp
    rw [hpt, hf0, hf1_val] at hcomb
    simpa using hcomb
  dsimp only [f] at hfr
  linarith

/-- Per-row scalar comparison at `t = 17 / 12`: for `0 ≤ r ≤ 1` and `0 ≤ s ≤ r ^ 2`,
`r log 2 - (r ^ 2 - s) log (4 / 3) - log (1 + 5 r / 12 + 7 s / 12) ≥ r (1 - r) / 96 + (r ^ 2 - s) / 648`. -/
theorem row_scalar_gap {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hsr : s ≤ r ^ 2) :
    r * (1 - r) / 96 + (r ^ 2 - s) / 648 ≤
      r * Real.log 2 - (r ^ 2 - s) * Real.log (4 / 3) -
        Real.log (1 + 5 / 12 * r + 7 / 12 * s) := by
  let h : ℝ := 1 + 5 / 12 * r + 7 / 12 * s
  let h₂ : ℝ := 1 + 5 / 12 * r + 7 / 12 * r ^ 2
  let e : ℝ := Real.exp (r * Real.log 2)
  have hh_pos : 0 < h := by dsimp [h]; nlinarith
  have hh2_pos : 0 < h₂ := by dsimp [h₂]; nlinarith
  have hh2_le : h₂ ≤ 2 := by dsimp [h₂]; nlinarith
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 2 := by
    have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    calc
      e = Real.exp (r * Real.log 2) := rfl
      _ ≤ Real.exp (1 * Real.log 2) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 2 := by rw [one_mul, Real.exp_log (by norm_num)]
  -- Step 1: variation in `s` from `r ^ 2` down to `s`
  have hs_step : (r ^ 2 - s) / 648 ≤
      (Real.log h₂ - Real.log h) - (r ^ 2 - s) * Real.log (4 / 3) := by
    have hlog_ratio := Real.log_le_sub_one_of_pos (div_pos hh_pos hh2_pos)
    rw [Real.log_div hh_pos.ne' hh2_pos.ne'] at hlog_ratio
    have hsub_eq : h / h₂ - 1 = -((7 / 12 * (r ^ 2 - s)) / h₂) := by
      dsimp [h, h₂]
      field_simp [hh2_pos.ne']
      ring
    have hinv_le : (7 / 12 * (r ^ 2 - s)) / 2 ≤ (7 / 12 * (r ^ 2 - s)) / h₂ := by
      have hnum_nonneg : 0 ≤ 7 / 12 * (r ^ 2 - s) := by nlinarith
      exact div_le_div_of_nonneg_left hnum_nonneg hh2_pos hh2_le
    have hlog_diff : 7 / 24 * (r ^ 2 - s) ≤ Real.log h₂ - Real.log h := by
      linarith [hlog_ratio, hsub_eq, hinv_le]
    have h43 : Real.log (4 / 3 : ℝ) ≤ 47 / 162 := le_of_lt log_four_thirds_lt
    nlinarith
  -- Step 2: comparison at `s = r ^ 2`
  have hr_step : r * (1 - r) / 96 ≤ r * Real.log 2 - Real.log h₂ := by
    have hcurv : r * (1 - r) / 48 ≤ e - h₂ := exp_mul_log_two_sub_quad_ge hr0 hr1
    have hlog_ratio := Real.log_le_sub_one_of_pos (div_pos hh2_pos he_pos)
    rw [Real.log_div hh2_pos.ne' he_pos.ne', Real.log_exp] at hlog_ratio
    have hsub_eq : h₂ / e - 1 = -((e - h₂) / e) := by
      field_simp [he_pos.ne']
      ring
    have hcurv_nonneg : 0 ≤ r * (1 - r) / 48 := by nlinarith
    have hinv_le : (r * (1 - r) / 48) / 2 ≤ (e - h₂) / e := by
      calc
        (r * (1 - r) / 48) / 2 ≤ (r * (1 - r) / 48) / e :=
          div_le_div_of_nonneg_left hcurv_nonneg he_pos he_le
        _ ≤ (e - h₂) / e := div_le_div_of_nonneg_right hcurv (le_of_lt he_pos)
    linarith [hlog_ratio, hsub_eq, hinv_le]
  linarith

/-- Simplified per-row gap bound `(r - s) / 648`. -/
theorem row_scalar_gap_edge {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hsr : s ≤ r ^ 2) :
    (r - s) / 648 ≤
      r * Real.log 2 - (r ^ 2 - s) * Real.log (4 / 3) -
        Real.log (1 + 5 / 12 * r + 7 / 12 * s) := by
  have h1 := row_scalar_gap hr0 hr1 hs0 hsr
  have h2 : 0 ≤ r * (1 - r) := by nlinarith
  linarith

end TruthMines.Results.CholletBipartiteCorrelations
