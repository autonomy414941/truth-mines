module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# An interior coefficient estimate on a real interval
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical

open Polynomial Metric

private lemma root_pair (z : ℂ) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ (w + w⁻¹) / 2 = z := by
  let u := (z^2-1)^((2:ℂ)⁻¹)
  have hu : u^2 = z^2-1 := by
    unfold u
    rw [← Complex.cpow_mul_nat]
    norm_num
  have hp : (z + u) * (z - u) = 1 := by linear_combination -hu
  have aux (a b : ℂ) (hab : a*b = 1) (hs : a+b = 2*z) (ha : ‖a‖ ≤ 1) :
      a ≠ 0 ∧ ‖a‖ ≤ 1 ∧ (a + a⁻¹) / 2 = z := by
    exact ⟨left_ne_zero_of_mul_eq_one hab, ha, by rw [inv_eq_of_mul_eq_one_right hab, hs]; ring⟩
  rcases le_or_gt ‖z+u‖ 1 with hm | hm
  · exact ⟨_, aux _ _ hp (by ring) hm⟩
  · refine ⟨_, aux (z-u) (z+u) (by rwa [mul_comm]) (by ring) ?_⟩
    by_contra! h
    have hg := one_lt_mul_of_lt_of_le hm h.le
    rw [← norm_mul, hp, norm_one] at hg
    exact lt_irrefl _ hg

variable {ι : Type*} (s : Finset ι) (a : ι → ℂ) (e : ι → ℕ) {d : ℕ}

private lemma disk_est (hd : 0 < d) (he : ∀ i ∈ s, e i ≤ d)
    (hb : ∀ x : ℝ, |x| ≤ 1 → ‖∑ i ∈ s, a i * (x : ℂ)^e i‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ (d : ℝ)⁻¹) :
    ‖∑ i ∈ s, a i * z^e i‖ ≤ Real.exp 2 := by
  let F (w : ℂ) := ∑ i ∈ s, a i * ((w^2+1)/2)^e i * w^(d-e i)
  have hF (w : ℂ) (hw : w ≠ 0) :
      F w = (∑ i ∈ s, a i * ((w + w⁻¹)/2)^e i) * w^d := by
    unfold F
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [show (w^2+1)/2 = (w+w⁻¹)/2*w by field_simp,
      mul_pow, ← mul_assoc, mul_assoc (a i * _), ← pow_add, Nat.add_sub_of_le (he i hi)]
  have hs : ∀ w ∈ frontier (ball (0:ℂ) 1), ‖F w‖ ≤ 1 := by
    intro w hw
    rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hw
    rw [hF w (norm_ne_zero_iff.mp (by rw [hw]; norm_num)), norm_mul, norm_pow,
      hw, one_pow, mul_one, Complex.inv_eq_conj hw, Complex.add_conj,
      show ((↑(2*w.re) : ℂ) / 2) = w.re by push_cast; ring]
    exact hb _ ((Complex.abs_re_le_norm _).trans hw.le)
  obtain ⟨w, hw, hw', hwz⟩ := root_pair z
  have hf : Differentiable ℂ F := by unfold F; fun_prop
  have ha := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hf.diffContOnCl hs (z := w) (by rwa [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right])
  rw [hF _ hw, hwz, norm_mul, norm_pow] at ha
  have hp : 0 < (d:ℝ) := by positivity
  have hx : ‖w⁻¹‖ ≤ Real.exp (2 / (d:ℝ)) := by
    rw [show w⁻¹ = 2*z-w by linear_combination 2*hwz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    exact le_trans (by linarith [show 2 / (d:ℝ) = 2 * (d:ℝ)⁻¹ by ring])
      (Real.add_one_le_exp _)
  have hy := pow_le_pow_left₀ (norm_nonneg _) hx d
  rw [norm_inv, inv_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hp.ne'] at hy
  calc
    _ ≤ 1 / ‖w‖^d := (le_div_iff₀ (by positivity)).mpr ha
    _ ≤ _ := by rwa [one_div]

private lemma coeff_iter (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) 0 = k.factorial * p.coeff k := by
  have hi : iteratedDeriv k (fun z => p.eval z) =
      fun z => ((⇑Polynomial.derivative)^[k] p).eval z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact Polynomial.deriv _
  simp only [hi]
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

/-- Cauchy's bound on the reciprocal-degree circle, using the map
`w ↦ (w + 1/w)/2` to transfer the interval estimate. -/
theorem interior_coeff (hd : 0 < d) (he : ∀ i ∈ s, e i ≤ d)
    (hb : ∀ x : ℝ, |x| ≤ 1 → ‖∑ i ∈ s, a i * (x : ℂ)^e i‖ ≤ 1) (k : ℕ) :
    ‖∑ i ∈ s with e i = k, a i‖ ≤ Real.exp 2 * (d:ℝ)^k := by
  let p : ℂ[X] := ∑ i ∈ s, Polynomial.C (a i) * X^e i
  have hp : 0 < (d:ℝ)⁻¹ := by positivity
  have hs : ∀ z ∈ sphere (0:ℂ) (d:ℝ)⁻¹, ‖p.eval z‖ ≤ Real.exp 2 := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    simpa [p, Polynomial.eval_finsetSum] using disk_est s a e hd he hb z hz.le
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hp
    p.differentiable.diffContOnCl hs
  have hcoef : p.coeff k = ∑ i ∈ s with e i = k, a i := by
    simp [p, finsetSum_coeff, sum_filter, eq_comm]
  rw [coeff_iter, hcoef, norm_mul, Complex.norm_natCast, inv_pow, div_inv_eq_mul, mul_assoc] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end TruthMines.WalshGrowth
