module

public import TruthMines.Results.ZetaMultiplicity.FlatLog
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Estimate for the zero-free factor by Cauchy's inequalities -/

@[expose] public noncomputable section

open Complex Filter Metric Set Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable {s : ℂ} {f H : ℂ → ℂ} {v : ℂ} {B : ℝ}

private lemma jet_bound {z : ℂ} (n : ℕ)
    (hh : ∀ w ∈ closedBall z 1, AnalyticAt ℂ H w ∧ ‖H w‖ ≤ B)
    (he : ∀ᶠ w in 𝓝 z, logDeriv f w = deriv H w + v) :
    ‖jet n f z - (if n = 0 then v else 0)‖ ≤ (n + 1 : ℝ) * B := by
  have hc : DiffContOnCl ℂ H (ball z 1) := by
    refine ⟨fun x hx => (hh _ (ball_subset_closedBall hx)).1.differentiableAt.differentiableWithinAt, ?_⟩
    exact fun x hx => (hh _ (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 1) zero_lt_one hc
    (fun x hx => (hh x (sphere_subset_closedBall hx)).2)
  rw [one_pow, div_one, Nat.factorial_succ] at h
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hx : logDeriv f =ᶠ[𝓝 z] deriv H + fun _ => v := he
  have ha := (hh _ (mem_closedBall_self zero_le_one)).1
  have heq : jet n f z - (if n = 0 then v else 0) =
      (-1)^n / (n.factorial : ℂ) * iteratedDeriv (n+1) H z := by
    rw [jet, hx.iteratedDeriv_eq n, iteratedDeriv_add ha.deriv.contDiffAt
      analyticAt_const.contDiffAt, ← iteratedDeriv_succ', iteratedDeriv_const]
    split_ifs with h0
    · simp [h0]
    · simp
  rw [heq, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast,
    one_div, inv_mul_le_iff₀ hn]
  push_cast at h
  exact h.trans_eq (by ring)

private lemma triangle_bound (N : ℕ) (hB : 0 ≤ B)
    (h : ∀ z ∈ sites s, ∀ n : ℕ, ‖jet n f z - (if n = 0 then v else 0)‖ ≤ (n+1 : ℝ) * B) :
    |triangle N f s - triangle N f (s+2)| ≤ 2 * (N : ℝ)^3 * B := by
  rw [triangle, triangle, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _n ∈ range N, (N : ℝ) * (2 * N * B) := by
      refine sum_le_sum fun n hn => ?_
      have hx : (n : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.mp hn
      have hu := abs_le.mp ((abs_re_le_norm _).trans (h s (by simp [sites]) n))
      have hv := abs_le.mp ((abs_re_le_norm _).trans (h (s+2) (by simp [sites]) n))
      rw [sub_re] at hu hv
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (N : ℝ) - n)]
      exact mul_le_mul (sub_le_self _ (Nat.cast_nonneg _))
        (abs_le.mpr (by constructor <;> linarith [mul_le_mul_of_nonneg_right hx hB]))
          (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private lemma rise_bound {c : ℝ} (h : ∀ z ∈ sites s,
    ‖H z‖ ≤ B ∧ Real.log ‖f z‖ = (H z + (z + 1) * v).re + c) :
    |rise (fun z => Real.log ‖f z‖) s| ≤ 6 * B := by
  have hl (z) (hz : z ∈ sites s) := abs_le.mp ((abs_re_le_norm _).trans (h z hz).1)
  have he : rise (fun z => Real.log ‖f z‖) s = rise (fun z => (H z).re) s := by
    rw [rise, rise, (h s (by simp [sites])).2, (h (s+2) (by simp [sites])).2,
      (h (-1) (by simp [sites])).2, (h (-2) (by simp [sites])).2]
    norm_num [mul_re]
    ring
  rw [he, rise, abs_le]
  constructor <;> linarith [hl s (by simp [sites]), hl (s+2) (by simp [sites]),
    hl (-1) (by simp [sites]), hl (-2) (by simp [sites])]

theorem site_norm {z : ℂ} (hz : z ∈ sites s) : ‖z‖ ≤ ‖s‖ + 2 := by
  simp only [sites, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · linarith
  · simpa using norm_add_le s (2 : ℂ)
  · rw [norm_neg, norm_one]
    linarith [norm_nonneg s]
  · rw [norm_neg, norm_ofNat]
    linarith [norm_nonneg s]

theorem probe_bound (N : ℕ) {c : ℝ} (hc : |c| ≤ 100) {R M : ℝ} (hr : ‖s‖ + 5 < R) (hm : 0 < M)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hn : ∀ z ∈ ball (0 : ℂ) (2 * R), f (z - 1) ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) (2 * R), Real.log ‖f (z - 1)‖ - Real.log ‖f (0 - 1)‖ ≤ M) :
    |probe N s f c| ≤ (600 * N + 2 * (N : ℝ)^3) * (4 * (M / R^2) * (‖s‖ + 5)^2) := by
  obtain ⟨H, v, c, hd⟩ := flat_log (by linarith [norm_nonneg s]) hm hf hn hb
  let B := 4 * (M / R^2) * (‖s‖ + 5)^2
  have hp : 0 < R := by linarith [norm_nonneg s]
  have hB : 0 ≤ B := by unfold B; positivity
  have hw (z : ℂ) (hz : z ∈ sites s) (w : ℂ) (hw : w ∈ closedBall z 1) :
      ‖w + 1‖ ≤ ‖s‖ + 5 := by
    have hu := mem_closedBall.mp hw
    rw [dist_eq_norm_sub] at hu
    linarith [site_norm hz, norm_add_le w (1 : ℂ), norm_one (α := ℂ),
      norm_le_norm_sub_add w z]
  have hq (z : ℂ) (hz : z ∈ sites s) (w : ℂ) (h : w ∈ closedBall z 1) :
      w ∈ ball (-1 : ℂ) R := by
    rw [mem_ball, dist_eq_norm_sub, sub_neg_eq_add]
    exact (hw z hz w h).trans_lt hr
  have ht (z) (hz : z ∈ sites s) (w) (h : w ∈ closedBall z 1) :
      AnalyticAt ℂ H w ∧ ‖H w‖ ≤ B := by
    obtain ⟨ha, he, _⟩ := hd _ (hq z hz w h)
    exact ⟨ha, he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hw z hz w h) _) (by positivity))⟩
  have hu : |rise (fun z => Real.log ‖f z‖) s| ≤ 6 * B :=
    rise_bound (H := H) (v := v) (c := c) fun z hz =>
      ⟨(ht z hz z (mem_closedBall_self zero_le_one)).2,
        (hd z (hq z hz z (mem_closedBall_self zero_le_one))).2.2.1⟩
  have hv := triangle_bound (s := s) (f := f) (v := v) N hB (by
    intro z hz n
    refine jet_bound n (ht _ hz) ?_
    filter_upwards [closedBall_mem_nhds z zero_lt_one] with w h using (hd _ (hq z hz w h)).2.2.2)
  rw [probe]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)) hu
    (abs_nonneg _) (by positivity)
  exact (add_le_add h hv).trans_eq (by unfold B; ring)

end TruthMines.ZetaMultiplicity
