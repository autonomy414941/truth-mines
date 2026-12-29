module

public import TruthMines.Results.AdderCube.Parameters

/-!
# Exponential estimates for the phase parameters
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderCube

open Finset Function Real
open scoped Classical

private def profile (A B x : ℝ) := (A-B*x)*(3:ℝ)^x

private def grad (A B x : ℝ) := ((A-B*x)*log 3-B)*(3:ℝ)^x

private theorem diff (A B x : ℝ) : HasDerivAt (profile A B) (grad A B x) x := by
  convert ((((hasDerivAt_id' x).const_mul B).const_sub A).mul
    ((hasDerivAt_id' x).const_rpow (by norm_num : (0:ℝ) < 3))) using 1
  · rfl
  unfold grad
  ring

private theorem diff_grad (A B x : ℝ) : HasDerivAt (grad A B)
    (((A-B*x)*log 3-2*B)*log 3*(3:ℝ)^x) x := by
  convert ((((((hasDerivAt_id' x).const_mul B).const_sub A).mul_const (log 3)).sub_const B).mul
    ((hasDerivAt_id' x).const_rpow (by norm_num : (0:ℝ) < 3))) using 1
  · rfl
  ring

private theorem chord {A B C t x : ℝ} (hb : 0 ≤ B)
    (hh : 2*B ≤ (A-B*t)*log 3) (hu : (A-B*t)*(3:ℝ)^t ≤ A+C*t)
    (hx : 0 < x) (ht : x ≤ t) : (A-B*x)*(3:ℝ)^x ≤ A+C*x := by
  have hc : ConvexOn ℝ (Set.Icc (0:ℝ) t) (profile A B) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun z _ ↦ (diff A B z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (diff A B z).hasDerivWithinAt)
      (fun z _ ↦ (diff_grad A B z).hasDerivWithinAt)
    intro z hz
    have hl : 0 < log 3 := by linarith [log_three_gt_d9]
    have he := (Set.mem_Icc.mp (interior_subset hz)).2
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hh.trans
      (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (mul_le_mul_of_nonneg_left he hb) _) hl.le))) hl.le) (by positivity)
  rcases ht.eq_or_lt with he|hl
  · exact he.symm ▸ hu
  have h := hc.secant_mono_aux1 ⟨le_rfl, (hx.trans hl).le⟩ ⟨(hx.trans hl).le, le_rfl⟩ hx hl
  rw [show profile A B 0 = A by simp [profile], profile, profile] at h
  apply le_of_mul_le_mul_left _ (hx.trans hl)
  linarith only [h, mul_le_mul_of_nonneg_left hu hx.le]

namespace Index

variable (v : Index)

theorem low_chord (hq : 3 ≤ v.q) : (5-2*v.b)*v.tau ≤ 5+4*v.b := by
  have hs : (3:ℝ)^((1:ℝ)/2) ≤ 7/4 := by
    rw [← sqrt_eq_rpow, sqrt_le_iff]
    norm_num
  apply chord (t := 1/2) (by norm_num) (by linarith [log_three_gt_d9]) _ v.pos
    (by linarith [v.b_upper (k := 2) (by linarith)])
  linarith

theorem middle_chord (hq : 4 ≤ v.q) : v.tau-1 ≤ 4/3*v.b := by
  have hs : (3:ℝ)^((1:ℝ)/3) ≤ 13/9 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num)
    rw [← rpow_mul_natCast (by norm_num)]
    norm_num
  have h := chord (A := 1) (B := 0) (C := 4/3) (t := 1/3) (by norm_num)
    (by linarith [log_three_gt_d9]) (by linarith) v.pos
    (by linarith [v.b_upper (k := 3) (by linarith)])
  unfold tau
  linarith

theorem small_chord (hq : 8 ≤ v.q) : v.tau-1 ≤ 6/5*v.b := by
  have hs : (3:ℝ)^((1:ℝ)/7) ≤ 41/35 := by
    apply le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (by norm_num)
    rw [← rpow_mul_natCast (by norm_num)]
    norm_num
  have h := chord (A := 1) (B := 0) (C := 6/5) (t := 1/7) (by norm_num)
    (by linarith [log_three_gt_d9]) (by linarith) v.pos
    (by linarith [v.b_upper (k := 7) (by linarith)])
  unfold tau
  linarith

theorem high_chord : (1+3/4*(v.q-2))*v.delta ≤ 1 := by
  have hh : (3-v.b)*v.tau ≤ 3+3*v.b := by
    simpa [tau] using chord (A := 3) (B := 1) (C := 3) (t := 1)
      zero_le_one (by linarith [log_three_gt_d9]) (by norm_num) v.pos v.le
  have := v.tau_pos
  rw [delta, ← mul_div_assoc, div_le_one (by positivity)]
  apply le_of_mul_le_mul_right _ v.pos
  linarith only [hh, v.q_sub, congrArg (fun x ↦ v.tau*x) v.q_sub]

theorem high_scale (hq : v.q ≤ 3) : (3:ℝ)^((v.q-2)/2)*v.delta ≤ 1 := by
  have hs : (3:ℝ)^((1:ℝ)/2) ≤ 7/4 := by
    rw [← sqrt_eq_rpow, sqrt_le_iff]
    norm_num
  have he : (3:ℝ)^((v.q-2)/2) ≤ 1+3/4*(v.q-2) := by
    rcases v.q_ge.eq_or_lt with h|h
    · norm_num [← h]
    have h' := chord (A := 1) (B := 0) (C := 3/2) (t := 1/2)
      (x := (v.q-2)/2) (by norm_num) (by linarith [log_three_gt_d9])
      (by linarith) (by linarith) (by linarith)
    linarith
  exact (mul_le_mul_of_nonneg_right he v.delta_pos.le).trans v.high_chord

end Index

end TruthMines.Results.AdderCube
