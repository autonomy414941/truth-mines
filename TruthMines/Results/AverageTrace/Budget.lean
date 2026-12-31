module

public import TruthMines.Results.AverageTrace.Scales

/-!
# Explicit sample budget and probability of error
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

variable {p : Parameter} {c s n m : ℕ}

def budget (s m : ℕ) := 8192 * s^68 * 16^m

namespace Large

variable (h : Large p c s)
include h

lemma scale_short (hm : m ≤ s) :
    exp (-(rate p / 2)^2*↑(s^68:ℕ)/8) ≤ gap m / 32 := by
  refine le_trans ?_ (precision_cost (by linarith [h.size]) hm)
  rw [exp_le_exp]
  have hh : s^2 ≤ s^68 := h.monotone (by decide)
  have he : (s:ℝ)^2 ≤ (↑(s^68:ℕ):ℝ) := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_right h.count (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_right he (sq_nonneg (rate p))]

def scale (hm : m ≤ s) : Scale p where
  b := h.marker
  k := s^2
  hk := pow_pos h.pos _
  m := m
  L := s^15
  D := s^40
  W := s^66
  B := s^68
  enough := h.size_le.trans (h.monotone (by decide))
  buffer := (Nat.mul_le_mul_right _ hm).trans
    (by rw [← pow_succ']; exact h.monotone (by decide))
  room := h.scale_room
  smooth := h.scale_smooth
  window := h.scale_window hm
  short := h.scale_short hm

lemma score_small : h.marker.scoreError (s^2) ≤ exp (-24*(s:ℝ)) := by
  have he : 192 ≤ (s:ℝ)*h.marker.margin^2 := h.signal
  unfold Marker.scoreError
  rw [exp_le_exp,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) s)]

lemma crossing_small : h.marker.maskError (s^2) ≤ exp (-20*(s:ℝ)) := by
  have hs : (s:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hc : (c:ℝ) ≠ 0 := by exact_mod_cast h.c_pos.ne'
  have he : -(1/((↑(s^2:ℕ):ℝ)*h.marker.c))^2*(↑(s^2*h.marker.C:ℕ):ℝ)/8 =
      -(s:ℝ)^2/8 := by
    simp only [marker,Marker.C,Nat.cast_mul,Nat.cast_pow]
    field_simp
  unfold Marker.maskError
  rw [he,Nat.cast_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mask_factor (by linarith [h.size])) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  nlinarith [h.size]

lemma test_small (hm : m ≤ s) (hn : (n:ℝ) ≤ exp s) :
    (h.scale hm).testError n (budget s m) ≤ exp (-4*(s:ℝ)) := by
  let B : ℝ := ↑(s^68:ℕ)
  have hx : (s:ℝ) ≤ B := by unfold B; exact_mod_cast (show s ≤ s^68 by
    simpa using h.monotone (show 1 ≤ 68 by decide))
  have hr : -((h.scale hm).radius^2) * ↑(budget s m) / 8 = -16*B := by
    simp only [Scale.radius,scale,budget,gap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,B]
    rw [show (16:ℝ)^m = (4^m)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
    field_simp
    ring
  unfold Scale.testError
  rw [hr,← mul_assoc]
  have he : (2:ℝ)^((h.scale hm).D+(h.scale hm).B) ≤ exp (B*4) := by
    refine (power_exp _ (by norm_num) _).trans (exp_le_exp.mpr ?_)
    rw [Nat.cast_add]
    have hD : ((h.scale hm).D:ℝ) ≤ B := Nat.cast_le.mpr (h.monotone (show 40 ≤ 68 by decide))
    change (↑(h.scale hm).D + B) * 2 ≤ B * 4
    linarith
  have ht : (2:ℝ) ≤ exp s := by linarith [h.size,add_one_le_exp s]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul hn (mul_le_mul he he (by positivity) (exp_pos _).le)
      (by positivity) (exp_pos _).le) ht (by norm_num) (by positivity)) (exp_pos _).le).trans ?_
  simp only [← exp_add,exp_le_exp]
  linarith [h.size]

lemma error_small (hm : m ≤ s) (hn : (n:ℝ) ≤ exp s) :
    (h.scale hm).error n (budget s m) ≤ exp (-(s:ℝ)) :=
  (h.scale hm).errors (by linarith [h.size]) (by
    rw [Nat.cast_add]
    exact (add_le_add h.head hn).trans (by rw [two_mul])) hm h.crossing_small h.score_small
    (h.test_small hm hn)

end Large

end

end TruthMines.Results.AverageTrace
