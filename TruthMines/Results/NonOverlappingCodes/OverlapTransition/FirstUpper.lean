/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Band
public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Tilt
public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Ratio

/-!
# A uniform bound near the boundary

Use the root of the first half for the layer estimate. Passing
back to the maximizing scale costs only a bounded factor on the
quadratic error, uniformly over all profiles.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

/-- A cutoff large enough for fourth-power geometric errors. -/
def width (l : ℕ) := 4*(l+1)

/-- The density multiplied by (1+1/k)^(k+1), with d=1/k. -/
def adjusted (F : FeasibleProfile q (k+1)) (d : ℝ) (a : ℕ) :=
  (1+d)^(k+1)*density F a

lemma adjusted_mono (F : FeasibleProfile q (k+1)) (hd : 0 ≤ d) (ha : a ≤ b) :
    adjusted F d a ≤ adjusted F d b :=
  mul_le_mul_of_nonneg_left (density_mono F ha) (by positivity)

lemma reciprocal (hq : 2 ≤ q) : 0 < 1/(q:ℝ) ∧ 1/(q:ℝ) ≤ 1/2 := by
  have hh : (2:ℝ) ≤ q := by exact_mod_cast hq
  exact ⟨by have : (0:ℝ) < q := by linarith
            positivity,one_div_le_one_div_of_le (by norm_num) hh⟩

variable (w : Window q k l t d)
include w

lemma width_room : width l ≤ k := by unfold width; have := w.room; omega

lemma width_small : (width l:ℝ)*d ≤ 1 := by
  have hs : (width l:ℝ) ≤ k := by exact_mod_cast width_room w
  exact (mul_le_mul_of_nonneg_right hs w.d_pos.le).trans w.unit.le

lemma power_small : (1/(q:ℝ))^(l+1) ≤ 4*d := by
  rw [div_pow,one_pow,div_le_iff₀ (by have := w.q_large; positivity)]
  have he : (k:ℝ) ≤ 4*q^(l+1) := by exact_mod_cast w.upper
  linarith only [mul_le_mul_of_nonneg_right he w.d_pos.le,w.unit]

lemma width_power : (1/(q:ℝ))^(width l) ≤ 4*d := by
  obtain ⟨hp,hu⟩ := reciprocal w.alphabet
  exact (pow_le_pow_of_le_one hp.le (by linarith)
    (show l+1 ≤ width l by unfold width; omega)).trans (power_small w)

private lemma compare_band (hy : 0 ≤ y) (ha : a ≤ width l) :
    (1-(1/(q:ℝ))^a)*y + 4*y*((↑(l+1:ℕ)+10:ℝ)*y+(1/(q:ℝ))^(l+1)) + (a:ℝ)^2*y^2 ≤
      ratio k d y * ((1-(1/(q:ℝ))^a)*d + 1000*((l:ℝ)+1)^2*d^2) := by
  obtain ⟨hp,hu⟩ := reciprocal w.alphabet
  have h0 := sub_nonneg.mpr (pow_le_one₀ hp.le (by linarith : 1/(q:ℝ) ≤ 1) (n := a))
  have hs : (a:ℝ) ≤ 4*((l:ℝ)+1) := by unfold width at ha; exact_mod_cast ha
  have hl : 9*((a:ℝ)^2+4*(l+11:ℝ))+16 ≤ 1000*((l:ℝ)+1)^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hs 2,sq_nonneg (l:ℝ),
      Nat.cast_nonneg (α := ℝ) l]
  have hr := ratio_pos k w.d_pos.le hy
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (ratio_linear w hy) h0,
    mul_le_mul_of_nonneg_left (power_small w) hy,
    mul_le_mul_of_nonneg_left (ratio_square w hy)
      (by positivity : 0 ≤ (a:ℝ)^2+4*(l+11:ℝ)),
    mul_le_mul_of_nonneg_left (ratio_linear w hy) w.d_pos.le,
    mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg d) hr.le)]

lemma first_upper (F : FeasibleProfile q (k+1)) (ha : a ≤ width l) :
    adjusted F d a ≤ (1-(1/(q:ℝ))^a)*d + 1000*((l:ℝ)+1)^2*d^2 := by
  have hk := w.length
  obtain ⟨u,hu,f,he⟩ := scale_at_cut F w.alphabet (h := k/2) (by omega) (by omega)
  let y := (q:ℝ)*u-1
  have hy : 0 ≤ y := f.positive
  have hs : (q:ℝ)*u = 1+y := by unfold y; ring
  have g := as_segment F hu (Nat.lt_succ_self k)
  have he' := band g f he (by omega) (by omega) (by omega) a (l+1)
  apply le_of_mul_le_mul_left _ (ratio_pos k w.d_pos.le hy)
  rw [adjusted,← mul_assoc,ratio_times _ w.d_pos.le]
  exact ((scale_simple F w.alphabet hy hs a).trans he').trans (compare_band w hy ha)

end

end TruthMines.NonOverlappingCodes.OverlapTransition
