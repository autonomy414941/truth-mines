/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.Lower
public import TruthMines.Results.NonOverlappingCodes.OverlapTransition.SharpUpper

/-!
# Comparison with the actual maximum

Use a single maximizing profile for all upper estimates. Realize
the greedy profile as a code for the lower estimates.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

/-- The optimal fraction of the finite upper bound at length k+a. -/
def relative (q k a : ℕ) : ℝ :=
  (k:ℝ)*(1+1/(k:ℝ))^(k+1) * (optimum q k (k+a) / (q:ℝ)^(k+a))

variable (w : Window q k l t d)
include w

lemma optimal (a : ℕ) :
    ∃ F : FeasibleProfile q (k+1), relative q k a = k * adjusted F d a ∧
      ∀ G : FeasibleProfile q (k+1), adjusted G d a ≤ adjusted F d a := by
  have hk : 1 ≤ k := by have := w.length; omega
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have he : 1/(k:ℝ) = d := (div_eq_iff hk0.ne').mpr (by linarith only [w.unit])
  obtain ⟨F,hF⟩ := optimum_profile w.alphabet hk (Nat.le_add_right k a)
  refine ⟨F,?_,?_⟩
  · rw [relative,adjusted,density_eq w.alphabet,hF,he,mul_assoc]
  intro G
  obtain ⟨C,hC,hc⟩ := attained G hk (Nat.le_add_right k a)
  have hh : crossing q k (k+a) G.l G.r ≤ crossing q k (k+a) F.l F.r := by
    rw [← hc,← hF]
    exact le_optimum hC
  have hd := w.d_pos
  rw [adjusted,adjusted,density_eq w.alphabet,density_eq w.alphabet]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by exact_mod_cast hh) (by positivity)) (by positivity)

omit w in
private lemma coarse_error :
    1000*((l:ℝ)+1)^2*d^2 + 4*d^2 ≤ 1024*((l:ℝ)+1)^2*d^2 := by
  have h : 1 ≤ ((l:ℝ)+1)^2 := one_le_pow₀ (by simp)
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg d),sq_nonneg d]

lemma window_bounds (a : ℕ) :
    |relative q k a - (1-(1/(q:ℝ))^a)| ≤ 1024*((l:ℝ)+1)^2*d := by
  obtain ⟨F,hF,hm⟩ := optimal w a
  obtain ⟨G,hG,g⟩ := greedy_profile w
  have hd := w.d_pos
  have h : |adjusted F d a - (1-(1/(q:ℝ))^a)*d| ≤ 1024*((l:ℝ)+1)^2*d^2 := by
    rw [abs_le]
    rcases le_total a (width l) with hl | hl
    · constructor <;> linarith only [hm G,first_lower w hG g hl,first_upper w F hl,
        coarse_error (l:=l) (d:=d),sq_nonneg d]
    have hg := (first_lower w hG g (a := width l) le_rfl).trans
      ((adjusted_mono G hd.le hl).trans (hm G))
    obtain ⟨hp,hu⟩ := reciprocal w.alphabet
    have hu' := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le (by linarith) hl) hd.le
    have hsmall := mul_le_mul_of_nonneg_right (width_power w) hd.le
    constructor <;> linarith only [hg,trivial_bound w F a,hu',hsmall,coarse_error (l:=l) (d:=d),
      mul_nonneg (pow_nonneg hp.le a) hd.le,mul_nonneg (sq_nonneg ((l:ℝ)+1)) (sq_nonneg d)]
  have he := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),← abs_mul,mul_sub,
    mul_left_comm (k:ℝ) _ d,w.unit,mul_one] at he
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
    show (k:ℝ)*(1024*((l:ℝ)+1)^2*d^2) = 1024*((l:ℝ)+1)^2*d by
      conv_rhs => rw [← mul_one (1024*((l:ℝ)+1)^2*d)]
      linarith only [congrArg (fun z => 1024*((l:ℝ)+1)^2*d*z) w.unit]] at he
  rwa [hF]

lemma interior_bounds (ha : width l ≤ a) :
    |relative q k a - (1-correction q*d)| ≤ 5000*((l:ℝ)+1)^3*d^2 := by
  obtain ⟨F,hF,hm⟩ := optimal w a
  obtain ⟨G,hG,g⟩ := greedy_profile w
  have h : |adjusted F d a - (d-correction q*d^2)| ≤ 5000*((l:ℝ)+1)^3*d^3 := by
    rw [abs_le]
    constructor <;> linarith only [hm G,sharp_lower w hG g ha,sharp_upper w F ha]
  have he := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)
  have hz : (k:ℝ)*(d-correction q*d^2) = 1-correction q*d := by
    linarith only [w.unit,congrArg (fun z => z*correction q*d) w.unit]
  have hu : (k:ℝ)*(5000*((l:ℝ)+1)^3*d^3) = 5000*((l:ℝ)+1)^3*d^2 := by
    conv_rhs => rw [← mul_one (5000*((l:ℝ)+1)^3*d^2)]
    linarith only [congrArg (fun z => 5000*((l:ℝ)+1)^3*d^2*z) w.unit]
  rw [hu,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),← abs_mul,mul_sub,hz,← hF] at he
  exact he

end

end TruthMines.NonOverlappingCodes.OverlapTransition
