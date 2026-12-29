module

public import TruthMines.Results.ZetaMultiplicity.ShiftEstimate
import Mathlib.Tactic.Linarith

/-!
# The logarithmic increment of the completed zeta function

For each fixed horizontal position to the right of the strip, the main
term of the increment over two units is the absolute degree times log t.
Taking the difference of two probes isolates this increment on the
zero side without estimates of vertical gamma factors.
-/

@[expose] public noncomputable section

open Finset Filter Complex

namespace TruthMines.ZetaMultiplicity

/-- A point at horizontal distance a from the critical line. -/
def site (a t : ℝ) : ℂ := ↑(a + 1/2) + ↑t * I

@[simp] theorem site_re (a t : ℝ) : (site a t).re = a + 1/2 := by simp [site]
@[simp] theorem site_im (a t : ℝ) : (site a t).im = t := by simp [site]

theorem site_add (a t : ℝ) : site (a+2) t = site a t + 2 := by
  unfold site
  push_cast
  ring

private lemma log_distance {z : ℂ} {t : ℝ} (hz : 0 ≤ z.re) (hi : z.im = t) (ht : 2 ≤ t) :
    |Real.log ‖z‖ - Real.log t| ≤ z.re := by
  have hp : 0 < t := by linarith
  have he : t ≤ ‖z‖ := by simpa [hi, abs_of_pos hp] using abs_im_le_norm z
  have hn := hp.trans_le he
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp he)), ← Real.log_div hn.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg hz, hi, abs_of_pos hp]
  nlinarith

private lemma multiplier_error {c : ℂ} (hc : c ≠ 0) (m n : ℕ) {a t : ℝ}
    (ha : 1 ≤ a) (ht : 2 ≤ t) :
    |Real.log ‖multiplier c m n (site a t)‖ - (m + (n : ℝ)) * Real.log t| ≤
      |Real.log ‖c‖| + (m + (n : ℝ)) * (a + 2) := by
  have hr : 0 < (site a t - 0).re := by simp; linarith
  have hs : 0 < (site a t - (-1)).re := by simp; linarith
  have hp : ‖site a t - 0‖ ≠ 0 := (hr.trans_le (re_le_norm _)).ne'
  have hq : ‖site a t - (-1)‖ ≠ 0 := (hs.trans_le (re_le_norm _)).ne'
  have h₁ := log_distance hr.le (show (site a t - 0).im = t by simp) ht
  have h₂ := log_distance hs.le (show (site a t - (-1)).im = t by simp) ht
  have h₃ : (site a t - 0).re ≤ a + 2 := by simp; linarith
  have h₄ : (site a t - (-1)).re ≤ a + 2 := by simp; linarith
  rw [multiplier, norm_mul, norm_mul, norm_pow, norm_pow, Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp)) (pow_ne_zero _ hq),
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp), Real.log_pow, Real.log_pow,
    show ∀ x y z u : ℝ, x + m * y + n * z - (m + (n : ℝ)) * u =
      x + (m * (y-u) + n * (z-u)) from fun x y z u => by ring]
  refine (abs_add_le ..).trans (add_le_add_right ((abs_add_le ..).trans ?_) _)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁.trans h₃) (by positivity))
    (mul_le_mul_of_nonneg_left (h₂.trans h₄) (by positivity))

variable (K : Type) [Field K] [NumberField K] {a t : ℝ}

private theorem completed_rise (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |rise (fun z => Real.log ‖completedZeta K z‖) (site a t) -
        Module.finrank ℚ K * Real.log t| ≤ C := by
  obtain ⟨c,m,n,hc,hd,hm⟩ := shift_arch K
  obtain ⟨D,_,hD⟩ := zeta_log_bound K
  let B := 2 * (Real.log ‖completedZeta K (-2)‖ - Real.log ‖completedZeta K (-1)‖)
  refine ⟨|Real.log ‖c‖| + (m + (n : ℝ)) * (a + 2) + 2 * D + |B|, ?_⟩
  intro t ht
  have hs : 3/2 ≤ (site a t).re := by rw [site_re]; linarith
  have hu : 3/2 ≤ (site a t + 2).re := by norm_num; linarith
  have hl := abs_le.mp (multiplier_error hc m n ha ht)
  rw [rise, (completed_increment K hc hm (by linarith : 1 < (site a t).re) 1).1, ← hd,
    Nat.cast_add, abs_le]
  unfold B
  constructor <;> linarith [abs_le.mp (hD _ hs), abs_le.mp (hD _ hu),
    le_abs_self B, neg_le_abs B]

theorem tested_sub (R : ℝ) (u v : ℂ → ℝ) :
    tested (multiplicity K) R (fun z => u z - v z) =
      tested (multiplicity K) R u - tested (multiplicity K) R v := by
  simp only [zeta_tested, mul_sub, sum_sub_distrib]

theorem tested_mul (R : ℝ) (u : ℂ → ℝ) (b : ℝ) :
    tested (multiplicity K) R (fun z => b * u z) = b * tested (multiplicity K) R u := by
  simp only [zeta_tested, mul_sum]
  exact sum_congr rfl fun z _ => mul_left_comm ..

theorem tested_mono (R : ℝ) {u v : ℂ → ℝ}
    (h : ∀ z, multiplicity K z ≠ 0 → u z ≤ v z) :
    tested (multiplicity K) R u ≤ tested (multiplicity K) R v := by
  rw [zeta_tested, zeta_tested]
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h _ ((mem_diskZeros K R z).mp hz).2)
    (by exact_mod_cast multiplicity_nonneg K z)

def logarithmicTest (s z : ℂ) : ℝ := rise (fun w => Real.log ‖w-z‖) s

theorem tested_rise (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ∀ᶠ R : ℝ in atTop,
      |tested (multiplicity K) R (logarithmicTest (site a t)) - Module.finrank ℚ K * Real.log t| ≤ C := by
  obtain ⟨C,_,h⟩ := tested_probe K
  obtain ⟨D,hD⟩ := completed_rise K ha
  refine ⟨2 * C + D, fun t ht => ?_⟩
  have hs : 1 < (site a t).re := by rw [site_re]; linarith
  have hu : 2 ≤ |(site a t).im| := by rw [site_im]; exact ht.trans (le_abs_self _)
  filter_upwards [h 1 le_rfl 1 (by norm_num) _ hs hu,
    h 1 le_rfl 0 (by norm_num) _ hs hu] with R h₁ h₂
  have he : logarithmicTest (site a t) = fun z =>
      kernel 1 (site a t) z 1 - kernel 1 (site a t) z 0 := by
    funext z
    simp [logarithmicTest, kernel]
  rw [he, tested_sub, abs_le]
  simp only [probe, Nat.cast_one, mul_one, one_mul, zero_mul, zero_add] at h₁ h₂
  constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp (hD _ ht)]

end TruthMines.ZetaMultiplicity
