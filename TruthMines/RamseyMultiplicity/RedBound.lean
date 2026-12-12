module

public import TruthMines.RamseyMultiplicity.Recursions

/-!
# Uniform estimates for the quadratic clique recursions
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

def d (n : ℕ) : ℚ := (1/2:ℚ)^n

/-- Expected monochromatic density divided by the random benchmark for t = n+1. -/
def ratio (n : ℕ) : ℚ := (red n (-d n) + blue n (-1) (-d n)) / 2

theorem small_ratio (n : ℕ) (lo : 5 ≤ n) (hi : n < 16) :
    ratio n ≤ ratio 11 := by
  have H : ∀ i : Fin 11, ratio (i.val + 5) ≤ ratio 11 := by decide +kernel
  convert H ⟨n-5, by omega⟩ using 2
  simp [Nat.sub_add_cancel lo]

theorem red_base : red 30 (-d 30) ≤ 520876742 / 1000000000 - d 30 / 2 := by
  decide +kernel

theorem red_middle (n : ℕ) (lo : 16 ≤ n) (hi : n < 30) :
    red n (-d n) < 520876742 / 1000000000 := by
  have H : ∀ i : Fin 14, red (i.val+16) (-d (i.val+16)) < 520876742 / 1000000000 := by
    decide +kernel
  simpa [Nat.sub_add_cancel lo] using H ⟨n-16, by omega⟩

theorem d_succ (n : ℕ) : d (n+1) = d n / 2 := by unfold d; rw [pow_succ]; ring

theorem d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

theorem d_mono {m n : ℕ} (hmn : m ≤ n) : d n ≤ d m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn

theorem d_cancel (n : ℕ) : 2^n * d n = 1 := by
  unfold d
  rw [← mul_pow]; norm_num

theorem red_unit (n : ℕ) (x : ℚ) (hx : 0 ≤ x) (hb : x ≤ d n) :
    red n (-x) ≤ 1 := by
  induction n generalizing x with
  | zero => simp [red]
  | succ n ih =>
    have hp := d_pos n
    have hh := d_mono (Nat.zero_le n)
    rw [show d 0 = 1 by norm_num [d]] at hh
    have h : 2*x ≤ d n := by rw [d_succ] at hb; linarith
    have h' : (2:ℚ)^(n+1) * x ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (d_cancel _)
    have hNN : 0 ≤ 1 - x - 2*x*x := by nlinarith
    rw [red, show 2 * -x = -(2*x) by ring, show 1 + -x - -(2*x) * -x = 1-x-2*x*x by ring]
    have hi := mul_le_mul_of_nonneg_left (ih x hx (by linarith))
      (show 0 ≤ 2^(n+1) * -x * -x by rw [mul_assoc, neg_mul_neg]; positivity)
    have hj := mul_le_mul_of_nonneg_left (ih (2*x) (by positivity) h) hNN
    linarith [mul_le_mul_of_nonneg_right h' hx, sq_nonneg x]

/-- At the target bias the radical branch costs at most one unit times
the bias magnitude. Retaining half a unit of slack closes the induction. -/
theorem red_tail (n : ℕ) (lo : 30 ≤ n) :
    red n (-d n) ≤ 520876742 / 1000000000 - d n / 2 := by
  induction n, lo using Nat.le_induction with
  | base => exact red_base
  | succ n hn ih =>
    have he : 2 * -d (n+1) = -d n := by rw [d_succ]; ring
    have hp := d_pos (n+1)
    have hh := d_mono (show 1 ≤ n+1 by omega)
    rw [show d 1 = 1/2 by norm_num [d]] at hh
    have hd := d_succ n
    have hk : 0 ≤ 1 + -d (n+1) - 2 * -d (n+1) * -d (n+1) := by nlinarith
    have hc : 2^(n+1) * -d (n+1) * -d (n+1) = d (n+1) := by
      rw [mul_neg (2^(n+1)), d_cancel]; ring
    rw [red, hc, he]
    have ha := mul_le_mul_of_nonneg_left (red_unit n _ hp.le (d_mono (Nat.le_succ n))) hp.le
    have hb := mul_le_mul_of_nonneg_left ih hk
    rw [he] at hb
    have hu := d_mono (show 6 ≤ n+1 by omega)
    norm_num [d] at hu
    have hu' : d (n+1) ≤ 1/64 := hu
    have hc' : 1/2 ≤ 520876742 / 1000000000 - d n / 2 := by linarith
    have hv : 0 ≤ -d n * -d (n+1) := by rw [neg_mul_neg]; exact mul_nonneg (d_pos _).le hp.le
    linarith [mul_le_mul_of_nonneg_left hc' hp.le,
      mul_nonneg hv (show 0 ≤ 520876742 / 1000000000 - d n / 2 by linarith)]

end TruthMines.RamseyMultiplicity
