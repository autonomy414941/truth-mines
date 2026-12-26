module

public import TruthMines.Results.CircularTheta.Concavity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-!
## Passage across the ends of the sine interval

Inside each period the bounds from log-concavity telescope without
loss. At a wrap we allow a factor depending only on the fixed q.
-/

def energy (Q : ℕ) (r : ℤ) := ((Q : ℝ) * S Q r) ^ 2
def amplitude (q : ℕ) : ℝ := 1 + π * (q+2)
def cost (q : ℕ) : ℝ := amplitude q ^ (q+2)

theorem amp_one (q : ℕ) : 1 ≤ amplitude q := by
  unfold amplitude
  exact le_add_of_nonneg_right (by positivity)

theorem cost_one (q : ℕ) : 1 ≤ cost q := one_le_pow₀ (amp_one q)

theorem energy_nonneg (Q : ℕ) (r : ℤ) : 0 ≤ energy Q r := sq_nonneg _

theorem scaled_lower {Q : ℕ} {r : ℤ} (hr : 0 < r) (hr' : r < Q)
    (L : ℝ) (hl : L ≤ (r : ℝ)) (hl' : L ≤ (Q : ℝ) - r) :
    L ≤ (Q : ℝ) * S Q r := by
  have h {i : ℤ} (hi : 0 < i) (hi' : 2*i ≤ (Q : ℤ)) : (i : ℝ) ≤ (Q : ℝ) * S Q i := by
    have hh := sin_grid_lower (q := Q) (i := i) (by omega)
      (by rwa [abs_of_pos hi])
    have h₁ := S_pos hi (by omega : i < Q)
    rw [abs_of_pos h₁, abs_of_pos (by exact_mod_cast hi : 0 < (i : ℝ))] at hh
    linarith [show (0 : ℝ) < i by exact_mod_cast hi]
  rcases le_or_gt (2*r) (Q : ℤ) with h₁|h₁
  · exact hl.trans (h hr h₁)
  have he := h (i := (Q : ℤ)-r) (by omega) (by omega)
  rw [S_reflect (by omega : 0 < Q)] at he
  push_cast at he
  exact hl'.trans he

theorem scaled_one {Q : ℕ} {r : ℤ} (hr : 0 < r) (hr' : r < Q) :
    1 ≤ (Q : ℝ) * S Q r := by
  apply scaled_lower hr hr'
  · exact_mod_cast (show (1 : ℤ) ≤ r by omega)
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show (1 : ℤ)+r ≤ Q by omega)

theorem energy_one {Q : ℕ} {r : ℤ} (hr : 0 < r) (hr' : r < Q) :
    1 ≤ energy Q r := one_le_pow₀ (scaled_one hr hr')

theorem scaled_upper {Q q : ℕ} (hQ : 0 < Q) {r : ℤ} (hr : |r| ≤ (q : ℤ)+2) :
    |(Q : ℝ) * S Q r| ≤ amplitude q := by
  rw [abs_mul, Nat.abs_cast]
  have hr' : |(r : ℝ)| ≤ q+2 := by exact_mod_cast hr
  exact (sin_grid_upper hQ r).trans ((mul_le_mul_of_nonneg_left hr' pi_pos.le).trans
    (le_add_of_nonneg_left zero_le_one))

theorem energy_small {Q q : ℕ} (hQ : 0 < Q) {r : ℤ}
    (hr : |r| ≤ (q : ℤ)+2 ∨ |(Q : ℤ)-r| ≤ (q : ℤ)+2) :
    energy Q r ≤ amplitude q ^ 2 := by
  rw [energy, sq_le_sq, abs_of_pos (zero_lt_one.trans_le (amp_one q))]
  rcases hr with h|h
  · exact scaled_upper hQ h
  · rw [← S_reflect hQ r]
    exact scaled_upper hQ h

theorem amp_cost (q : ℕ) : cost q = amplitude q ^ q * amplitude q ^ 2 := pow_add _ _ _

theorem up_cross {Q q : ℕ} {r : ℤ} (hr : 1 < r) (hr' : r < (Q : ℤ)-1)
    (hc : (Q : ℤ) ≤ r + q) (hq : q < Q) :
    ratio Q r ^ q * energy Q (r+q-Q) ≤ energy Q r * cost q := by
  have hh : 0 < Q := by omega
  have he : ratio Q r ≤ amplitude q := by
    have hu := scaled_upper (q := q) hh (r := (Q : ℤ)-(r-1)) (by rw [abs_le]; omega)
    rw [S_reflect hh] at hu
    have hl := scaled_one (by omega : 0 < r+1) (by omega : r+1 < Q)
    rw [ratio, ← mul_div_mul_left _ _ (by positivity : (Q : ℝ) ≠ 0),
        div_le_iff₀ (zero_lt_one.trans_le hl)]
    exact ((le_abs_self _).trans hu).trans
      (le_mul_of_one_le_right (zero_le_one.trans (amp_one q)) hl)
  have hb := energy_small (q := q) (r := r+q-Q) hh (.inl (by rw [abs_le]; omega))
  have hs := energy_one (by omega : 0 < r) (by omega : r < Q)
  rw [amp_cost]
  exact (mul_le_mul (pow_le_pow_left₀ (ratio_pos hr hr').le he q) hb (energy_nonneg _ _)
    (pow_nonneg (zero_le_one.trans (amp_one _)) _)).trans
      (le_mul_of_one_le_left (zero_le_one.trans (by rw [← amp_cost]; exact cost_one q)) hs)

theorem down_cross {Q q : ℕ} {r : ℤ} (hr : 1 < r) (hr' : r < (Q : ℤ)-1)
    (hc : r < (q : ℤ)) (hq : q < Q) :
    energy Q (r+Q-q+1) ≤ ratio Q r ^ q * energy Q (r+1) * cost q := by
  have hh : 0 < Q := by omega
  have he : 1 ≤ ratio Q r * amplitude q := by
    have hu := scaled_upper (q := q) hh (r := r+1) (by rw [abs_le]; omega)
    have hl := scaled_one (by omega : 0 < r-1) (by omega : r-1 < Q)
    have ht := scaled_one (by omega : 0 < r+1) (by omega : r+1 < Q)
    rw [ratio, ← mul_div_mul_left _ _ (by positivity : (Q : ℝ) ≠ 0),
        div_mul_eq_mul_div, le_div_iff₀ (zero_lt_one.trans_le ht), one_mul]
    exact ((le_abs_self _).trans hu).trans
      (le_mul_of_one_le_left (zero_le_one.trans (amp_one q)) hl)
  have hb := energy_small (q := q) (r := r+Q-q+1) hh (.inr (by rw [abs_le]; omega))
  have hs := energy_one (by omega : 0 < r+1) (by omega : r+1 < Q)
  calc
    _ ≤ amplitude q ^ 2 := hb
    _ ≤ (ratio Q r * amplitude q)^q * energy Q (r+1) * amplitude q ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) hs)
    _ = _ := by rw [amp_cost, mul_pow]; ring

end TruthMines.Results.CircularTheta
