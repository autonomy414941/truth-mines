module

public import TruthMines.FractionalDP.Rates

/-!
# Explicit caps in terms of twice the logarithm of the degeneracy
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.FractionalDP

open Real

variable {t d : ℕ} {X L : ℝ}

/-- The live cap. Its dependence on t absorbs the weighted tuple count. -/
def cutoff (t : ℕ) (X : ℝ) : ℝ := 1 / X^(2*t+4)

/-- The stopping level for the mass in a monitored neighborhood. -/
def threshold (t d : ℕ) : ℝ :=
  log d - ((2*t+6 : ℕ) : ℝ)*log (2*log d)

theorem log_lb (hx : 128 ≤ X) : 1/2 ≤ log X := by
  have x : 0 < X := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr x)
  rw [log_inv] at h
  have h' : X⁻¹ ≤ 1/2 := by rw [← one_div, div_le_div_iff₀ x (by norm_num)]; linarith
  linarith

theorem cutoff_pos (t : ℕ) (hx : 128 ≤ X) : 0 < cutoff t X := by
  have x : 0 < X := by linarith
  unfold cutoff
  positivity

theorem small_cutoff (t : ℕ) (hx : 128 ≤ X) :
    cutoff t X ≤ 1/X^3 := by
  have x : 0 < X := by linarith
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith) (by omega))

theorem cutoff_le (t : ℕ) (hx : 128 ≤ X) : cutoff t X ≤ 1/4 := by
  have h : X ≤ X^3 := le_self_pow₀ (by linarith) (by decide)
  exact (small_cutoff t hx).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))

theorem cutoff_discount (hx : 128 ≤ X) (ht : (t : ℝ) ≤ X) :
    t*(2*cutoff t X) ≤ (2/X)/2 := by
  have x : 0 < X := by linarith
  have hh : X^2 ≤ X^3 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ X*(2*(1/X^3)) := by
      exact mul_le_mul ht (by linarith [small_cutoff t hx])
        (mul_nonneg (by norm_num) (cutoff_pos _ hx).le) x.le
    _ ≤ _ := by
      field_simp
      nlinarith

theorem cutoff_budget (hx : 128 ≤ X) (ht : (t : ℝ) ≤ X)
    (hl : 0 < L) (hlx : 2*L ≤ X) :
    2*(2/X*(2*L) + (4*cutoff t X*L*X^t)*(t*(2*L)^t)) ≤ 16/X*L := by
  have x : 0 < X := by linarith
  have h : 0 < cutoff t X := cutoff_pos _ hx
  have term : (4*cutoff t X*L*X^t)*(t*(2*L)^t) ≤ 4*L/X := by
    calc
      _ ≤ (4*cutoff t X*L*X^t)*(X*X^t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul ht (pow_le_pow_left₀ (by positivity) hlx t) (by positivity) x.le
      _ = 4*L/X^3 := by
        rw [cutoff, pow_add, Nat.mul_comm 2 t, pow_mul]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) x
        (le_self_pow₀ (by linarith) (by decide))
  simp only [div_eq_mul_inv] at term ⊢
  linarith

end TruthMines.FractionalDP
