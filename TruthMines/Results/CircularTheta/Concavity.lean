module

public import TruthMines.Results.CircularTheta.KernelBounds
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
## A discrete log-concavity estimate

A ratio with a two-unit step can be compared with the ratio for a full
step of length q. Clearing the fractional powers makes all of the bounds
polynomial. This is what lets us telescope all the way across one period.
-/

theorem sin_det {Q : ℕ} {a b d : ℤ} (ha : 0 < a) (hb : a ≤ b) (hb' : b < Q)
    (hd : 0 < d) (hd' : d < Q) : S Q a * S Q (b+d) ≤ S Q (a+d) * S Q b := by
  have he : S Q (a+d) * S Q b - S Q a * S Q (b+d) = S Q d * S Q (b-a) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, S_S, S_S, S_S]
    rw [show a - (b+d) = -(d+(b-a)) by ring, C_neg]
    ring_nf
  have hs : 0 ≤ S Q (b-a) := by
    rcases hb.eq_or_lt with h|h
    · simp [h]
    · exact (S_pos (by omega) (by omega)).le
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (S_pos hd hd').le hs)

def ratio (Q : ℕ) (r : ℤ) := S Q (r-1) / S Q (r+1)

theorem ratio_pos {Q : ℕ} {r : ℤ} (hr : 1 < r) (hr' : r < (Q : ℤ)-1) :
    0 < ratio Q r :=
  div_pos (S_pos (by omega) (by omega)) (S_pos (by omega) (by omega))

theorem ratio_unit {Q : ℕ} {r t : ℤ} (hr : 1 < r) (hr' : r < (Q : ℤ)-1)
    (ht : r ≤ t) (ht' : t+1 < Q) :
    ratio Q r * S Q (t+1)^2 ≤ S Q t ^ 2 := by
  have h₀ := S_pos (by omega : 0 < r) (by omega : r < Q)
  have h₁ := S_pos (by omega : 0 < t) (by omega : t < Q)
  have h₂ := S_pos (by omega : 0 < r+1) (by omega : r+1 < Q)
  have h₃ := S_pos (by omega : 0 < t+1) ht'
  have ha := sin_det (a := r-1) (b := t) (d := 1) (Q := Q)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [sub_add_cancel] at ha
  have hb := sin_det (a := r) (b := t) (d := 1) (Q := Q)
    (by omega) ht (by omega) (by omega) (by omega)
  rw [ratio, div_mul_eq_mul_div, div_le_iff₀ h₂]
  calc
    _ = S Q (r-1) * S Q (t+1) * S Q (t+1) := by ring
    _ ≤ S Q r * S Q t * S Q (t+1) := mul_le_mul_of_nonneg_right ha h₃.le
    _ = S Q r * S Q (t+1) * S Q t := by ring
    _ ≤ S Q (r+1) * S Q t * S Q t := mul_le_mul_of_nonneg_right hb h₁.le
    _ = _ := by ring

theorem ratio_block {Q q : ℕ} {r a : ℤ} (hr : 1 < r) (hr' : r < (Q : ℤ)-1)
    (ha : r-1 ≤ a) (hq : 2 ≤ q) (ha' : a+q < Q) :
    ratio Q r ^ q * S Q (a+q)^2 ≤ S Q a ^ 2 := by
  have hp := ratio_pos hr hr'
  induction q, hq using Nat.le_induction with
  | base =>
    have h := sin_det (Q := Q) (a := r-1) (b := a) (d := 2)
      (by omega) ha (by omega) (by omega) (by omega)
    rw [show r-1+2 = r+1 by ring] at h
    have hh : ratio Q r * S Q (a+2) ≤ S Q a := by
      rw [ratio, div_mul_eq_mul_div, div_le_iff₀ (S_pos (by omega) (by omega)), mul_comm (S Q a)]
      exact h
    have h₁ := S_pos (q := Q) (by omega : 0 < a+2) (by omega)
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hh _
  | succ n hn ih =>
    have h := ratio_unit hr hr' (t := a+n) (by omega) (by omega)
    rw [pow_succ, mul_assoc, Nat.cast_succ, ← add_assoc]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hp.le n)).trans (ih (by omega))

theorem ratio_reverse {Q q : ℕ} {r : ℤ} (hr : 1 < r) (hr' : r < (Q : ℤ)-1)
    (hq : 2 ≤ q) (h : (q : ℤ) ≤ r) :
    S Q (r-q+1)^2 ≤ ratio Q r ^ q * S Q (r+1)^2 := by
  have hQ : 0 < Q := by omega
  have hu := ratio_block (Q := Q) (q := q) (r := (Q : ℤ)-r) (a := (Q : ℤ)-r-1)
    (by omega) (by omega) le_rfl hq (by omega)
  have h₁ : (Q : ℤ)-r-1+q = (Q : ℤ)-(r-q+1) := by ring
  have h₂ : (Q : ℤ)-r-1 = (Q : ℤ)-(r+1) := by ring
  have h₃ : (Q : ℤ)-r+1 = (Q : ℤ)-(r-1) := by ring
  rw [ratio, h₁, h₂, h₃, S_reflect hQ, S_reflect hQ, S_reflect hQ,
    ← inv_div, ← ratio, inv_pow, inv_mul_le_iff₀ (pow_pos (ratio_pos hr hr') q)] at hu
  exact hu

end TruthMines.Results.CircularTheta
