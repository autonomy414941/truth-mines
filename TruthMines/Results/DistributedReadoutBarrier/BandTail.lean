module
public import TruthMines.Results.DistributedReadoutBarrier.BandDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Away from the middle weights the missing coupling forces a positive energy. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Band

open Real
variable {u h a : ℝ} {d : ℕ}

private theorem tail_step (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 ≤ h) (hs : 4*h ≤ a^2)
    {l : ℝ} (hl : a ≤ |l + h/2 - 1/2|) :
    √(1-l)*√(l+h) ≤ 1/2 - a^2/2 := by
  have ha2 : a^2 ≤ 1 := by nlinarith
  have hc : 0 ≤ 1/2 - a^2/2 := by linarith
  by_cases h1 : 0 ≤ 1-l
  · by_cases h2 : 0 ≤ l+h
    · have h3 := pow_le_pow_left₀ ha.le hl 2
      rw [sq_abs] at h3
      have hh1 : h^2 ≤ h := by nlinarith
      rw [← sq_le_sq₀ (by positivity) hc,mul_pow,sq_sqrt h1,sq_sqrt h2]
      nlinarith only [hs,h3,hh1,sq_nonneg (a^2),sq_nonneg a]
    · rw [sqrt_eq_zero_of_nonpos (le_of_not_ge h2),mul_zero]
      exact hc
  · rw [sqrt_eq_zero_of_nonpos (le_of_not_ge h1),zero_mul]
    exact hc

private theorem offset (ha : 0 < a) (hh : 0 ≤ h) (hdh : d*h ≤ a)
    (hu : 2*a < |u-1/2|) {i : ℕ} (hi : i < d) :
    a ≤ |level u h i + h/2 - 1/2| := by
  have ht := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ d by exact_mod_cast hi) hh
  have hz : 0 ≤ i*h := by positivity
  unfold level
  rcases lt_abs.mp hu with hu' | hu'
  · exact (by linarith : a ≤ u+i*h+h/2-1/2).trans (le_abs_self _)
  · exact (by linarith : a ≤ -(u+i*h+h/2-1/2)).trans (neg_le_abs _)

public theorem tail (ha : 0 < a) (ha1 : a ≤ 1) (hh : 0 ≤ h) (hdh : d*h ≤ a)
    (hs : 4*h ≤ a^2) (hu0 : -(d*h) ≤ u) (hu1 : u ≤ 1)
    (hu : 2*a < |u-1/2|) (x : ℕ → ℝ) :
    a^3/2 * size d x ≤ chain d u h x + 2 * a * border d x := by
  have hc : ∀ i < d, √(1-level u h i)*√(level u h (i+1)) ≤ 1/2 - a^2/2 := by
    intro i hi
    rw [level_next]
    exact tail_step ha ha1 hh hs (offset ha hh hdh hu hi)
  have hd := diagonal_bound x hc
  have hpos : 0 ≤ 1/2 - a^2/2 := by nlinarith
  have hm : 0 ≤ linear d (fun i => |x i|) := by unfold linear; positivity
  have hl : a^2 / 2 * size d x ≤ chain d u h x + border d x / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hu1 (sq_nonneg (x 0))
    have h2 := mul_le_mul_of_nonneg_right (show 1-level u h d ≤ 1 from by
      unfold level; linarith) (sq_nonneg (x d))
    have h3 := mul_nonneg hpos (show 0 ≤ border d x / 2 + 2*linear d (fun i => |x i|) from
      add_nonneg (div_nonneg (border_pos d x) (by norm_num)) (by positivity))
    unfold border at hd h3 ⊢
    linarith only [hd,h1,h2,h3]
  linarith only [mul_le_mul_of_nonneg_left hl ha.le,
    mul_le_mul_of_nonneg_right ha1 (chain_pos d u h x),mul_nonneg ha.le (border_pos d x)]

end Band

end
end TruthMines.Results.DistributedReadoutBarrier
