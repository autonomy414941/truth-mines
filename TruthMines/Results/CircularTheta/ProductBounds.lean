module

public import TruthMines.Results.CircularTheta.Passage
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
## Telescoping between consecutive wraps

For j below the cutoff the q-th power of the product times the energy
at the next phase stays bounded. A companion estimate in the opposite
direction prevents collapse at the last index.
-/

namespace Grid
variable (g : Grid)

def budget : ℝ := amplitude g.q ^ 2 * cost g.q ^ g.p

theorem budget_one : 1 ≤ g.budget :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (amp_one _)) (one_le_pow₀ (cost_one _))

namespace Near
variable {g G : Grid} (h : g.Near G)
include h

theorem upper_chain {j : ℕ} (hj : j < G.p) :
    g.product G j ^ g.q * energy G.q (g.phase G (j+1)) ≤
      amplitude g.q ^ 2 * cost g.q ^ g.turns G (j+1) := by
  have hc := zero_le_one.trans (cost_one g.q)
  have hl := h.larger
  induction j with
  | zero =>
    have he : g.phase G 1 = g.q := by
      unfold phase
      rw [Nat.cast_one, mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [zero_add, product_zero, one_pow, one_mul, he]
    exact (energy_small G.hq (Or.inl (by rw [abs_le]; omega : |(g.q : ℤ)| ≤ (g.q : ℤ)+2))).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (cost_one _)))
  | succ j ih =>
    specialize ih (by omega)
    rw [h.walk hj, mul_pow, mul_assoc]
    have hp := pow_nonneg (g.product_pos (G := G) (j := j) (by omega)).le g.q
    obtain ⟨ha,hb⟩ := h.inside (by omega) hj
    rcases h.passage (j+1) with ⟨he,ht⟩|⟨he,ht⟩
    · rw [he,ht]
      have h' := (g.phase_mem G (j+1+1)).2
      rw [he] at h'
      have hs := ratio_block ha hb (a := g.phase G (j+1)) (q := g.q) (by omega)
        (by have := g.large; omega) h'
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ hp
      unfold energy
      rw [mul_pow, mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    · rw [he,ht,pow_succ (cost g.q),← mul_assoc (amplitude _ ^ 2)]
      have h' := (g.phase_mem G (j+1+1)).1
      rw [he] at h'
      have he' := up_cross ha hb (by omega) hl
      apply le_trans (mul_le_mul_of_nonneg_left he' hp)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih hc

theorem bound {j : ℕ} (hj : j < G.p) :
    g.product G j ^ g.q * energy G.q (g.phase G (j+1)) ≤ g.budget := by
  apply (h.upper_chain hj).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (cost_one _) (h.turn_bound hj))
    (sq_nonneg _)

theorem lower_chain {j : ℕ} (hj : j < G.p) :
    1 ≤ g.product G j ^ g.q * energy G.q (g.phase G j + 1) * cost g.q ^ g.turns G j := by
  have hc := zero_le_one.trans (cost_one g.q)
  have hl := h.larger
  induction j with
  | zero =>
    rw [product_zero, phase_zero, turns_zero, pow_zero, mul_one, one_pow, one_mul, zero_add]
    exact energy_one (by omega) (by have := G.large; omega)
  | succ j ih =>
    specialize ih (by omega)
    rw [h.walk hj, mul_pow]
    have hp := pow_nonneg (g.product_pos (G := G) (j := j) (by omega)).le g.q
    obtain ⟨ha,hb⟩ := h.inside (by omega) hj
    have hr := g.phase_mem G j
    apply ih.trans
    rcases h.passage j with ⟨he,ht⟩|⟨he,ht⟩
    · rw [ht]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      have hh := ratio_reverse (q := g.q) ha hb (by have := g.large; omega) (by omega)
      rw [show g.phase G (j+1) - g.q + 1 = g.phase G j + 1 by omega] at hh
      unfold energy
      rw [mul_pow, mul_pow, mul_left_comm (ratio _ _ ^ _)]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    · rw [ht, pow_succ, mul_comm (cost _ ^ _), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
      rw [mul_assoc, mul_assoc (g.product _ _ ^ _)]
      apply mul_le_mul_of_nonneg_left _ hp
      have hh := down_cross ha hb (by omega) hl
      rw [show g.phase G (j+1)+G.q-g.q+1 = g.phase G j+1 by omega] at hh
      rw [← mul_assoc]
      exact hh

theorem last_bound :
    1 ≤ g.product G (G.p-1) ^ g.q * g.budget := by
  have hp := G.hp
  have hh := h.lower_chain (j := G.p-1) (by omega)
  have hq := g.large
  have ht := h.passage (G.p-1)
  rw [Nat.sub_add_cancel hp] at ht
  have hr := g.phase_mem G (G.p-1)
  have he := h.last_phase
  have hu : energy G.q (g.phase G (G.p-1)+1) ≤ amplitude g.q ^ 2 := by
    apply energy_small G.hq
    right; rw [abs_le]; omega
  rw [mul_assoc] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _
    (pow_nonneg (g.product_pos (G := G) (j := G.p-1) (by omega)).le _)
  exact mul_le_mul hu (pow_le_pow_right₀ (cost_one _) (h.turn_bound (by omega)))
    (pow_nonneg (zero_le_one.trans (cost_one _)) _) (sq_nonneg _)

end Near
end Grid

end TruthMines.Results.CircularTheta
