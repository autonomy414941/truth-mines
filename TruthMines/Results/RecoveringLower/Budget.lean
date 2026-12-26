module

public import TruthMines.Results.RecoveringLower.Margins

/-!
# Total expected cost of the forbidden edges
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

def density (m : ℕ) : ℝ := ((2:ℝ)^(118529*m))⁻¹

theorem density_pos (m : ℕ) : 0 < density m := by unfold density; positivity

theorem density_lt {m : ℕ} (hm : 0 < m) : density m < 1 := by
  apply inv_lt_one_of_one_lt₀
  apply one_lt_pow₀ (by norm_num)
  omega

private theorem scale_margin (m r : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a : ℝ) (h : 31040*log x + 137920*log y - r*118529*log 2 - a ≤ 50430*log 2) :
    x^(31040*m) * y^(137920*m) * density m ^r / exp (m*a) ≤ (2:ℝ)^(50430*m) := by
  have hp := density_pos m
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp,log_pow,density,log_inv,log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)]

private theorem pairs (m : ℕ) :
    charge (density m) (edges (@close (31040*m) (137920*m))) ≤ (2:ℝ)^(50430*m) := by
  apply (close_cost (density_pos m).le).trans
  have he : cutoff (137920*m) * log z = m * (2829/10000*137920*log z) := by
    unfold cutoff
    push_cast
    ring
  rw [he]
  apply scale_margin _ _ (by norm_num) (by norm_num [z])
  push_cast
  exact pair_margin

private theorem triples (m : ℕ) (b : Bool) :
    charge (density m) (edges (@triple (31040*m) (137920*m) b)) ≤ (2:ℝ)^(50430*m) := by
  apply (triple_cost b (density_pos m).le).trans
  have he : ((137920*m : ℕ) : ℝ)/2*log v + cutoff (137920*m)*log w =
      m * (137920/2*log v + 2829/10000*137920*log w) := by
    unfold cutoff
    push_cast
    ring
  rw [he]
  apply scale_margin _ _ (by norm_num) (by norm_num)
  push_cast
  exact triple_margin

private theorem quads (m : ℕ) (b : Bool) :
    charge (density m) (edges (@quad (31040*m) (137920*m) b)) ≤ (2:ℝ)^(50430*m) := by
  apply (quad_cost b (density_pos m).le).trans
  have he : 2*((137920*m : ℕ) : ℝ)*log u = m * (2*137920*log u) := by
    push_cast
    ring
  rw [he]
  apply scale_margin _ _ (by norm_num) (by norm_num [u])
  push_cast
  exact quad_margin

theorem budget (m : ℕ) :
    charge (density m) (forbidden (31040*m) (137920*m)) ≤ 5*(2:ℝ)^(50430*m) := by
  have h := charge_union (A := Word (31040*m) (137920*m)) (density_pos m).le
  unfold forbidden
  apply (h _ _).trans
  refine (add_le_add (h _ _) (quads m false)).trans ?_
  refine (add_le_add_left (add_le_add (h _ _) (quads m true)) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add (h _ _) (triples m false)) _) _).trans ?_
  linarith only [pairs m,triples m true]

end TruthMines.RecoveringLower
