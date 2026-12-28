module

public import TruthMines.Results.WilsonWeakCoupling.Edge

/-!
# Mean-square bounds on the two transported strip boundaries
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L : ℕ} [NeZero L]

variable {r : ℕ} {U : Field L} {Q : Directions} {R B : ℝ} {F : Frame L} {i : Fin 3}

/-- Conditions for a single pass. Only in the one-strip case is a
holonomy estimate needed. For multiple strips the diameter suffices. -/
structure Stage (U : Field L) (Q : Directions) (r : ℕ) (R B : ℝ) (i : Fin 3)
    (F : Frame L) : Prop where
  control : Control U Q R
  pos : 0 < B
  step : 0 < r
  small : (r:ℝ)^2 * R^2 ≤ B
  large : r ≠ L → 4 * (L:ℝ)^3 ≤ (r:ℝ)^2 * B
  center : ∀ j, chord (Q j) 1 ≤ 4 / r
  prev : ∀ j < i, delta F (move U Q j F)^2 ≤ B
  hol : r = L → ∀ j, delta F ((move U Q j)^[L] F)^2 ≤ (r:ℝ)^2 * B

private theorem shifted_sq {P T : Frame L → Frame L} {C K : ℝ} {n : ℕ}
    (hp : IsMotion P) (hs : ∀ G, delta (P (T G)) (T (P G)) ≤ C)
    (he : delta F (T F)^2 ≤ K) (hc : (r:ℝ)^2 * C^2 ≤ K) (hn : n ≤ 2*r) :
    delta (P^[n] F) (T (P^[n] F))^2 ≤ 10*K := by
  have h : (n:ℝ) ≤ 2*r := by exact_mod_cast hn
  have h₁ : ((n:ℝ) * C)^2 ≤ 4*K := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg C), hc]
  exact (pow_le_pow_left₀ (delta_nonneg _ _) (moved_error hp hs n F) 2).trans
    (by linarith only [he, h₁, sq_nonneg (delta F (T F) - n*C)])

namespace Stage

variable (h : Stage U Q r R B i F) (P : Cut L r) (d : ZMod L)

include h

theorem boundary_gap :
    delta (P.left U Q i F d) (P.right U Q i F d)^2 ≤ (r:ℝ)^2 * B := by
  by_cases he : r = L
  · rw [P.mismatch, P.full d he]
    exact h.hol he i
  · rw [delta_sq]
    refine le_trans ?_ (h.large he)
    have hv : 4 * (L:ℝ)^3 = ∑ _ : Site L, (4:ℝ) := by simp [mul_comm]
    rw [hv]
    exact Finset.sum_le_sum fun _ _ =>
      (pow_le_pow_left₀ (chord_nonneg _ _) (chord_le_two _ _) 2).trans (by norm_num)

theorem across (j : Fin 3) (hj : j < i) :
    ∑ x, (err U Q (P.left U Q i F d) j x + err U Q (P.right U Q i F d) j x) ≤
      20*B := by
  rw [Finset.sum_add_distrib]
  unfold err
  rw [← delta_sq, ← delta_sq]
  have hs := P.upper d
  have hl := shifted_sq (back_motion U Q i) (h.control.back_swap i j) (h.prev j hj)
    h.small (n := P.a d) (by omega)
  have hr := shifted_sq (move_motion U Q i) (h.control.swap i j) (h.prev j hj)
    h.small (n := P.b d) (by omega)
  exact (add_le_add hl hr).trans_eq (by ring)

theorem cycle (he : r = L) (j : Fin 3) :
    ∑ x, turn U Q (P.left U Q i F d) j x ≤ 10*((r:ℝ)^2 * B) := by
  unfold turn
  rw [← delta_sq]
  have hc (G) : delta (back U Q i ((move U Q j)^[L] G))
      ((move U Q j)^[L] (back U Q i G)) ≤ L * R := by
    rw [delta_comm]
    exact swap_power (move_motion U Q j)
      (fun X => (delta_comm _ _).le.trans (h.control.back_swap i j X)) L G
  have hs := P.upper d
  apply shifted_sq (back_motion U Q i) hc (h.hol he j) _ (by omega : P.a d ≤ 2*r)
  rw [mul_pow, ← he]
  exact mul_le_mul_of_nonneg_left h.small (sq_nonneg _)

theorem charge_sum (j : Fin 3) :
    ∑ x, P.charge U Q i F d j x ≤ 31*B := by
  have hp := h.pos
  have hr : 0 < (r:ℝ)^2 := by have := h.step; positivity
  have ha := h.boundary_gap P d
  rw [delta_sq] at ha
  unfold Cut.charge
  simp only [Finset.sum_add_distrib]
  apply le_trans (b := (B + 20*B) + 10*B) _ (by linarith)
  apply add_le_add
  · apply add_le_add
    · rw [← Finset.sum_div, div_le_iff₀ hr, mul_comm B]
      exact ha
    · by_cases hj : j < i
      · simp only [ite_eq_left hj]
        exact h.across P d j hj
      · simp [hj]; positivity
  · by_cases he : r = L
    · simp only [ite_eq_left he]
      rw [← Finset.sum_div, div_le_iff₀ hr]
      exact (h.cycle P d he j).trans_eq (by ring)
    · simp [he]; positivity

end Stage

end TruthMines.WilsonWeakCoupling
