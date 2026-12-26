/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Slices
public import TruthMines.Results.LogarithmicWaveContinuation.Decay
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation
open CubicNullContinuation

variable {n : ℕ} {r : ℝ} {u : Fin n → Profile}

theorem zero_angle (h : avg r (squares u) = 0) : avg r (squares (dy ∘ u)) ≤ 0 := by
  have hv (x y : ℝ) (i : Fin n) : ev (r,x,y) (dy (u i)) = 0 := by
    have hd := along_y (u i) r x y
    have h0 : HasDerivAt (fun t => (u i).val (r,x,t)) 0 y :=
      (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => mean_zero h.le x t i)
    exact hd.unique h0
  apply avg_nonpos
  intro x y
  simp [eval_squares, hv]

/-- Positivity of the square of ∂ᵧ²u + t u on a whole slice. -/
private theorem angular_step (u : Fin n → Profile) (r t : ℝ) :
    2*t*mass (dy ∘ u) r ≤ mass (dy ∘ (dy ∘ u)) r + t^2 * mass u r := by
  rw [← avg_mass, ← avg_mass, ← avg_mass, ← avg_cst, ← avg_cst, ← map_add]
  let B := ∑ i, u i * dy (u i)
  have h : avg r (cst (2*t) * dy B) = 0 := by rw [avg_cst, avg_dy, mul_zero]
  rw [← sub_zero (avg r (cst (2*t) * _)), ← h, ← map_sub]
  apply avg_mono
  intro x y
  simp only [B, squares, dy, diff_sum, diff_mul, map_add, map_sub, map_sum, map_mul,
    ev_cst, Function.comp_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linear_combination sq_nonneg
    (ev (r,x,y) (diff ey (diff ey (u i))) + t*ev (r,x,y) (u i))

private theorem moment_growth (u : Fin n → Profile) (r : ℝ) {t : ℝ} (ht : 0 < t)
    (h : t * mass u r < mass (dy ∘ u) r) {k : ℕ} (hk : 1 ≤ k) :
    t^k * mass u r < mass (dy^[k] ∘ u) r := by
  let F (j : ℕ) := mass (dy^[j] ∘ u) r
  have hs (j : ℕ) : t * F j < F (j+1) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      have he : 2*t*F (j+1) ≤ F (j+2) + t^2 * F j := by
        simpa only [F, Function.iterate_succ_apply', Function.comp_assoc, Function.comp_def]
          using angular_step (dy^[j] ∘ u) r t
      linarith only [he,mul_lt_mul_of_pos_left ih ht]
  change _ < F k
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one]; exact h
  | succ j hj ih =>
    apply lt_trans _ (hs j)
    rw [pow_succ', mul_assoc]
    exact mul_lt_mul_of_pos_left ih ht

/-- Interpolation at the ceiling of the negative log mass. This proof uses
only periodic integration by parts, so all the estimates are on the joint norm. -/
theorem spectral_bound {D : ℝ} (hD : 0 < D) (hp : 0 < mass u r) (hh : mass u r ≤ exp (-16))
    (hm : ∀ k : ℕ, 1 ≤ k → mass (dy^[k] ∘ u) r ≤ (D * (k:ℝ)^2 * (log (k+2:ℝ))^3)^k) :
    mass (dy ∘ u) r ≤ (32*exp 1*D) * allowance (mass u r) := by
  let h := -log (mass u r)
  have hh16 : 16 ≤ h := le_neg.mpr ((log_le_iff_le_exp hp).mpr hh)
  have h0 : 0 < h := by linarith
  have hl : 0 < log h := by linarith [log_large hh16]
  let k := ⌈h⌉₊
  have hk : 1 ≤ k := Nat.ceil_pos.mpr h0
  have hk1 : h ≤ (k:ℝ) := Nat.le_ceil _
  have hk2 : (k:ℝ) < h+1 := Nat.ceil_lt_add_one h0.le
  have hk3 : log (k+2:ℝ) ≤ 2 * log h := by
    have h1 := log_le_log (by positivity : (0:ℝ) < k+2)
      (show (k:ℝ)+2 ≤ h*h by nlinarith)
    rw [log_mul h0.ne' h0.ne'] at h1
    linarith
  let b := 32*D*h^2*(log h)^3
  have hb : 0 < b := by unfold b; positivity
  have hb' : D * (k:ℝ)^2 * (log (k+2:ℝ))^3 ≤ b := by
    have hk4 : 0 ≤ log (k+2:ℝ) := log_nonneg (by linarith)
    calc
      _ ≤ D * (2*h)^2 * (2*log h)^3 := by gcongr; linarith
      _ = b := by unfold b; ring
  have he : 1 ≤ (exp 1)^k * mass u r := by
    rw [← exp_nat_mul, mul_one]
    have hx : exp (-h) = mass u r := by simp [h, exp_log hp]
    rw [← hx, ← exp_add]
    exact one_le_exp (by linarith)
  by_contra! hn
  have hy : b*exp 1*mass u r < mass (dy ∘ u) r := by
    unfold b h
    unfold allowance at hn
    linarith only [hn]
  have hg := moment_growth u r (by positivity) hy hk
  have hn' : 0 ≤ D * (k:ℝ)^2 * (log (k+2:ℝ))^3 :=
    mul_nonneg (by positivity) (pow_nonneg (log_nonneg (by linarith)) _)
  apply hg.not_ge
  refine (hm k hk).trans ((pow_le_pow_left₀ hn' hb' k).trans ?_)
  rw [mul_pow b (exp 1), mul_assoc (b^k)]
  exact le_mul_of_one_le_right (by positivity) he

end TruthMines.Results.LogarithmicWaveContinuation
