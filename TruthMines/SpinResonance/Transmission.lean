module

public import TruthMines.SpinResonance.Barrier
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public noncomputable section

namespace TruthMines.SpinResonance

open Finset

/-- Cost of the internal barrier. This is a lower bound on transmission
from either end, valid throughout the energy window. -/
def coupling (v : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, (v i + 2)⁻¹

def backward (v : ℕ → ℝ) (n : ℕ) (i : ℕ) := v (n - 1 - i)

theorem coupling_backward (v : ℕ → ℝ) (n : ℕ) :
    coupling (backward v n) n = coupling v n :=
  prod_range_reflect (fun j => (v j + 2)⁻¹) n

theorem coupling_le {v : ℕ → ℝ} {n : ℕ} (hv : ∀ i < n, 256 ≤ v i)
    {E : ℝ} (hE : -2 ≤ E) : coupling v n ≤ through v E n := by
  induction n generalizing v with
  | zero => simp [coupling, through]
  | succ n ih =>
    have hv' : ∀ i < n, 256 ≤ v (i+1) := fun i hi => hv (i+1) (by omega)
    have h0 := hv 0 (Nat.succ_pos _)
    have h : (v 0 + 2)⁻¹ ≤ shift v E (n+1) := by
      rw [shift]
      apply inv_anti₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      exact max_le (by linarith) (by linarith [(shift_range (fun i => v (i+1)) E n).1])
    rw [coupling, prod_range_succ', mul_comm, through]
    apply mul_le_mul h (ih (v := fun i => v (i+1)) hv') _ (shift_range _ _ _).1
    exact prod_nonneg fun i hi => inv_nonneg.mpr (by linarith [hv' i (mem_range.mp hi)])

theorem coupling_bounds {v : ℕ → ℝ} {n : ℕ} {W : ℝ} (hW : 512 ≤ W)
    (hv : ∀ i < n, 256 ≤ v i ∧ v i ≤ W) :
    ((2*W)⁻¹)^n ≤ coupling v n ∧ coupling v n ≤ 1 := by
  have hp : 0 < W := by linarith
  constructor
  · rw [coupling, ← card_range n, ← prod_const, card_range]
    exact prod_le_prod₀ (fun i hi => by positivity) (fun i hi =>
      inv_anti₀ (by linarith [(hv i (mem_range.mp hi)).1]) (by linarith [(hv i (mem_range.mp hi)).2]))
  · rw [coupling]
    apply prod_le_one₀
    · exact fun i hi => inv_nonneg.mpr (by linarith [(hv i (mem_range.mp hi)).1])
    · exact fun i hi => inv_le_one_of_one_le₀ (by linarith [(hv i (mem_range.mp hi)).1])

theorem outer_bound {v : ℕ → ℝ} {n : ℕ} {W E : ℝ} (hW : 512 ≤ W) (hE : E ≤ 2)
    (hv : ∀ i < n, W / 2 ≤ v i) : through v E n ≤ (4/W)^n := by
  have hp : 0 < W := by linarith
  induction n generalizing v with
  | zero => simp [through]
  | succ n ih =>
    have h : shift v E (n+1) ≤ 4/W := by
      rw [shift, ← inv_div]
      apply inv_anti₀ (by positivity)
      apply le_max_of_le_right
      linarith [hv 0 (Nat.succ_pos _), (shift_range (fun i => v (i+1)) E n).2]
    rw [through, pow_succ']
    exact mul_le_mul h (ih (v := fun i => v (i+1)) (fun i hi => hv (i+1) (by omega)))
      (through_pos _ _ _).le (by positivity)

def buffer (n : ℕ) := 2*n+2

theorem leakage_small {v w : ℕ → ℝ} {n : ℕ} {W E : ℝ} (hW : 512 ≤ W) (hE : E ≤ 2)
    (hv : ∀ i < n, 256 ≤ v i ∧ v i ≤ W)
    (hw : ∀ i < buffer n, W / 2 ≤ w i) :
    through w E (buffer n) ≤ coupling v n / 128 := by
  have hp : 0 < W := by linarith
  have h : (4/W)^2 ≤ (2*W)⁻¹ := by
    field_simp
    linarith
  have h' : (4/W)^2 ≤ 1/128 := by
    apply h.trans
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  apply (outer_bound hW hE hw).trans
  rw [buffer, pow_add, pow_mul, div_eq_mul_one_div (coupling v n)]
  exact mul_le_mul ((pow_le_pow_left₀ (sq_nonneg _) h n).trans (coupling_bounds hW hv).1)
    h' (sq_nonneg _) ((coupling_bounds hW hv).1.trans' (by positivity))

end TruthMines.SpinResonance
