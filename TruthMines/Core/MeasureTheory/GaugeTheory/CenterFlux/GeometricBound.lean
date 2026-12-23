module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# The finite geometric maximum principle for reflection-positive correlators

A nonnegative, log-convex finite sequence bounded by a geometric sequence
at both endpoints stays below it. The proof also covers zeros: a first
strict crossing forces the successive ratios to stay strictly above the
geometric growth rate all the way to the right endpoint.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

theorem geometric_bound {g : ℕ → ℝ} {M : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hn : ∀ i ≤ M, 0 ≤ g i)
    (hl : ∀ i, i+2 ≤ M → g (i+1)^2 ≤ g i * g (i+2))
    (h0 : g 0 ≤ 1) (hM : g M ≤ s^M) :
    ∀ i ≤ M, g i ≤ s^i := by
  have step {k : ℕ} (hk : k+2 ≤ M) (above : s^(k+1) < g (k+1))
      (rise : s * g k < g (k+1)) :
      s^(k+2) < g (k+2) ∧ s * g (k+1) < g (k+2) := by
    have hpos : 0 < g (k+1) := (pow_nonneg hs _).trans_lt above
    have hprod := mul_lt_mul_of_pos_right rise hpos
    have hnext : s * g (k+1) < g (k+2) := by
      by_contra! hb
      have hup := mul_le_mul_of_nonneg_left hb (hn k (by omega))
      nlinarith only [hprod, hup, hl k hk]
    refine ⟨?_, hnext⟩
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right above.le hs).trans_lt ((mul_comm _ _).le.trans_lt hnext)
  have forward (k : ℕ) (hk : k+1 ≤ M) (above : s^(k+1) < g (k+1))
      (rise : s * g k < g (k+1)) : False := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
    have all (j : ℕ) (hj : k+1+j ≤ M) :
        s^(k+1+j) < g (k+1+j) ∧ s*g (k+j) < g (k+1+j) := by
      induction j with
      | zero => simpa using And.intro above rise
      | succ j ih =>
        have h1 : k+1+j = k+j+1 := by omega
        have h2 : k+1+(j+1) = k+j+2 := by omega
        obtain ⟨a,b⟩ := ih (by omega)
        rw [h1] at a b
        have h := step (k:=k+j) (by omega) a b
        simpa only [h2, Nat.add_assoc] using h
    exact (not_lt_of_ge hM) (by simpa only [← hr] using (all r (by omega)).1)
  intro i hi
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have hp := ih (by omega)
    by_contra! h
    have hr : s*g i < g (i+1) :=
      (mul_le_mul_of_nonneg_left hp hs).trans_lt (by simpa only [pow_succ, mul_comm s] using h)
    exact forward i hi h hr

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
