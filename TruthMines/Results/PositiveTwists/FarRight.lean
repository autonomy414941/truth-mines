module

public import TruthMines.Results.PositiveTwists.SourceSize

/-! # Absolute convergence controls the whole region to the right of two -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

open Native Infinity

variable {Q : Quadratic ℓ} {b : ℕ} {U a : ℝ} {move : Bool}
variable {V : Nat.Primes → Multiset ℂ} {Y : Idx ℓ → ℂ → ℂ}

variable (h : Model Q b U a move V Y) (i : Idx ℓ)

theorem term_mono (V : Nat.Primes → Multiset ℂ) (p : Nat.Primes) (n : ℕ) (hs : 2 ≤ s.re) :
    ‖i.1.term V i.2 s p n‖ ≤ ‖i.1.term V i.2 2 p n‖ := by
  simp only [Test.term, ← inversePower_eq, norm_mul, norm_pow, inversePower_norm, show (2:ℂ).re = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pw_pos _ _).le (pw_anti p hs) _)
    (by positivity)

def rightCost (i : Idx ℓ) (V : Nat.Primes → Multiset ℂ) :=
  Real.exp (∑' p, ∑' n, ‖i.1.term V i.2 2 p n‖)

include h

theorem absolute_bound (hs : 2 ≤ s.re) :
    ‖exp (∑' p, ∑' n, i.1.term V i.2 s p n)‖ ≤ rightCost i V := by
  have ha := (initial i h (s := 2) (by norm_num)).1
  rw [norm_exp, rightCost, Real.exp_le_exp]
  apply (re_le_norm _).trans
  apply bound_series ha.total
  intro p
  exact bound_series (ha.powers p).norm fun n => term_mono i V p n hs

theorem far_right (hs : 2 ≤ s.re) :
    ‖result Q Y i s‖ ≤ rightCost i V * (1+‖s‖)^2 * ‖i.1.arch b U i.2 s‖ := by
  rw [(initial i h (by linarith : 1 < s.re)).2, norm_mul, norm_mul, mul_comm,
    ← mul_assoc]
  have he := absolute_bound h i hs
  have hp : 0 ≤ rightCost i V := (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul he (clear_le i s) (norm_nonneg _) hp)
    (norm_nonneg _)

end Growth

end TruthMines.Results.PositiveTwists
