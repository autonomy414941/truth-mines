module

public import TruthMines.Results.PositiveTwists.Nonlinear

/-! # Absolute Euler logarithms on the full initial half-plane -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

open scoped Classical

variable {ℓ p : Nat.Primes} {R : ℝ} {a a' : ℂ × ℂ} {t u : Free b} {k : ℕ}

def logTerm (F : Nat.Primes → ℕ → ℂ) (s : ℂ) (p : Nat.Primes) (n : ℕ) :=
  F p (n+1) / ((n+1 : ℕ) : ℂ) * inversePower p s ^ (n+1)

structure Absolute (f : Nat.Primes → ℕ → ℂ) : Prop where
  powers : ∀ p, Summable (f p)
  total : Summable (fun p => ∑' n, ‖f p n‖)

theorem Absolute.primes {f : Nat.Primes → ℕ → ℂ} (h : Absolute f) :
    Summable (fun p => ∑' n, f p n) :=
  .of_norm_bounded h.total (fun p => norm_tsum_le_tsum_norm (h.powers p).norm)

theorem absolute {F : Nat.Primes → ℕ → ℂ} (h : ∀ p k, ‖F p k‖ ≤ fixed b)
    {s : ℂ} (hs : 1 < s.re) : Absolute (logTerm F s) := by
  have hf := fixed_pos b
  have hg := summable_geometric_of_lt_one Prime.ratio_pos.le Prime.ratio_lt
  have he (p : Nat.Primes) (n : ℕ) :
      ‖logTerm F s p n‖ ≤ fixed b * pweight p s.re * Prime.ratio ^ n := by
    rw [logTerm, norm_mul, norm_pow, norm_div, norm_natCast, inversePower_norm, pow_succ',
      mul_assoc (fixed b)]
    have h1 : ‖F p (n+1)‖ / ((n+1:ℕ):ℝ) ≤ fixed b :=
      (div_le_self (norm_nonneg _) (by simp)).trans (h p _)
    have h2 := pw_pos p s.re
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h2.le (Prime.weight_ratio _ (by linarith)) _) h2.le)
      (by positivity) hf.le
  have hn (p : Nat.Primes) : Summable (fun n => ‖logTerm F s p n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (he p) (hg.mul_left _)
  refine ⟨fun p => (hn p).of_norm, ?_⟩
  refine .of_nonneg_of_le (fun p => tsum_nonneg fun n => norm_nonneg _) ?_
    (((pw_sum hs).mul_left (fixed b)).mul_right (∑' n : ℕ, Prime.ratio ^ n))
  intro p
  rw [← tsum_mul_left]
  exact (hn p).tsum_le_tsum (he p) (hg.mul_left _)

theorem reference_abs (Q : Quadratic ℓ) (i : Idx ℓ) {s : ℂ} (hs : 1 < s.re) :
    Absolute (logTerm (reference Q i) s) := by
  apply absolute (b := 1) _ hs
  intro p k
  exact (reference_size _ _ _ _).trans (by norm_num [fixed])

variable (Q : Quadratic ℓ) (S : Cutoff b ℓ R) (i : Idx ℓ)
variable (v : Free b → Nat.Primes → ℂ × ℂ) (t : Free b)

theorem term_eq (s : ℂ) :
    i.1.term (S.values Q.sign v t) i.2 s =
      logTerm (fun p => feed Q S.large (S.knobs p t (v t p)) i p) s := by
  funext p n
  rw [logTerm, inversePower_eq]
  rfl

theorem term_abs {s : ℂ} (hs : 1 < s.re) :
    Absolute (i.1.term (S.values Q.sign v t) i.2 s) := by
  rw [term_eq]
  exact absolute (b := b) (fun p k => (feed_size _ _ _ _ _ _).trans
    (le_add_of_nonneg_right zero_le_one)) hs

end Local

end TruthMines.Results.PositiveTwists
