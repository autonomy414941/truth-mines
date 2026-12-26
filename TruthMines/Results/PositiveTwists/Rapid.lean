module

public import TruthMines.Results.PositiveTwists.GammaOrder

/-! # Arbitrary polynomial decay of the archimedean product in the right half-plane -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

open Infinity

/-- The constant may depend on the decay exponent. -/
def Rapid (f : ℂ → ℂ) := ∀ n : ℕ, Bound (fun s => (1+‖s‖)^n * ‖f s‖)

variable {f g : ℂ → ℂ}

theorem Rapid.bound (hf : Rapid f) : Bound (fun s => ‖f s‖) := by
  simpa only [pow_zero,one_mul] using hf 0

theorem Rapid.mul (hf : Rapid f) (hg : Bound (fun s => ‖g s‖)) : Rapid (fun s => f s * g s) := by
  intro n
  simpa only [norm_mul, mul_assoc] using (hf n).mul hg (fun _ _ => norm_nonneg _)

theorem Rapid.left (hf : Bound (fun s => ‖f s‖)) (hg : Rapid g) : Rapid (fun s => f s * g s) := by
  rw [show (fun s => f s * g s) = (fun s => g s * f s) by funext; exact mul_comm _ _]
  exact hg.mul hf

theorem Rapid.pow (hf : Rapid f) {n : ℕ} (hn : 1 ≤ n) : Rapid (fun s => f s ^ n) := by
  obtain _|n := n
  · omega
  have he : Bound (fun s => ‖f s ^ n‖) := by
    simpa only [norm_pow] using hf.bound.pow n (fun _ => norm_nonneg _)
  simp_rw [pow_succ']
  exact hf.mul he

theorem factor_size (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    ‖χ.gammaFactor s‖ ≤ ‖Gamma (argument χ s)‖ := by
  rw [← factor_exp χ hs, ← (gammaLog_spec (arg_pos χ hs)).2.1, factor,
    norm_exp, norm_exp, Real.exp_le_exp, sub_re, re_ofReal_mul]
  exact sub_le_self _ (mul_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))
    (arg_pos _ hs).le)

theorem shifted (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w.re = 0) :
    Rapid (fun s => χ.gammaFactor (s+w)) := by
  intro n
  have hg := gamma_translate χ hw n
  refine ((Bound.constant ((10+4*‖w‖)^n)).mul hg ?_).mono ?_
  · intro t ht
    exact (Real.Gamma_pos_of_pos (by linarith [argument_large χ hw ht, Nat.cast_nonneg (α := ℝ) n])).le
  intro s hs
  have hp : 0 < (s+w).re := by rw [add_re, hw]; linarith
  have h1 := pow_le_pow_left₀ (by positivity) (argument_norm χ hw hs) n
  apply (mul_le_mul h1 (factor_size χ hp) (norm_nonneg _) (by positivity)).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (gamma_decay _ (arg_pos χ hp)) (by positivity)

theorem conductor_bound (q : ℕ) [NeZero q] :
    Bound (fun s => ‖(q:ℂ)^(s/2)‖) := by
  have h := Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast NeZero.pos q)
  refine ⟨Real.log q, h, ?_⟩
  intro s _
  dsimp only
  rw [← conductor_exp q s, Infinity.conductor, norm_exp, Real.exp_le_exp, re_ofReal_mul, div_ofNat_re]
  exact mul_le_mul_of_nonneg_left (by
    linarith [le_abs_self s.re, abs_nonneg s.re, gauge_large s.re]) h

end Growth

end TruthMines.Results.PositiveTwists
