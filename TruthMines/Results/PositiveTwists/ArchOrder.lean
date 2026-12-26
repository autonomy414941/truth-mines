module

public import TruthMines.Results.PositiveTwists.Rapid
public import TruthMines.Results.PositiveTwists.Divisor

/-! # Order and arbitrary vertical decay for all three archimedean products -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Growth

open scoped Classical

variable {q : ℕ} {s z : ℂ} {ℓ : Nat.Primes}

open Infinity

theorem gamma_pair (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Rapid (fun s => χ.gammaFactor (s+T*I) * χ.gammaFactor (s-T*I)) := by
  have hp := shifted χ (w := T*I) (by simp)
  have hm := shifted χ (w := -(T*I)) (by simp)
  simp_rw [sub_eq_add_neg]
  exact hp.mul hm.bound

theorem norm_pow_bound {f : ℂ → ℂ} (h : Bound (fun s => ‖f s‖)) (n : ℕ) :
    Bound (fun s => ‖f s ^ n‖) := by
  simpa only [norm_pow] using h.pow n (fun _ => norm_nonneg _)

theorem arch_order {b : ℕ} (hb : 7 ≤ b) (U : ℝ) (i : Idx ℓ) :
    Rapid (i.1.arch b U i.2) := by
  have hp := (gamma_pair i.2.η (i.1.shift U)).pow
    (show 1 ≤ i.1.same b from le_trans (by omega) (many hb i.1))
  have hc := norm_pow_bound (conductor_bound i.2.q) (i.1.degree b)
  have hu : Bound (fun s => ‖i.2.η.gammaFactor s‖) := by
    simpa only [add_zero] using (shifted i.2.η (w := 0) (by simp)).bound
  exact (Rapid.left hc hp).mul (norm_pow_bound hu (i.1.mixed b))

theorem product_bound {b : ℕ} (hb : 7 ≤ b) (U : ℝ) (i : Idx ℓ) (K : ℝ) (n : ℕ) :
    Bound (fun s => K * (1+‖s‖)^n * ‖i.1.arch b U i.2 s‖) := by
  simp_rw [mul_assoc]
  exact (Bound.constant K).mul (arch_order hb U i n) (fun _ _ => by positivity)

end Growth

end TruthMines.Results.PositiveTwists
