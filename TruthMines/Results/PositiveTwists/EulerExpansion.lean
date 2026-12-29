module

public import TruthMines.Results.PositiveTwists.Product
public import TruthMines.Results.PositiveTwists.Interpolate
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSumsCommon

/-! # The Dirichlet logarithm and the exact expansion of its pole-free logarithmic derivative -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic
open scoped ComplexConjugate

namespace Prime

open scoped Classical

variable {m : ℕ} {z : ℂ}

def atom (χ : DirichletCharacter ℂ m) (s : ℂ) (p : Nat.Primes) :=
  χ p.val * inversePower p s

theorem atom_le (χ : DirichletCharacter ℂ m) (s : ℂ) (p : Nat.Primes) :
    ‖atom χ s p‖ ≤ pweight p s.re := by
  rw [atom, norm_mul, inversePower_norm]
  exact mul_le_of_le_one_left (pw_pos _ _).le (χ.norm_le_one _)

theorem atom_lt (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    ‖atom χ s p‖ < 1 := (atom_le _ _ _).trans_lt (pw_lt _ hs)

theorem log_prime (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    HasSum (fun n : ℕ => χ p.val ^ (n+1) / ((n+1:ℕ):ℂ) * inversePower p s ^ (n+1))
      (-log (1 - atom χ s p)) := by
  apply (hasSum_taylorSeries_neg_log' (atom_lt χ (by linarith : 0 < s.re) p)).congr_fun
  intro n
  rw [atom, mul_pow]
  push_cast
  ring

theorem exp_log [NeZero m] (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 1 < s.re) :
    exp (∑' p, -log (1 - atom χ s p)) = χ.LFunction s := by
  simp only [LFunction_eq_LSeries _ hs, atom, inversePower_eq]
  exact χ.LSeries_eulerProduct_exp_log hs

open ArithmeticFunction

private theorem expand (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (vonMangoldt n : ℂ)) s =
      ∑' p : Nat.Primes, ∑' n : ℕ, (lp p:ℂ) * atom χ s p ^ (n+1) := by
  let F : ℕ → ℂ := fun n => χ n * (vonMangoldt n : ℂ)
  have hm : Summable (LSeries.term F s) := χ.LSeriesSummable_twist_vonMangoldt hs
  have hf : Function.support (LSeries.term F s) ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra he
    apply hn
    simp [LSeries.term, F, vonMangoldt_eq_zero_iff.mpr he]
  refine (tsum_eq_tsum_primes_of_support_subset_prime_powers hm hf).trans ?_
  refine tsum_congr fun p => tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.property.ne_zero)]
  simp only [F, vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.property,
    Nat.cast_pow, map_pow, lp, base, atom, inversePower_eq, mul_pow, div_eq_mul_inv,
    ← cpow_neg, ← cpow_nat_mul, ← natCast_cpow_natCast_mul, mul_neg]
  ring

theorem derivative [NeZero m] (χ : DirichletCharacter ℂ m) {s : ℂ} (hs : 1 < s.re) :
    ∑' p : Nat.Primes, (lp p:ℂ) * atom χ s p / (1 - atom χ s p) =
      -logDeriv (poleFreeLFunction χ) s + (if χ = 1 then 1 else 0) * (1 / (s-1)) := by
  rw [← lseries_twist_eq χ hs, expand χ hs]
  apply tsum_congr
  intro p
  rw [tsum_mul_left]
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (atom_lt χ (by linarith : 0 < s.re) p)]
  ring

end Prime

end TruthMines.Results.PositiveTwists
