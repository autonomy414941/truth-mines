module

public import TruthMines.Results.TwistDivisors.Kernel.Tail
public import TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.CharacterSumsCommon
public import Mathlib.NumberTheory.EulerProduct.Basic

/-! # Geometric summation and removal of the diagonal term -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Cross

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Data ArithmeticFunction TruthMines.Core.NumberTheory.Analytic

/-- Use the whole product level even when both factors ramify. -/
def mang (i j : Twist) (u : ℂ) (n : ℕ) :=
  quotient i j n * (vonMangoldt n : ℂ) * (n : ℂ) ^ (-u)

lemma on_powers (i j : Twist) (u : ℂ) (p : Nat.Primes) {r : ℕ} (hr : r ≠ 0) :
    mang i j u (p.val ^ r) = Real.log p * (X i j p u) ^ r := by
  rw [mang, vonMangoldt_apply_pow hr, vonMangoldt_apply_prime p.2, Nat.cast_pow, map_pow,
    value, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
  unfold X atPrime
  ring

lemma geometric (i j : Twist) {u : ℂ} (hu : 1 < u.re) (p : Nat.Primes) :
    ∑' k : ℕ, mang i j u (p.val ^ (k+2)) = tailTerm i j p u := by
  have he := hasSum_geometric_of_norm_lt_one
    ((X_small i j p (by linarith : 1 / 2 ≤ u.re)).trans_lt (by norm_num))
  apply HasSum.tsum_eq
  refine (he.mul_left ((Real.log p : ℂ) * X i j p u ^ 2)).congr_fun fun k => ?_
  rw [on_powers _ _ _ _ (by omega), pow_add]; ring

lemma split (i j : Twist) {u : ℂ} (hu : 1 < u.re) :
    LSeries (fun n => quotient i j n * (vonMangoldt n : ℂ)) u =
      (∑' p, primeTerm i j u p) + tail i j u := by
  have hs : Summable (mang i j u) := by
    have h := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (quotient i j) hu)
    refine Summable.congr h fun n => ?_
    rw [LSeries.term_def₀ (by simp), Pi.mul_apply, mang]
  have ha : Function.support (mang i j u) ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra hx
    have hm := vonMangoldt_eq_zero_iff.mpr (show ¬ IsPrimePow n from hx)
    exact hn (by simp [mang, hm])
  rw [LSeries, show LSeries.term (fun n => quotient i j n * (vonMangoldt n : ℂ)) u =
      mang i j u by
        ext1 n; rw [LSeries.term_def₀ (by simp), mang],
    tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers hs ha]
  exact congrArg₂ (· + ·)
    (tsum_congr fun p => by rw [mang, value, vonMangoldt_apply_prime p.2, primeTerm])
    (tsum_congr (geometric i j hu))

def H (i j : Twist) (u : ℂ) : ℂ :=
  let : NeZero (i.q * j.q) := ⟨mul_ne_zero i.pos.ne' j.pos.ne'⟩
  (-logDeriv (poleFreeLFunction (quotient i j)) u) - tail i j u

theorem expansion [DecidableEq Twist] (i j : Twist) (u : ℂ) (hu : 1 < u.re) :
    H i j u = (∑' p, primeTerm i j u p) - if i = j then 1 / (u - 1) else 0 := by
  let : NeZero (i.q * j.q) := ⟨mul_ne_zero i.pos.ne' j.pos.ne'⟩
  have h := (lseries_twist_eq (quotient i j) hu).symm.trans (split i j hu)
  simp only [principal, ite_mul, one_mul, zero_mul] at h
  unfold H
  linear_combination h

end TruthMines.Results.TwistDivisors.Cross
