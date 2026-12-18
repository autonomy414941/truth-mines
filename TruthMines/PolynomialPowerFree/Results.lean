import TruthMines.Core.NumberTheory.AbcCounting.SignedTriples
import TruthMines.PolynomialPowerFree.Count

/-!
# Power-free values of arbitrary separable integer polynomials

For fixed k ≥ 2 the error is O(N^(1/k+ε)). More strongly, the
absolute discrepancies in the counts of m^k-divisibility have
this bound after summation over all m. The input from the counting
theorem for primitive triples is uniform in the radical/height ratio.
-/

open Filter Polynomial Real Finset
open scoped Classical

noncomputable section

namespace PolynomialPowerFree

variable {F : ℤ[X]} {k : ℕ}

theorem large_values (hF : Simple F) {ε : ℝ} (he : 0 < ε) : LargeValues F ε :=
  hF.large_values TruthMines.Core.NumberTheory.AbcCounting.signed_count he

theorem power_divisors (hF : Simple F) (ε : ℝ) (he : 0 < ε) : Weighted F ε :=
  weighted_of_tails (fun _ => large_values hF) he

theorem frequencies (hF : Simple F) (hk : 2 ≤ k) : Summable (frequency F k) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact summable_frequency hF.ne_zero (power_divisors hF) (by omega)

theorem power_distribution (hF : Simple F) (hk : 2 ≤ k) {σ ε : ℝ}
    (hσ : 0 ≤ σ) (hσ' : σ < (k : ℝ) - 1) (he : 0 < ε) : Distribution F k σ ε := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  push_cast at hσ'
  exact distribution_of_weighted hF.ne_zero (power_divisors hF) (by omega) hσ (by linarith) he

theorem local_density (hF : Simple F) (hk : 2 ≤ k) :
    HasProd (fun p : Nat.Primes => 1 - frequency F k p.val) (density F k) ∧
      (0 < density F k ↔ ∀ p : Nat.Primes, ∃ n : ℕ, ¬p.val^k ∣ value F n) :=
  ⟨product_limit (frequencies hF hk), density_pos_iff (frequencies hF hk)⟩

/-- Error term uniform in N on [0,N). There is no local hypothesis. -/
theorem power_free (hF : Simple F) (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(count F k N : ℝ) - N * density F k| ≤ C * (N : ℝ)^(1/(k : ℝ)+ε) := by
  have hh : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact count_of_distribution (frequencies hF hk) (power_distribution hF hk le_rfl (by linarith) he)

/-- The squarefree case directly in terms of Mathlib's Squarefree predicate. -/
theorem squarefree_values (hF : (F.map (algebraMap ℤ ℚ)).Separable) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      |(#((range N).filter (fun n : ℕ => Squarefree (F.eval (n : ℤ)))) : ℝ) - N * density F 2| ≤
        C * (N : ℝ)^(1/2+ε) := by
  simpa only [count, free_two, value, Int.squarefree_natAbs, Nat.cast_ofNat] using
    power_free (F := F) hF (le_refl 2) he

end PolynomialPowerFree
