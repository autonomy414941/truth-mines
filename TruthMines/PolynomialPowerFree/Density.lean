import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TruthMines.PolynomialPowerFree.Distribution
import TruthMines.PolynomialPowerFree.Sieve

/-!
# The Euler product and its local criterion

The same residue series that bounds the discrepancy gives convergence
of the product. It is positive exactly when no prime power is forced.
-/

open Filter Polynomial Real Finset
open scoped Topology

noncomputable section

namespace PolynomialPowerFree

def density (F : ℤ[X]) (k : ℕ) := ∏' p : Nat.Primes, (1 - frequency F k p.val)

theorem summable_frequency {F : ℤ[X]} (hn : F ≠ 0) (hw : ∀ τ : ℝ, 0 < τ → Weighted F τ)
    {l : ℕ} (hl : 1 ≤ l) : Summable (frequency F (l+1)) := by
  have hs := summable_residues hn hw hl (Nat.cast_pos (α := ℝ) |>.mpr hl)
  have he : (1:ℝ) + l = ((l+1 : ℕ) : ℝ) := by push_cast; ring
  unfold frequency
  simpa only [he, rpow_neg (Nat.cast_nonneg _), rpow_natCast, div_eq_mul_inv] using hs

lemma prime_frequency {F : ℤ[X]} {k : ℕ} (h : Summable (frequency F k)) :
    Summable fun p : Nat.Primes => frequency F k p.val :=
  h.comp_injective (show Function.Injective (fun p : Nat.Primes => p.val) from
    fun _ _ he => Subtype.ext he)

theorem product_limit {F : ℤ[X]} {k : ℕ} (h : Summable (frequency F k)) :
    Tendsto (localProduct F k) atTop (𝓝 (density F k)) := by
  have hm : Multipliable (fun p : Nat.Primes => 1 - frequency F k p.val) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable (prime_frequency h).neg
  exact hm.hasProd

lemma factor_positive {F : ℤ[X]} {k : ℕ} {p : Nat.Primes} {n : ℕ}
    (hn : ¬ p.val^k ∣ value F n) : 0 < 1 - frequency F k p.val := by
  have hp := pow_pos p.property.pos k
  have hlt : rho F (p.val^k) < (p.val : ℝ)^k := by
    rw [rho_eq_card, ← Nat.cast_pow]
    apply Nat.cast_lt.mpr
    apply lt_of_lt_of_eq _ (card_range _)
    apply card_lt_card
    exact filter_ssubset.mpr ⟨n % (p.val^k), mem_range.mpr (Nat.mod_lt n hp),
      fun h => hn ((same_residue F (Nat.mod_modEq n _)).mp h)⟩
  have hh : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  exact sub_pos.mpr ((div_lt_one (pow_pos hh k)).mpr hlt)

theorem density_pos_iff {F : ℤ[X]} {k : ℕ} (h : Summable (frequency F k)) :
    0 < density F k ↔ ∀ p : Nat.Primes, ∃ n : ℕ, ¬p.val^k ∣ value F n := by
  constructor
  · intro hp p
    by_contra! hfix
    have hh : frequency F k p.val = 1 := by
      have hn : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
      rw [frequency, rho_eq_card, filter_true_of_mem (fun n _ => hfix n), card_range,
        Nat.cast_pow, div_self (pow_pos hn _).ne']
    obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop ({p} : Finset Nat.Primes)).and
      ((product_limit h).eventually (lt_mem_nhds hp))).exists
    have hz : localProduct F k s = 0 := prod_eq_zero (singleton_subset_iff.mp hs) (by rw [hh, sub_self])
    exact (ne_of_gt hs') hz
  · intro hloc
    have hf (p : Nat.Primes) : 0 < 1 - frequency F k p.val := by
      obtain ⟨n,hn⟩ := hloc p
      exact factor_positive hn
    have hl : Summable fun p : Nat.Primes => log (1 - frequency F k p.val) := by
      simpa only [sub_eq_add_neg] using summable_log_one_add_of_summable (prime_frequency h).neg
    rw [density, ← rexp_tsum_eq_tprod hf hl]
    exact exp_pos _

end PolynomialPowerFree
