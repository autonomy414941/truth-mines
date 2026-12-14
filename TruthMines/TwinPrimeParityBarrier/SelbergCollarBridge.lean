module

public import TruthMines.TwinPrimeParityBarrier.BuchstabCollarIdentity
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms

/-!
# Unconditional Selberg $\Lambda^2$ Bounds on Twin-Prime Critical-Collar Slices

This module connects the exact `(D + 1)`-rough prime–semiprime critical collar
`InCriticalCollar D (p + 2)` from `BuchstabCollarIdentity.lean` to the unconditional
two-linear-form Selberg $\Lambda^2$ upper-bound sieve
`TruthMines.Core.NumberTheory.Sieve.twoLinearFormsPrimeCount_le`:

1. **`collarTwinSliceFinset_card_le_selberg`**:
   For every odd prime `q ≥ 3`, sifting level `z₀ ≥ 1`, and cutoff `y ≥ 0`, the number of
   prime cofactors `k ∈ [1, ⌊y⌋₊]` such that `p = q * k - 2` is also prime (`p + 2 = q * k`)
   is bounded unconditionally by
   $$\left(\frac{2q}{q - 1}\right)^2 \frac{y}{(\log(\lfloor\sqrt{z_0}\rfloor_+ + 1))^2}
     + 2 z_0 + z_0^2 (1 + \log z_0)^4.$$

2. **`twinCriticalCollarFinset_card_le_sum_slices` & `twinCriticalCollarFinset_card_le_sum_selberg`**:
   Decomposes the entire twin-prime critical collar
   `{p ∈ [1, N] : p ∈ ℙ ∧ p + 2 ∈ Collar(D)}` (`D ≥ 2`) across prime slices
   `D < q ≤ √(N + 2)` and bounds the total collar size unconditionally by summing the
   two-linear-form Selberg upper bounds over `q ∈ collarPrimeRange D N`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators
open TruthMines.Core.NumberTheory.Sieve

/-- Cofactors `k ∈ [1, ⌊y⌋₊]` on the `q`-slice of the twin-prime critical collar:
both `k` and `p = q * k - 2` are prime (`p + 2 = q * k`). -/
noncomputable def collarTwinSliceFinset (q : ℕ) (y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊y⌋₊).filter (fun k => Nat.Prime k ∧ Nat.Prime (q * k - 2))

/-- Active prime factors `q` indexing the twin-prime critical collar up to `N`:
primes `q ∈ [D + 1, N + 2]` satisfying `q^2 ≤ N + 2`. -/
def collarPrimeRange (D N : ℕ) : Finset ℕ :=
  (Finset.Icc (D + 1) (N + 2)).filter (fun q => Nat.Prime q ∧ q * q ≤ N + 2)

/-- Primes `p ∈ [1, N]` whose twin shift `p + 2` falls in the `(D + 1)`-rough semiprime
critical collar `InCriticalCollar D (p + 2)`. -/
noncomputable def twinCriticalCollarFinset (D N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ InCriticalCollar D (p + 2))

lemma collarTwinSliceFinset_subset_linearForms {q : ℕ} (hq3 : 3 ≤ q) (y : ℝ) :
    collarTwinSliceFinset q y ⊆
      linearFormsPrimeFinset 2 ![1, (q : ℤ)] ![0, -2] y := by
  intro k hk
  classical
  simp only [collarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc] at hk
  rcases hk with ⟨⟨hk1, hky⟩, hk_prime, hp_prime⟩
  rw [mem_linearFormsPrimeFinset_iff]
  refine ⟨⟨hk1, hky⟩, fun i => ?_⟩
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun m => Fin.elim0 m) j) i
  · exact ⟨k, hk_prime, by simp⟩
  · have h2 : 2 ≤ q * k := by
      calc
        2 ≤ 3 * 1 := by decide
        _ ≤ q * k := Nat.mul_le_mul hq3 hk1
    refine ⟨q * k - 2, hp_prime, ?_⟩
    simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
    rw [Nat.cast_sub h2]
    push_cast
    ring

lemma totient_two_mul_odd_prime {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (2 * q).totient = q - 1 := by
  have hcop : Nat.Coprime 2 q :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2q => by
      rcases hq.eq_one_or_self_of_dvd 2 h2q with h | h <;> omega
  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two, Nat.totient_prime hq]
  omega

/-- **Unconditional Selberg $\Lambda^2$ Upper Bound on Each Critical-Collar Slice**:
For any odd prime `q ≥ 3`, real cutoff `y ≥ 0`, and sifting parameter `z₀ ≥ 1`, the `q`-slice
of prime–semiprime twin candidates `p + 2 = q * k` (`k ≤ y`) satisfies the explicit Selberg
$\Lambda^2$ upper bound with local singular factor `(2 q / (q - 1))^2`. -/
theorem collarTwinSliceFinset_card_le_selberg {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q)
    {y : ℝ} (hy : 0 ≤ y) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    ((collarTwinSliceFinset q y).card : ℝ) ≤
      (2 * (q : ℝ) / ((q : ℝ) - 1)) ^ 2 *
        (y / (Real.log ((⌊Real.sqrt z₀⌋₊ : ℝ) + 1)) ^ 2) +
        2 * (z₀ : ℝ) + (z₀ : ℝ) ^ 2 * (1 + Real.log (z₀ : ℝ)) ^ 4 := by
  have hcard_le : (collarTwinSliceFinset q y).card ≤
      linearFormsPrimeCount 2 ![1, (q : ℤ)] ![0, -2] y :=
    Finset.card_le_card (collarTwinSliceFinset_subset_linearForms hq3 y)
  have hsel := twoLinearFormsPrimeCount_le
    (a₀ := 1) (b₀ := 0) (a₁ := (q : ℤ)) (b₁ := -2) (E := 2 * q)
    (by decide) (by exact_mod_cast (by omega : q ≠ 0))
    (by omega) (dvd_mul_right 2 q) (one_dvd (2 * q))
    (by simp)
    (by simp)
    hy hz₀
  have htot : (((2 * q).totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [totient_two_mul_odd_prime hq hq3, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hE : ((2 * q : ℕ) : ℝ) / ((2 * q).totient : ℝ) = 2 * (q : ℝ) / ((q : ℝ) - 1) := by
    rw [htot]
    push_cast
    ring
  rw [hE] at hsel
  exact (Nat.cast_le.mpr hcard_le).trans hsel

/-- **Critical-Collar Slice Decomposition**:
Every twin-prime critical-collar element `p ∈ twinCriticalCollarFinset D N` lies in the image
`k ↦ q * k - 2` of `collarTwinSliceFinset q ((N + 2) / q)` for some prime
`q ∈ collarPrimeRange D N`. -/
theorem twinCriticalCollarFinset_card_le_sum_slices (D N : ℕ) :
    (twinCriticalCollarFinset D N).card ≤
      ∑ q ∈ collarPrimeRange D N,
        (collarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card := by
  classical
  have hsub : twinCriticalCollarFinset D N ⊆
      (collarPrimeRange D N).biUnion (fun q =>
        (collarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).image (fun k => q * k - 2)) := by
    intro p hp
    simp only [twinCriticalCollarFinset, Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpN⟩, hp_prime, ⟨q, k, hq, hk, hDq, hqk, hp2_eq⟩⟩
    rw [Finset.mem_biUnion]
    have hqk_le : q * k ≤ N + 2 := by omega
    have hqq_le : q * q ≤ N + 2 := (Nat.mul_le_mul_left q hqk).trans hqk_le
    have hq_le : q ≤ N + 2 := by
      have hk1 : 1 ≤ k := hk.one_le
      calc
        q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * k := Nat.mul_le_mul_left q hk1
        _ ≤ N + 2 := hqk_le
    have hq_mem : q ∈ collarPrimeRange D N := by
      simp only [collarPrimeRange, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hq_le⟩, hq, hqq_le⟩
    refine ⟨q, hq_mem, Finset.mem_image.mpr ⟨k, ?_, by omega⟩⟩
    simp only [collarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
    have hk_le : k ≤ (N + 2) / q := by
      have hdiv : (q * k) / q ≤ (N + 2) / q := Nat.div_le_div_right hqk_le
      rwa [Nat.mul_div_right k hq.pos] at hdiv
    have hsub_eq : q * k - 2 = p := by omega
    exact ⟨⟨hk.one_le, hk_le⟩, hk, hsub_eq.symm ▸ hp_prime⟩
  calc
    (twinCriticalCollarFinset D N).card
        ≤ ((collarPrimeRange D N).biUnion (fun q =>
            (collarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).image (fun k => q * k - 2))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ q ∈ collarPrimeRange D N,
          ((collarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).image (fun k => q * k - 2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ q ∈ collarPrimeRange D N,
          (collarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card :=
      Finset.sum_le_sum fun q _ => Finset.card_image_le

/-- **Global Unconditional Selberg Upper Bound on the Twin-Prime Critical Collar**:
For `D ≥ 2` and any slice-dependent sifting schedule `z₀ : ℕ → ℕ` with `1 ≤ z₀ q`, the total
number of primes `p ≤ N` with `p + 2 ∈ Collar(D)` is bounded unconditionally by the sum over
`q ∈ collarPrimeRange D N` of the two-linear-form Selberg $\Lambda^2$ bounds. -/
theorem twinCriticalCollarFinset_card_le_sum_selberg {D : ℕ} (hD : 2 ≤ D) (N : ℕ)
    (z₀ : ℕ → ℕ) (hz₀ : ∀ q ∈ collarPrimeRange D N, 1 ≤ z₀ q) :
    ((twinCriticalCollarFinset D N).card : ℝ) ≤
      ∑ q ∈ collarPrimeRange D N,
        ((2 * (q : ℝ) / ((q : ℝ) - 1)) ^ 2 *
          ((((N + 2) / q : ℕ) : ℝ) / (Real.log ((⌊Real.sqrt (z₀ q)⌋₊ : ℝ) + 1)) ^ 2) +
          2 * (z₀ q : ℝ) + (z₀ q : ℝ) ^ 2 * (1 + Real.log (z₀ q : ℝ)) ^ 4) := by
  have hdecomp : ((twinCriticalCollarFinset D N).card : ℝ) ≤
      ∑ q ∈ collarPrimeRange D N,
        ((collarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card : ℝ) := by
    exact_mod_cast twinCriticalCollarFinset_card_le_sum_slices D N
  refine hdecomp.trans (Finset.sum_le_sum fun q hq => ?_)
  have hq_mem := hq
  simp only [collarPrimeRange, Finset.mem_filter, Finset.mem_Icc] at hq_mem
  rcases hq_mem with ⟨⟨hDq, _⟩, hq_prime, _⟩
  exact collarTwinSliceFinset_card_le_selberg hq_prime (by omega) (Nat.cast_nonneg _) (hz₀ q hq)

end TruthMines.TwinPrimeParityBarrier
