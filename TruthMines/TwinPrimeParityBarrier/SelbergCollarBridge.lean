module

public import TruthMines.TwinPrimeParityBarrier.BuchstabCollarIdentity
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms

/-!
# Exact Ordered Semiprime Collar Decomposition and Shifted Selberg $\Lambda^2$ Bounds

This module connects the `(D + 1)`-rough prime–semiprime critical collar `InCriticalCollar D (p + 2)`
from `BuchstabCollarIdentity.lean` to both the single-form and two-form unconditional Selberg
$\Lambda^2$ upper-bound sieves in `TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms`:

1. **Exact Disjoint Ordered Slice Identity (`twinCriticalCollarFinset_card_eq_sum_orderedSlices`)**:
   Enforcing the canonical ordering `q ≤ k` in `orderedCollarTwinSliceFinset q y` and proving unique
   prime factorization of ordered semiprimes (`eq_and_eq_of_ordered_prime_mul_eq`) yields the
   **exact duplicate-free equality** (for `D ≥ 2`):
   $$|\texttt{twinCriticalCollarFinset } D\ N|
     = \sum_{q \in \texttt{collarPrimeRange } D\ N}
         \left|\texttt{orderedCollarTwinSliceFinset } q\ \left\lfloor\frac{N + 2}{q}\right\rfloor\right|.$$

2. **Shifted 1-Form and 2-Form Selberg Upper Bounds Isolating Sieve Losses**:
   Shifting `k = m + (q - 1)` (`1 ≤ m ≤ ⌊y⌋₊ + 1 - q`) preserves the `q ≤ k` cutoff and yields:
   - `orderedCollarTwinSliceFinset_card_le_shiftedOneFormSelberg`: single-form Brun–Titchmarsh
     bound `(q / (q - 1)) * ((⌊y⌋₊ + 1 - q) / log(z₀ + 1)) + z₀ + z₀^2` (full `log z₀` denominator,
     foregoing primality of `k`), and
   - `orderedCollarTwinSliceFinset_card_le_shiftedTwoFormSelberg` &
     `twinCriticalCollarFinset_card_le_sum_shiftedSelberg`: simultaneous two-form Selberg bound with
     truncated numerator `⌊y⌋₊ + 1 - q` and local factor `(2 q / (q - 1))^2`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators
open TruthMines.Core.NumberTheory.Sieve

/-- Unordered cofactors `k ∈ [1, ⌊y⌋₊]` where both `k` and `q * k - 2` are prime. -/
noncomputable def collarTwinSliceFinset (q : ℕ) (y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊y⌋₊).filter (fun k => Nat.Prime k ∧ Nat.Prime (q * k - 2))

/-- Canonical **ordered** cofactors `k ∈ [q, ⌊y⌋₊]` (`q ≤ k`) on the `q`-slice of the twin-prime
critical collar: both `k` and `p = q * k - 2` are prime (`p + 2 = q * k` with `minFac = q`). -/
noncomputable def orderedCollarTwinSliceFinset (q : ℕ) (y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc q ⌊y⌋₊).filter (fun k => Nat.Prime k ∧ Nat.Prime (q * k - 2))

/-- Active prime factors `q` indexing the twin-prime critical collar up to `N`:
primes `q ∈ [D + 1, N + 2]` satisfying `q^2 ≤ N + 2`. -/
def collarPrimeRange (D N : ℕ) : Finset ℕ :=
  (Finset.Icc (D + 1) (N + 2)).filter (fun q => Nat.Prime q ∧ q * q ≤ N + 2)

/-- Primes `p ∈ [1, N]` whose twin shift `p + 2` falls in the `(D + 1)`-rough semiprime
critical collar `InCriticalCollar D (p + 2)`. -/
noncomputable def twinCriticalCollarFinset (D N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ InCriticalCollar D (p + 2))

/-- Unique prime factorization of ordered semiprimes: if `q₁ * k₁ = q₂ * k₂` with primes
`q₁ ≤ k₁` and `q₂ ≤ k₂`, then `q₁ = q₂` and `k₁ = k₂`. -/
theorem eq_and_eq_of_ordered_prime_mul_eq {q₁ k₁ q₂ k₂ : ℕ}
    (hq₁ : Nat.Prime q₁) (hk₁ : Nat.Prime k₁)
    (hq₂ : Nat.Prime q₂) (hk₂ : Nat.Prime k₂)
    (h₁ : q₁ ≤ k₁) (h₂ : q₂ ≤ k₂) (heq : q₁ * k₁ = q₂ * k₂) :
    q₁ = q₂ ∧ k₁ = k₂ := by
  have hdvd1 : q₁ ∣ q₂ * k₂ := ⟨k₁, heq.symm⟩
  have hcase1 : q₁ = q₂ ∨ q₁ = k₂ := by
    rcases hq₁.dvd_mul.mp hdvd1 with hq | hk
    · exact Or.inl ((hq₂.dvd_iff_eq hq₁.ne_one).mp hq).symm
    · exact Or.inr ((hk₂.dvd_iff_eq hq₁.ne_one).mp hk).symm
  have hdvd2' : q₂ ∣ q₁ * k₁ := ⟨k₂, heq⟩
  have hcase2 : q₂ = q₁ ∨ q₂ = k₁ := by
    rcases hq₂.dvd_mul.mp hdvd2' with hq | hk
    · exact Or.inl ((hq₁.dvd_iff_eq hq₂.ne_one).mp hq).symm
    · exact Or.inr ((hk₁.dvd_iff_eq hq₂.ne_one).mp hk).symm
  have hq_eq : q₁ = q₂ := by
    rcases hcase1 with h | h <;> rcases hcase2 with h' | h' <;> omega
  subst hq_eq
  exact ⟨rfl, Nat.mul_left_cancel hq₁.pos heq⟩

/-- **Exact Duplicate-Free Critical-Collar Slice Identity**:
For `D ≥ 2`, `twinCriticalCollarFinset D N` partitions bijectively across `q ∈ collarPrimeRange D N`
into the ordered slices `orderedCollarTwinSliceFinset q ((N + 2) / q)`. -/
theorem twinCriticalCollarFinset_card_eq_sum_orderedSlices {D : ℕ} (hD : 2 ≤ D) (N : ℕ) :
    (twinCriticalCollarFinset D N).card =
      ∑ q ∈ collarPrimeRange D N,
        (orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).card := by
  classical
  let sliceImg : ℕ → Finset ℕ := fun q =>
    (orderedCollarTwinSliceFinset q (((N + 2) / q : ℕ) : ℝ)).image (fun k => q * k - 2)
  have hext : twinCriticalCollarFinset D N = (collarPrimeRange D N).biUnion sliceImg := by
    ext p
    simp only [twinCriticalCollarFinset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion,
      sliceImg, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hpN⟩, hp_prime, ⟨q, k, hq, hk, hDq, hqk, hp2_eq⟩⟩
      have hqk_le : q * k ≤ N + 2 := by omega
      have hqq_le : q * q ≤ N + 2 := (Nat.mul_le_mul_left q hqk).trans hqk_le
      have hq_le : q ≤ N + 2 := by
        calc
          q = q * 1 := (Nat.mul_one q).symm
          _ ≤ q * k := Nat.mul_le_mul_left q hk.one_le
          _ ≤ N + 2 := hqk_le
      have hq_mem : q ∈ collarPrimeRange D N := by
        simp only [collarPrimeRange, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hq_le⟩, hq, hqq_le⟩
      refine ⟨q, hq_mem, k, ?_, by omega⟩
      simp only [orderedCollarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc, Nat.floor_natCast]
      have hk_le : k ≤ (N + 2) / q := by
        have hdiv : (q * k) / q ≤ (N + 2) / q := Nat.div_le_div_right hqk_le
        rwa [Nat.mul_div_right k hq.pos] at hdiv
      have hsub_eq : q * k - 2 = p := by omega
      exact ⟨⟨hqk, hk_le⟩, hk, hsub_eq.symm ▸ hp_prime⟩
    · rintro ⟨q, hq_mem, k, hk_mem, rfl⟩
      simp only [collarPrimeRange, Finset.mem_filter, Finset.mem_Icc] at hq_mem
      rcases hq_mem with ⟨⟨hDq, _⟩, hq, _⟩
      simp only [orderedCollarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc,
        Nat.floor_natCast] at hk_mem
      rcases hk_mem with ⟨⟨hqk, hk_le⟩, hk, hp_prime⟩
      have h9 : 9 ≤ q * k := Nat.mul_le_mul (by omega : 3 ≤ q) (by omega : 3 ≤ k)
      have hqk_le : q * k ≤ N + 2 := by rw [mul_comm]; exact Nat.mul_le_of_le_div q k (N + 2) hk_le
      exact ⟨⟨by omega, by omega⟩, hp_prime, ⟨q, k, hq, hk, by omega, hqk, by omega⟩⟩
  have hdisj : Set.PairwiseDisjoint (collarPrimeRange D N : Set ℕ) sliceImg := by
    intro q₁ hq₁ q₂ hq₂ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [sliceImg, Finset.mem_image, orderedCollarTwinSliceFinset, Finset.mem_filter,
      Finset.mem_Icc, Nat.floor_natCast] at hp₁ hp₂
    rcases hp₁ with ⟨k₁, ⟨⟨hqk₁, _⟩, hk₁, _⟩, rfl⟩
    rcases hp₂ with ⟨k₂, ⟨⟨hqk₂, _⟩, hk₂, _⟩, heq_sub⟩
    simp only [Finset.mem_coe, collarPrimeRange, Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    rcases hq₁ with ⟨⟨hDq₁, _⟩, hq₁_p, _⟩
    rcases hq₂ with ⟨⟨hDq₂, _⟩, hq₂_p, _⟩
    have h9_1 : 9 ≤ q₁ * k₁ := Nat.mul_le_mul (by omega : 3 ≤ q₁) (by omega : 3 ≤ k₁)
    have h9_2 : 9 ≤ q₂ * k₂ := Nat.mul_le_mul (by omega : 3 ≤ q₂) (by omega : 3 ≤ k₂)
    have hmul_eq : q₁ * k₁ = q₂ * k₂ := by omega
    exact hne (eq_and_eq_of_ordered_prime_mul_eq hq₁_p hk₁ hq₂_p hk₂ hqk₁ hqk₂ hmul_eq).1
  rw [hext, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [collarPrimeRange, Finset.mem_filter, Finset.mem_Icc] at hq
  rcases hq with ⟨⟨hDq, _⟩, hq_p, _⟩
  refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq => ?_
  simp only [Finset.mem_coe, orderedCollarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc,
    Nat.floor_natCast] at hk₁ hk₂
  have hqk1 : q ≤ k₁ := hk₁.1.1
  have hqk2 : q ≤ k₂ := hk₂.1.1
  have h9_1 : 9 ≤ q * k₁ := Nat.mul_le_mul (by omega : 3 ≤ q) (by omega : 3 ≤ k₁)
  have h9_2 : 9 ≤ q * k₂ := Nat.mul_le_mul (by omega : 3 ≤ q) (by omega : 3 ≤ k₂)
  exact Nat.mul_left_cancel hq_p.pos (by omega : q * k₁ = q * k₂)

lemma orderedCollarTwinSliceFinset_subset_unordered (q : ℕ) (hq : 1 ≤ q) (y : ℝ) :
    orderedCollarTwinSliceFinset q y ⊆ collarTwinSliceFinset q y := by
  intro k hk
  classical
  simp only [orderedCollarTwinSliceFinset, collarTwinSliceFinset, Finset.mem_filter,
    Finset.mem_Icc] at hk ⊢
  exact ⟨⟨le_trans hq hk.1.1, hk.1.2⟩, hk.2⟩

lemma totient_two_mul_odd_prime {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) :
    (2 * q).totient = q - 1 := by
  have hcop : Nat.Coprime 2 q :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2q => by
      rcases hq.eq_one_or_self_of_dvd 2 h2q with h | h <;> omega
  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two, Nat.totient_prime hq]
  omega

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

/-- Unshifted Selberg $\Lambda^2$ upper bound on `collarTwinSliceFinset q y`. -/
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

/-- **Shifted Single-Form Brun–Titchmarsh–Selberg Upper Bound on Ordered Collar Slices**:
Shifting `m = k + 1 - q ∈ [1, ⌊y⌋₊ + 1 - q]` applies `linearFormsPrimeCount_one_le_of_cutoff`
to `q * m + (q * (q - 1) - 2) = q * k - 2`, preserving the exact truncated interval length
`⌊y⌋₊ + 1 - q` and full single-logarithm denominator `log(z₀ + 1)`. -/
theorem orderedCollarTwinSliceFinset_card_le_shiftedOneFormSelberg
    {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (y : ℝ) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    ((orderedCollarTwinSliceFinset q y).card : ℝ) ≤
      ((q : ℝ) / ((q : ℝ) - 1)) *
        (((⌊y⌋₊ + 1 - q : ℕ) : ℝ) / Real.log ((z₀ : ℝ) + 1)) +
        (z₀ : ℝ) + (z₀ : ℝ) ^ 2 := by
  classical
  let Ys : ℕ := ⌊y⌋₊ + 1 - q
  let b₁ : ℤ := ((q * (q - 1) - 2 : ℕ) : ℤ)
  have hp0_ge2 : 2 ≤ q * (q - 1) := by
    calc
      2 ≤ 3 * 2 := by decide
      _ ≤ q * (q - 1) := Nat.mul_le_mul hq3 (by omega)
  have himg_sub : (orderedCollarTwinSliceFinset q y).image (fun k => k + 1 - q) ⊆
      linearFormsPrimeFinset 1 (fun _ => (q : ℤ)) (fun _ => b₁) (Ys : ℝ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    simp only [orderedCollarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hqk, hky⟩, _, hp_prime⟩
    rw [mem_linearFormsPrimeFinset_iff, Nat.floor_natCast]
    refine ⟨⟨by omega, by dsimp [Ys]; omega⟩, fun _ => ⟨q * k - 2, hp_prime, ?_⟩⟩
    have hnat_eq : q * (k + 1 - q) + (q * (q - 1) - 2) = q * k - 2 := by
      have hk_eq : k = (k + 1 - q) + (q - 1) := by omega
      have hmul : q * k = q * (k + 1 - q) + q * (q - 1) := by
        conv_lhs => rw [hk_eq]
        exact Nat.mul_add q (k + 1 - q) (q - 1)
      omega
    dsimp [b₁]
    exact_mod_cast hnat_eq
  have hinj : Set.InjOn (fun k : ℕ => k + 1 - q) (orderedCollarTwinSliceFinset q y : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, orderedCollarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc]
      at hk₁ hk₂
    dsimp only at heq
    have := hk₁.1.1
    have := hk₂.1.1
    omega
  have hcard_le : (orderedCollarTwinSliceFinset q y).card ≤
      linearFormsPrimeCount 1 (fun _ => (q : ℤ)) (fun _ => b₁) (Ys : ℝ) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  have hsel := linearFormsPrimeCount_one_le_of_cutoff (q := q) (by omega) b₁
    (Nat.cast_nonneg Ys) hz₀
  have htot : ((q.totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [htot] at hsel
  exact (Nat.cast_le.mpr hcard_le).trans hsel

/-- **Shifted Two-Form Selberg $\Lambda^2$ Upper Bound on Ordered Collar Slices**:
Applies `twoLinearFormsPrimeCount_le` to the shifted pair `L_0(m) = m + (q - 1) = k` and
`L_1(m) = q m + (q(q - 1) - 2) = q k - 2` (`det = -2`, `E = 2 q`) on `[1, ⌊y⌋₊ + 1 - q]`. -/
theorem orderedCollarTwinSliceFinset_card_le_shiftedTwoFormSelberg
    {q : ℕ} (hq : Nat.Prime q) (hq3 : 3 ≤ q) (y : ℝ) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    ((orderedCollarTwinSliceFinset q y).card : ℝ) ≤
      (2 * (q : ℝ) / ((q : ℝ) - 1)) ^ 2 *
        (((⌊y⌋₊ + 1 - q : ℕ) : ℝ) / (Real.log ((⌊Real.sqrt z₀⌋₊ : ℝ) + 1)) ^ 2) +
        2 * (z₀ : ℝ) + (z₀ : ℝ) ^ 2 * (1 + Real.log (z₀ : ℝ)) ^ 4 := by
  classical
  let Ys : ℕ := ⌊y⌋₊ + 1 - q
  let b₀ : ℤ := ((q - 1 : ℕ) : ℤ)
  let b₁ : ℤ := ((q * (q - 1) - 2 : ℕ) : ℤ)
  have hp0_ge2 : 2 ≤ q * (q - 1) := by
    calc
      2 ≤ 3 * 2 := by decide
      _ ≤ q * (q - 1) := Nat.mul_le_mul hq3 (by omega)
  have himg_sub : (orderedCollarTwinSliceFinset q y).image (fun k => k + 1 - q) ⊆
      linearFormsPrimeFinset 2 ![1, (q : ℤ)] ![b₀, b₁] (Ys : ℝ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    simp only [orderedCollarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hqk, hky⟩, hk_prime, hp_prime⟩
    rw [mem_linearFormsPrimeFinset_iff, Nat.floor_natCast]
    refine ⟨⟨by omega, by dsimp [Ys]; omega⟩, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => Fin.elim0 r) j) i
    · refine ⟨k, hk_prime, ?_⟩
      simp only [Matrix.cons_val_zero, one_mul]
      dsimp [b₀]
      have h0 : (k + 1 - q) + (q - 1) = k := by omega
      exact_mod_cast h0
    · refine ⟨q * k - 2, hp_prime, ?_⟩
      simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
      dsimp [b₁]
      have hnat_eq : q * (k + 1 - q) + (q * (q - 1) - 2) = q * k - 2 := by
        have hk_eq : k = (k + 1 - q) + (q - 1) := by omega
        have hmul : q * k = q * (k + 1 - q) + q * (q - 1) := by
          conv_lhs => rw [hk_eq]
          exact Nat.mul_add q (k + 1 - q) (q - 1)
        omega
      exact_mod_cast hnat_eq
  have hinj : Set.InjOn (fun k : ℕ => k + 1 - q) (orderedCollarTwinSliceFinset q y : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, orderedCollarTwinSliceFinset, Finset.mem_filter, Finset.mem_Icc]
      at hk₁ hk₂
    dsimp only at heq
    have := hk₁.1.1
    have := hk₂.1.1
    omega
  have hcard_le : (orderedCollarTwinSliceFinset q y).card ≤
      linearFormsPrimeCount 2 ![1, (q : ℤ)] ![b₀, b₁] (Ys : ℝ) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  have hdet : ((1 : ℤ) * b₁ - (q : ℤ) * b₀).natAbs ∣ 2 * q := by
    have hdet_eq : (1 : ℤ) * b₁ - (q : ℤ) * b₀ = -2 := by
      dsimp [b₀, b₁]
      rw [Nat.cast_sub hp0_ge2, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
      push_cast
      ring
    rw [hdet_eq]
    exact dvd_mul_right 2 q
  have hsel := twoLinearFormsPrimeCount_le
    (a₀ := 1) (b₀ := b₀) (a₁ := (q : ℤ)) (b₁ := b₁) (E := 2 * q)
    (by decide) (by exact_mod_cast (by omega : q ≠ 0))
    (by omega) (dvd_mul_right 2 q) (one_dvd (2 * q))
    (by simp) hdet (Nat.cast_nonneg Ys) hz₀
  have htot : (((2 * q).totient : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [totient_two_mul_odd_prime hq hq3, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hE : ((2 * q : ℕ) : ℝ) / ((2 * q).totient : ℝ) = 2 * (q : ℝ) / ((q : ℝ) - 1) := by
    rw [htot]
    push_cast
    ring
  rw [hE] at hsel
  exact (Nat.cast_le.mpr hcard_le).trans hsel

/-- **Global Shifted Selberg Upper Bound on the Twin-Prime Critical Collar**:
Combines the exact ordered slice identity `twinCriticalCollarFinset_card_eq_sum_orderedSlices`
with `orderedCollarTwinSliceFinset_card_le_shiftedTwoFormSelberg`. -/
theorem twinCriticalCollarFinset_card_le_sum_shiftedSelberg {D : ℕ} (hD : 2 ≤ D) (N : ℕ)
    (z₀ : ℕ → ℕ) (hz₀ : ∀ q ∈ collarPrimeRange D N, 1 ≤ z₀ q) :
    ((twinCriticalCollarFinset D N).card : ℝ) ≤
      ∑ q ∈ collarPrimeRange D N,
        ((2 * (q : ℝ) / ((q : ℝ) - 1)) ^ 2 *
          ((((N + 2) / q + 1 - q : ℕ) : ℝ) /
            (Real.log ((⌊Real.sqrt (z₀ q)⌋₊ : ℝ) + 1)) ^ 2) +
          2 * (z₀ q : ℝ) + (z₀ q : ℝ) ^ 2 * (1 + Real.log (z₀ q : ℝ)) ^ 4) := by
  rw [twinCriticalCollarFinset_card_eq_sum_orderedSlices hD N, Nat.cast_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hq_mem := hq
  simp only [collarPrimeRange, Finset.mem_filter, Finset.mem_Icc] at hq_mem
  rcases hq_mem with ⟨⟨hDq, _⟩, hq_prime, _⟩
  have h := orderedCollarTwinSliceFinset_card_le_shiftedTwoFormSelberg hq_prime (by omega)
    (((N + 2) / q : ℕ) : ℝ) (hz₀ q hq)
  simpa only [Nat.floor_natCast] using h

/-- Explicit `q`-dependent Selberg cutoff `z₀(q) = max 1 ⌊Z / √q⌋₊` matching slice length `(N + 2) / q`
so that `z₀(q)^2 ≤ 1 + Z^2 / q` sums harmonically to `O(Z^2 log N)` across `collarPrimeRange D N`. -/
noncomputable def collarSliceCutoff (Z q : ℕ) : ℕ :=
  max 1 ⌊(Z : ℝ) / Real.sqrt (q : ℝ)⌋₊

lemma one_le_collarSliceCutoff (Z q : ℕ) : 1 ≤ collarSliceCutoff Z q :=
  le_max_left 1 _

lemma collarSliceCutoff_cast_le {Z q : ℕ} (hZ : 1 ≤ Z) (hq : 1 ≤ q) :
    (collarSliceCutoff Z q : ℝ) ≤ (Z : ℝ) := by
  unfold collarSliceCutoff
  rw [Nat.cast_max, Nat.cast_one]
  refine max_le (by exact_mod_cast hZ) ?_
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  exact (Nat.floor_le (div_nonneg (Nat.cast_nonneg Z) (Real.sqrt_nonneg _))).trans
    (div_le_self (Nat.cast_nonneg Z) hsqrt)

lemma collarSliceCutoff_sq_le {Z q : ℕ} (hq : 1 ≤ q) :
    (collarSliceCutoff Z q : ℝ) ^ 2 ≤ 1 + (Z : ℝ) ^ 2 * ((q : ℝ))⁻¹ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hterm_nn : 0 ≤ (Z : ℝ) ^ 2 * ((q : ℝ))⁻¹ :=
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hq_pos.le)
  unfold collarSliceCutoff
  by_cases hfl : ⌊(Z : ℝ) / Real.sqrt (q : ℝ)⌋₊ ≤ 1
  · rw [max_eq_left hfl, Nat.cast_one, one_pow]
    linarith
  · rw [max_eq_right (by omega : 1 ≤ ⌊(Z : ℝ) / Real.sqrt (q : ℝ)⌋₊)]
    have hle : (⌊(Z : ℝ) / Real.sqrt (q : ℝ)⌋₊ : ℝ) ≤ (Z : ℝ) / Real.sqrt (q : ℝ) :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg Z) (Real.sqrt_nonneg _))
    have hsq : (⌊(Z : ℝ) / Real.sqrt (q : ℝ)⌋₊ : ℝ) ^ 2 ≤ ((Z : ℝ) / Real.sqrt (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    rw [div_pow, Real.sq_sqrt hq_pos.le] at hsq
    have hdiv : (Z : ℝ) ^ 2 / (q : ℝ) = (Z : ℝ) ^ 2 * ((q : ℝ))⁻¹ := div_eq_mul_inv _ _
    linarith

/-- **Summed $q$-Dependent Cutoff Selberg Bound on the Twin-Prime Critical Collar**:
Instantiating `z₀(q) = max 1 ⌊Z / √q⌋₊` bounds the cumulative two-form Selberg error across all
`q ∈ collarPrimeRange D N` in closed form on the global scale: for `Z = ⌊√N / (log N)^4⌋₊`, the
entire cumulative remainder is `O(N / (log N)^3) = o(N / (log N)^2)`. -/
theorem twinCriticalCollarFinset_card_le_qDependentSelberg {D Z : ℕ} (hD : 2 ≤ D) (hZ : 1 ≤ Z)
    (N : ℕ) :
    ((twinCriticalCollarFinset D N).card : ℝ) ≤
      (∑ q ∈ collarPrimeRange D N,
        (2 * (q : ℝ) / ((q : ℝ) - 1)) ^ 2 *
          ((((N + 2) / q + 1 - q : ℕ) : ℝ) /
            (Real.log ((⌊Real.sqrt (collarSliceCutoff Z q)⌋₊ : ℝ) + 1)) ^ 2)) +
        2 * (Z : ℝ) * ((N + 2).sqrt : ℝ) +
        (1 + Real.log (Z : ℝ)) ^ 4 *
          (((N + 2).sqrt : ℝ) + (Z : ℝ) ^ 2 * (1 + Real.log ((N + 2).sqrt : ℝ))) := by
  have hbase := twinCriticalCollarFinset_card_le_sum_shiftedSelberg hD N (collarSliceCutoff Z)
    (fun q _ => one_le_collarSliceCutoff Z q)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hbase
  have hsub : collarPrimeRange D N ⊆ Finset.Icc 1 (N + 2).sqrt := by
    intro q hq
    simp only [collarPrimeRange, Finset.mem_filter, Finset.mem_Icc] at hq
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr hq.2.2⟩
  have hcard_le : ((collarPrimeRange D N).card : ℝ) ≤ ((N + 2).sqrt : ℝ) := by
    have hc : (collarPrimeRange D N).card ≤ (Finset.Icc 1 (N + 2).sqrt).card :=
      Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hc' : (collarPrimeRange D N).card ≤ (N + 2).sqrt := by omega
    exact_mod_cast hc'
  have herr1 : (∑ q ∈ collarPrimeRange D N, 2 * (collarSliceCutoff Z q : ℝ)) ≤
      2 * (Z : ℝ) * ((N + 2).sqrt : ℝ) := by
    calc
      (∑ q ∈ collarPrimeRange D N, 2 * (collarSliceCutoff Z q : ℝ))
          ≤ ∑ _q ∈ collarPrimeRange D N, 2 * (Z : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
        exact mul_le_mul_of_nonneg_left (collarSliceCutoff_cast_le hZ hq1) (by norm_num)
      _ = ((collarPrimeRange D N).card : ℝ) * (2 * (Z : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 2).sqrt : ℝ) * (2 * (Z : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 * (Z : ℝ) * ((N + 2).sqrt : ℝ) := by ring
  have hlogZ_nn : 0 ≤ 1 + Real.log (Z : ℝ) := by
    have : 0 ≤ Real.log (Z : ℝ) := Real.log_nonneg (by exact_mod_cast hZ)
    linarith
  have hsqrt_pos : 1 ≤ (N + 2).sqrt := Nat.le_sqrt.mpr (by omega)
  have hharm : (∑ q ∈ collarPrimeRange D N, ((q : ℝ))⁻¹) ≤ 1 + Real.log ((N + 2).sqrt : ℝ) := by
    calc
      (∑ q ∈ collarPrimeRange D N, ((q : ℝ))⁻¹)
          ≤ ∑ q ∈ Finset.Icc 1 (N + 2).sqrt, ((q : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
      _ ≤ 1 + Real.log ((N + 2).sqrt : ℝ) := sum_inv_le_log (N + 2).sqrt hsqrt_pos
  have herr2 : (∑ q ∈ collarPrimeRange D N,
      (collarSliceCutoff Z q : ℝ) ^ 2 * (1 + Real.log (collarSliceCutoff Z q : ℝ)) ^ 4) ≤
      (1 + Real.log (Z : ℝ)) ^ 4 *
        (((N + 2).sqrt : ℝ) + (Z : ℝ) ^ 2 * (1 + Real.log ((N + 2).sqrt : ℝ))) := by
    calc
      (∑ q ∈ collarPrimeRange D N,
          (collarSliceCutoff Z q : ℝ) ^ 2 * (1 + Real.log (collarSliceCutoff Z q : ℝ)) ^ 4)
          ≤ ∑ q ∈ collarPrimeRange D N,
              (1 + (Z : ℝ) ^ 2 * ((q : ℝ))⁻¹) * (1 + Real.log (Z : ℝ)) ^ 4 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
        have hz1 : (1 : ℝ) ≤ (collarSliceCutoff Z q : ℝ) :=
          by exact_mod_cast one_le_collarSliceCutoff Z q
        have hlog_q_nn : 0 ≤ 1 + Real.log (collarSliceCutoff Z q : ℝ) := by
          have : 0 ≤ Real.log (collarSliceCutoff Z q : ℝ) := Real.log_nonneg hz1
          linarith
        have hlog_le : 1 + Real.log (collarSliceCutoff Z q : ℝ) ≤ 1 + Real.log (Z : ℝ) := by
          linarith [Real.log_le_log (by positivity) (collarSliceCutoff_cast_le hZ hq1)]
        exact mul_le_mul (collarSliceCutoff_sq_le hq1)
          (pow_le_pow_left₀ hlog_q_nn hlog_le 4) (pow_nonneg hlog_q_nn 4) (by positivity)
      _ = (1 + Real.log (Z : ℝ)) ^ 4 *
            (((collarPrimeRange D N).card : ℝ) +
              (Z : ℝ) ^ 2 * ∑ q ∈ collarPrimeRange D N, ((q : ℝ))⁻¹) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, mul_comm]
      _ ≤ (1 + Real.log (Z : ℝ)) ^ 4 *
            (((N + 2).sqrt : ℝ) + (Z : ℝ) ^ 2 * (1 + Real.log ((N + 2).sqrt : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlogZ_nn 4)
        exact add_le_add hcard_le (mul_le_mul_of_nonneg_left hharm (sq_nonneg _))
  linarith

end TruthMines.TwinPrimeParityBarrier
