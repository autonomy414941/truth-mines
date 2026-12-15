module

public import TruthMines.TwinPrimeParityBarrier.QuarterRoughLiouvilleReduction

/-!
# Duplicate-Free Ordered Triprime Bijection and Switched Selberg Upper Bounds

In the one-quarter roughness regime $N + 2 < z^4$ (`QuarterRoughLiouvilleReduction.lean`),
$$2\,|\mathcal{T}(D, N)|
  = |\mathcal{S}(z, D, N)| - 2\,|\mathcal{S}_{\Omega = 3}(z, D, N)|
    - \sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2).$$

This module proves:

1. **Unique Ordered Triprime Factorization & Exact Duplicate-Free Bijection
   (`eq_of_ordered_triprime_mul_eq`, `siftedTriprimeShifts_card_eq_sum_orderedTriprimeSlices`)**:
   Every $z$-rough integer $m$ with $\Omega(m) = 3$ factors uniquely as $m = q_1 q_2 q_3$ with
   ordered primes $z \le q_1 \le q_2 \le q_3$ ($q_1 q_2^2 \le m$). Consequently,
   `siftedTriprimeShifts z D N` decomposes with **zero duplicate counting** into disjoint slices
   `orderedTriprimeSliceFinset q₁ q₂ D N` over $(q_1, q_2) \in \texttt{orderedTriprimeBasePairs } z\ N$.

2. **Switched 1-Form and 2-Form Selberg Upper Bounds on Ordered Triprime Slices
   (`orderedTriprimeSliceFinset_card_le_switchedOneFormSelberg`,
    `orderedTriprimeSliceFinset_card_le_switchedTwoFormSelberg`,
    `siftedTriprimeShifts_card_le_sum_switchedTwoFormSelberg`)**:
   Shifting $m = q_3 + 1 - q_2 \in [1, \lfloor (N + 2)/(q_1 q_2) \rfloor + 1 - q_2]$ preserves
   $q_2 \le q_3$ while applying Chen-switched 1-form (`p = (q₁ q₂) m + (q₁ q₂ (q₂ - 1) - 2)`) and
   2-form (`det = -2`, `E = 2 q₁ q₂`) Selberg upper bounds with uniform local factor bound
   $\frac{q_1 q_2}{\varphi(q_1 q_2)} \le \frac{q_1}{q_1 - 1}\frac{q_2}{q_2 - 1}$ and pair-dependent
   cutoffs $z_0(q_1, q_2)$.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators
open TruthMines.Core.NumberTheory.Sieve

/-- Ordered prime base pairs `(q₁, q₂)` with `z ≤ q₁ ≤ q₂` and `q₁ * q₂^2 ≤ N + 2` indexing
`z`-rough triprimes `q₁ * q₂ * q₃ ≤ N + 2` (`q₂ ≤ q₃`). -/
def orderedTriprimeBasePairs (z N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc z (N + 2)) ×ˢ (Finset.Icc z (N + 2))).filter
    (fun p => Nat.Prime p.1 ∧ Nat.Prime p.2 ∧ p.1 ≤ p.2 ∧ p.1 * p.2 * p.2 ≤ N + 2)

/-- Ordered largest-prime cofactors `q₃ ∈ [q₂, (N + 2) / (q₁ * q₂)]` such that `q₃` is prime,
`q₁ * q₂ * q₃ - 2 ∈ (D, N]`, and `p = q₁ * q₂ * q₃ - 2` is prime. -/
noncomputable def orderedTriprimeSliceFinset (q₁ q₂ D N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc q₂ ((N + 2) / (q₁ * q₂))).filter
    (fun q₃ => Nat.Prime q₃ ∧ D + 2 < q₁ * q₂ * q₃ ∧ Nat.Prime (q₁ * q₂ * q₃ - 2))

/-- **Unique Prime Factorization of Ordered Triprimes**:
If `q₁ ≤ q₂ ≤ q₃` and `r₁ ≤ r₂ ≤ r₃` are primes with `q₁ * q₂ * q₃ = r₁ * r₂ * r₃`, then
`(q₁, q₂, q₃) = (r₁, r₂, r₃)`. -/
theorem eq_of_ordered_triprime_mul_eq {q₁ q₂ q₃ r₁ r₂ r₃ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hq₃ : Nat.Prime q₃)
    (hr₁ : Nat.Prime r₁) (hr₂ : Nat.Prime r₂) (hr₃ : Nat.Prime r₃)
    (hq12 : q₁ ≤ q₂) (hq23 : q₂ ≤ q₃) (hr12 : r₁ ≤ r₂) (hr23 : r₂ ≤ r₃)
    (hmul : q₁ * q₂ * q₃ = r₁ * r₂ * r₃) :
    q₁ = r₁ ∧ q₂ = r₂ ∧ q₃ = r₃ := by
  have hle_min : ∀ {a b c x y z : ℕ}, Nat.Prime a → Nat.Prime x → Nat.Prime y → Nat.Prime z →
      x ≤ y → y ≤ z → a * b * c = x * y * z → x ≤ a := by
    intro a b c x y z ha hx hy hz hxy hyz heq
    have hdvd : a ∣ x * y * z := ⟨b * c, by linarith⟩
    rcases ha.dvd_mul.mp hdvd with hxy_dvd | hz_dvd
    · rcases ha.dvd_mul.mp hxy_dvd with hx_dvd | hy_dvd
      · have := (hx.dvd_iff_eq ha.ne_one).mp hx_dvd; omega
      · have := (hy.dvd_iff_eq ha.ne_one).mp hy_dvd; omega
    · have := (hz.dvd_iff_eq ha.ne_one).mp hz_dvd; omega
  have hr₁_le : r₁ ≤ q₁ := hle_min hq₁ hr₁ hr₂ hr₃ hr12 hr23 hmul
  have hq₁_le : q₁ ≤ r₁ := hle_min hr₁ hq₁ hq₂ hq₃ hq12 hq23 hmul.symm
  have h1 : q₁ = r₁ := le_antisymm hq₁_le hr₁_le
  subst h1
  have hmul2 : q₂ * q₃ = r₂ * r₃ := by
    apply Nat.eq_of_mul_eq_mul_left hq₁.pos
    linarith
  exact ⟨rfl, eq_and_eq_of_ordered_prime_mul_eq hq₂ hq₃ hr₂ hr₃ hq23 hr23 hmul2⟩

/-- Every `z`-rough integer `m` with `bigOmega m = 3` admits an ordered prime factorization
`m = q₁ * q₂ * q₃` with `z ≤ q₁ ≤ q₂ ≤ q₃`. -/
theorem exists_ordered_triprime_of_bigOmega_eq_three {z m : ℕ}
    (hrough : IsRough z m) (hΩ : bigOmega m = 3) :
    ∃ q₁ q₂ q₃ : ℕ, Nat.Prime q₁ ∧ Nat.Prime q₂ ∧ Nat.Prime q₃ ∧
      z ≤ q₁ ∧ q₁ ≤ q₂ ∧ q₂ ≤ q₃ ∧ q₁ * q₂ * q₃ = m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [bigOmega] at hΩ
  unfold bigOmega at hΩ
  have hsort := Nat.primeFactorsList_sorted m
  have hprod := Nat.prod_primeFactorsList hm0
  generalize hL : m.primeFactorsList = L at hΩ hsort hprod
  rcases L with _ | ⟨q₁, _ | ⟨q₂, _ | ⟨q₃, _ | _⟩⟩⟩
  · simp at hΩ
  · simp at hΩ
  · simp at hΩ
  · have hmem₁ : q₁ ∈ m.primeFactorsList := by simp [hL]
    have hmem₂ : q₂ ∈ m.primeFactorsList := by simp [hL]
    have hmem₃ : q₃ ∈ m.primeFactorsList := by simp [hL]
    have hq₁ : Nat.Prime q₁ := Nat.prime_of_mem_primeFactorsList hmem₁
    have hq₂ : Nat.Prime q₂ := Nat.prime_of_mem_primeFactorsList hmem₂
    have hq₃ : Nat.Prime q₃ := Nat.prime_of_mem_primeFactorsList hmem₃
    have hzq₁ : z ≤ q₁ := hrough q₁ hq₁ (Nat.dvd_of_mem_primeFactorsList hmem₁)
    have hsort' : [q₁, q₂, q₃].Pairwise (· ≤ ·) := hsort.pairwise
    rw [List.pairwise_cons] at hsort'
    have hq12 : q₁ ≤ q₂ := hsort'.1 q₂ List.mem_cons_self
    have hsort2 := hsort'.2
    rw [List.pairwise_cons] at hsort2
    have hq23 : q₂ ≤ q₃ := hsort2.1 q₃ List.mem_cons_self
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    exact ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq12, hq23, by linarith⟩
  · simp at hΩ

/-- Conversely, any product `q₁ * q₂ * q₃` of three primes with `z ≤ q₁ ≤ q₂ ≤ q₃` is `z`-rough
and satisfies `bigOmega (q₁ * q₂ * q₃) = 3`. -/
theorem isRough_and_bigOmega_eq_three_of_ordered_triprime {z q₁ q₂ q₃ : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hq₃ : Nat.Prime q₃)
    (hzq₁ : z ≤ q₁) (hq12 : q₁ ≤ q₂) (hq23 : q₂ ≤ q₃) :
    IsRough z (q₁ * q₂ * q₃) ∧ bigOmega (q₁ * q₂ * q₃) = 3 := by
  refine ⟨fun r hr hdvd => ?_, ?_⟩
  · rcases hr.dvd_mul.mp hdvd with h12 | h3
    · rcases hr.dvd_mul.mp h12 with h1 | h2
      · have := (hq₁.dvd_iff_eq hr.ne_one).mp h1; omega
      · have := (hq₂.dvd_iff_eq hr.ne_one).mp h2; omega
    · have := (hq₃.dvd_iff_eq hr.ne_one).mp h3; omega
  · unfold bigOmega
    have hp12 : (q₁ * q₂).primeFactorsList.length = 2 := by
      rw [(Nat.perm_primeFactorsList_mul hq₁.ne_zero hq₂.ne_zero).length_eq,
        List.length_append, Nat.primeFactorsList_prime hq₁, Nat.primeFactorsList_prime hq₂]
      rfl
    rw [(Nat.perm_primeFactorsList_mul (mul_ne_zero hq₁.ne_zero hq₂.ne_zero) hq₃.ne_zero).length_eq,
      List.length_append, hp12, Nat.primeFactorsList_prime hq₃]
    rfl
/-- **Exact Duplicate-Free Ordered Triprime Slice Identity**:
`siftedTriprimeShifts z D N` decomposes bijectively (with zero multiplicity overcounting) into the
disjoint union of `orderedTriprimeSliceFinset q₁ q₂ D N` over `(q₁, q₂) ∈ orderedTriprimeBasePairs z N`. -/
theorem siftedTriprimeShifts_card_eq_sum_orderedTriprimeSlices (z D N : ℕ) :
    (siftedTriprimeShifts z D N).card =
      ∑ pq ∈ orderedTriprimeBasePairs z N,
        (orderedTriprimeSliceFinset pq.1 pq.2 D N).card := by
  classical
  let sliceImg (pq : ℕ × ℕ) : Finset ℕ :=
    (orderedTriprimeSliceFinset pq.1 pq.2 D N).image (fun q₃ => pq.1 * pq.2 * q₃ - 2)
  have hext : siftedTriprimeShifts z D N = (orderedTriprimeBasePairs z N).biUnion sliceImg := by
    ext p
    simp only [Finset.mem_biUnion]
    constructor
    · intro hp
      simp only [siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter,
        Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hDp, hpN⟩, hp_prime, hrough⟩, hΩ⟩
      rcases exists_ordered_triprime_of_bigOmega_eq_three hrough hΩ with
        ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq12, hq23, hmul⟩
      have h122 : q₁ * q₂ * q₂ ≤ N + 2 := by
        calc
          q₁ * q₂ * q₂ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) hq23
          _ = p + 2 := hmul
          _ ≤ N + 2 := by omega
      have hq₂_le : q₂ ≤ N + 2 := by
        calc
          q₂ = 1 * 1 * q₂ := by ring
          _ ≤ q₁ * q₂ * q₂ := Nat.mul_le_mul (Nat.mul_le_mul hq₁.pos hq₂.pos) (le_refl q₂)
          _ ≤ N + 2 := h122
      refine ⟨(q₁, q₂), ?_, ?_⟩
      · simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨hzq₁, by omega⟩, ⟨by omega, hq₂_le⟩⟩, hq₁, hq₂, hq12, h122⟩
      · simp only [sliceImg, Finset.mem_image]
        refine ⟨q₃, ?_, by omega⟩
        simp only [orderedTriprimeSliceFinset, Finset.mem_filter, Finset.mem_Icc]
        have hq₃_div : q₃ ≤ (N + 2) / (q₁ * q₂) := by
          rw [Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)]
          linarith
        exact ⟨⟨hq23, hq₃_div⟩, hq₃, by omega, by rwa [show q₁ * q₂ * q₃ - 2 = p by omega]⟩
    · rintro ⟨⟨q₁, q₂⟩, hpq, hp_img⟩
      simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc] at hpq
      rcases hpq with ⟨⟨⟨hzq₁, _⟩, _⟩, hq₁, hq₂, hq12, _⟩
      simp only [sliceImg, Finset.mem_image] at hp_img
      rcases hp_img with ⟨q₃, hq₃_mem, rfl⟩
      simp only [orderedTriprimeSliceFinset, Finset.mem_filter, Finset.mem_Icc] at hq₃_mem
      rcases hq₃_mem with ⟨⟨hq23, hq₃_div⟩, hq₃, hD_lt, hp_prime⟩
      have hmul_le : q₁ * q₂ * q₃ ≤ N + 2 := by
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)).mp hq₃_div
        linarith
      have hp_add : q₁ * q₂ * q₃ - 2 + 2 = q₁ * q₂ * q₃ := by omega
      rcases isRough_and_bigOmega_eq_three_of_ordered_triprime hq₁ hq₂ hq₃ hzq₁ hq12 hq23 with
        ⟨hrough, hΩ⟩
      simp only [siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter, Finset.mem_Ioc]
      rw [hp_add]
      exact ⟨⟨⟨by omega, by omega⟩, hp_prime, hrough⟩, hΩ⟩
  have hdisj : Set.PairwiseDisjoint (orderedTriprimeBasePairs z N : Set (ℕ × ℕ)) sliceImg := by
    intro ⟨q₁, q₂⟩ hpq ⟨r₁, r₂⟩ hpr hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [orderedTriprimeBasePairs, Finset.mem_coe, Finset.mem_filter] at hpq hpr
    simp only [sliceImg, Finset.mem_image, orderedTriprimeSliceFinset,
      Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    rcases hp₁ with ⟨q₃, ⟨⟨hq23, _⟩, hq₃, hDq, _⟩, hpeq₁⟩
    rcases hp₂ with ⟨r₃, ⟨⟨hr23, _⟩, hr₃, hDr, _⟩, hpeq₂⟩
    have hmul : q₁ * q₂ * q₃ = r₁ * r₂ * r₃ := by omega
    rcases eq_of_ordered_triprime_mul_eq hpq.2.1 hpq.2.2.1 hq₃ hpr.2.1 hpr.2.2.1 hr₃
      hpq.2.2.2.1 hq23 hpr.2.2.2.1 hr23 hmul with ⟨rfl, rfl, _⟩
    exact hne rfl
  rw [hext, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun ⟨q₁, q₂⟩ hpq => ?_
  simp only [orderedTriprimeBasePairs, Finset.mem_filter] at hpq
  have hpos12 : 0 < q₁ * q₂ := Nat.mul_pos hpq.2.1.pos hpq.2.2.1.pos
  dsimp [sliceImg]
  refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
  simp only [Finset.mem_coe, orderedTriprimeSliceFinset, Finset.mem_filter] at ha hb
  have hmul : (q₁ * q₂) * a = (q₁ * q₂) * b := by
    have ha2 : 2 < q₁ * q₂ * a := lt_of_le_of_lt (by omega) ha.2.2.1
    have hb2 : 2 < q₁ * q₂ * b := lt_of_le_of_lt (by omega) hb.2.2.1
    have hsub : q₁ * q₂ * a - 2 = q₁ * q₂ * b - 2 := hab
    omega
  exact Nat.eq_of_mul_eq_mul_left hpos12 hmul

/-- Uniform lower bound `(q₁ - 1) * (q₂ - 1) ≤ φ(q₁ * q₂)` valid for all primes `q₁, q₂`. -/
lemma mul_pred_le_totient_mul_primes {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) :
    (q₁ - 1) * (q₂ - 1) ≤ (q₁ * q₂).totient := by
  by_cases heq : q₁ = q₂
  · subst heq
    have hsq : q₁ * q₁ = q₁ ^ 2 := (sq q₁).symm
    rw [hsq, Nat.totient_prime_pow hq₁ (by decide : 0 < 2)]
    change (q₁ - 1) * (q₁ - 1) ≤ q₁ ^ 1 * (q₁ - 1)
    rw [pow_one]
    exact Nat.mul_le_mul_right (q₁ - 1) (Nat.sub_le q₁ 1)
  · have hcop : Nat.Coprime q₁ q₂ :=
      (hq₁.coprime_iff_not_dvd).mpr fun hdvd =>
        heq ((hq₂.dvd_iff_eq hq₁.ne_one).mp hdvd).symm
    rw [Nat.totient_mul hcop, Nat.totient_prime hq₁, Nat.totient_prime hq₂]

lemma totient_two_mul_odd_primes {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (h1 : 3 ≤ q₁) (h2 : 3 ≤ q₂) :
    (2 * (q₁ * q₂)).totient = (q₁ * q₂).totient := by
  have hcop1 : Nat.Coprime 2 q₁ :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr fun hdvd => by
      have := (hq₁.dvd_iff_eq (by decide)).mp hdvd; omega
  have hcop2 : Nat.Coprime 2 q₂ :=
    (Nat.prime_two.coprime_iff_not_dvd).mpr fun hdvd => by
      have := (hq₂.dvd_iff_eq (by decide)).mp hdvd; omega
  rw [Nat.totient_mul (hcop1.mul_right hcop2), Nat.totient_prime Nat.prime_two]
  omega

/-- **Switched 1-Form Selberg Upper Bound on Ordered Triprime Slices**:
Shifting `m = q₃ + 1 - q₂ ∈ [1, (N + 2)/(q₁ q₂) + 1 - q₂]` applies `linearFormsPrimeCount_one_le_of_cutoff`
to `p = (q₁ q₂) m + (q₁ q₂ (q₂ - 1) - 2)` while preserving the `q₂ ≤ q₃` truncation. -/
theorem orderedTriprimeSliceFinset_card_le_switchedOneFormSelberg
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (D N : ℕ) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    ((orderedTriprimeSliceFinset q₁ q₂ D N).card : ℝ) ≤
      ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1)) *
        ((((N + 2) / (q₁ * q₂) + 1 - q₂ : ℕ) : ℝ) / Real.log ((z₀ : ℝ) + 1)) +
        (z₀ : ℝ) + (z₀ : ℝ) ^ 2 := by
  classical
  let Ys : ℕ := (N + 2) / (q₁ * q₂) + 1 - q₂
  let Q : ℕ := q₁ * q₂
  let b₁ : ℤ := (Q : ℤ) * ((q₂ - 1 : ℕ) : ℤ) - 2
  have hQ1 : 1 ≤ Q := Nat.mul_pos hq₁.pos hq₂.pos
  have himg : (orderedTriprimeSliceFinset q₁ q₂ D N).image (fun q₃ => q₃ + 1 - q₂) ⊆
      linearFormsPrimeFinset 1 (fun _ => (Q : ℤ)) (fun _ => b₁) (Ys : ℝ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨q₃, hq₃, rfl⟩
    simp only [orderedTriprimeSliceFinset, Finset.mem_filter, Finset.mem_Icc] at hq₃
    rcases hq₃ with ⟨⟨hq23, hq₃_le⟩, _, hD_lt, hp_prime⟩
    rw [mem_linearFormsPrimeFinset_iff, Nat.floor_natCast]
    have hm1 : 1 ≤ q₃ + 1 - q₂ := by omega
    have hle_Ys : q₃ + 1 - q₂ ≤ Ys := by
      change q₃ + 1 - q₂ ≤ (N + 2) / (q₁ * q₂) + 1 - q₂
      omega
    refine ⟨⟨hm1, hle_Ys⟩, fun _ => ⟨Q * q₃ - 2, hp_prime, ?_⟩⟩
    dsimp [b₁, Q]
    have hge2 : 2 ≤ q₁ * q₂ * q₃ := le_of_lt (lt_of_le_of_lt (Nat.le_add_left 2 D) hD_lt)
    rw [Nat.cast_sub hge2]
    have hq₂_pos : 1 ≤ q₂ := hq₂.pos
    have hq₃_eq : q₃ = (q₃ + 1 - q₂) + (q₂ - 1) := by omega
    have hmul : q₁ * q₂ * q₃ = q₁ * q₂ * (q₃ + 1 - q₂) + q₁ * q₂ * (q₂ - 1) := by
      conv_lhs => rw [hq₃_eq]
      exact Nat.mul_add (q₁ * q₂) (q₃ + 1 - q₂) (q₂ - 1)
    push_cast [hmul]
    ring
  have hinj : Set.InjOn (fun q₃ : ℕ => q₃ + 1 - q₂)
      (orderedTriprimeSliceFinset q₁ q₂ D N : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, orderedTriprimeSliceFinset, Finset.mem_filter,
      Finset.mem_Icc] at ha hb
    dsimp only at heq
    have := ha.1.1
    have := hb.1.1
    omega
  have hcard : (orderedTriprimeSliceFinset q₁ q₂ D N).card ≤
      linearFormsPrimeCount 1 (fun _ => (Q : ℤ)) (fun _ => b₁) (Ys : ℝ) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hsel := linearFormsPrimeCount_one_le_of_cutoff hQ1 b₁ (Nat.cast_nonneg Ys) hz₀
  have hq1_sub : (0 : ℝ) < (q₁ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁.two_le
    linarith
  have hq2_sub : (0 : ℝ) < (q₂ : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂.two_le
    linarith
  have htot_ge : ((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1) ≤ (Q.totient : ℝ) := by
    have h := mul_pred_le_totient_mul_primes hq₁ hq₂
    have hcast : (((q₁ - 1) * (q₂ - 1) : ℕ) : ℝ) ≤ (Q.totient : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_sub (by have := hq₁.two_le; omega),
      Nat.cast_sub (by have := hq₂.two_le; omega), Nat.cast_one] at hcast
  have hloc : (Q : ℝ) / (Q.totient : ℝ) ≤
      ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1)) := by
    have hQ_cast : (Q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := Nat.cast_mul q₁ q₂
    have hrhs : ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1)) =
        ((q₁ : ℝ) * (q₂ : ℝ)) / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := by
      field_simp [hq1_sub.ne', hq2_sub.ne']
    rw [hQ_cast, hrhs]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hq1_sub hq2_sub) htot_ge
  have hz₀_real : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hz₀
  have hlog_pos : 0 < Real.log ((z₀ : ℝ) + 1) := Real.log_pos (by linarith)
  refine (Nat.cast_le.mpr hcard).trans (hsel.trans ?_)
  have hmain : (Q : ℝ) / (Q.totient : ℝ) * ((Ys : ℝ) / Real.log ((z₀ : ℝ) + 1)) ≤
      ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1)) *
        ((Ys : ℝ) / Real.log ((z₀ : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hloc (div_nonneg (Nat.cast_nonneg Ys) hlog_pos.le)
  linarith

/-- **Switched 2-Form Selberg Upper Bound on Ordered Triprime Slices**:
Simultaneously sieves `L₀(m) = m + (q₂ - 1) = q₃` and `L₁(m) = (q₁ q₂) m + (q₁ q₂ (q₂ - 1) - 2)`
(`det = -2`, `E = 2 q₁ q₂`) for odd primes `3 ≤ q₁ ≤ q₂`. -/
theorem orderedTriprimeSliceFinset_card_le_switchedTwoFormSelberg
    {q₁ q₂ : ℕ} (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (h1 : 3 ≤ q₁) (h2 : 3 ≤ q₂)
    (D N : ℕ) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    ((orderedTriprimeSliceFinset q₁ q₂ D N).card : ℝ) ≤
      (2 * ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1))) ^ 2 *
        ((((N + 2) / (q₁ * q₂) + 1 - q₂ : ℕ) : ℝ) /
          (Real.log ((⌊Real.sqrt z₀⌋₊ : ℝ) + 1)) ^ 2) +
        2 * (z₀ : ℝ) + (z₀ : ℝ) ^ 2 * (1 + Real.log (z₀ : ℝ)) ^ 4 := by
  classical
  let Ys : ℕ := (N + 2) / (q₁ * q₂) + 1 - q₂
  let Q : ℕ := q₁ * q₂
  let b₀ : ℤ := ((q₂ - 1 : ℕ) : ℤ)
  let b₁ : ℤ := ((Q * (q₂ - 1) - 2 : ℕ) : ℤ)
  have hQ_ge2 : 2 ≤ Q * (q₂ - 1) := by
    dsimp [Q]
    calc
      2 ≤ 3 * 3 * 2 := by decide
      _ ≤ q₁ * q₂ * (q₂ - 1) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (by omega)
  have himg : (orderedTriprimeSliceFinset q₁ q₂ D N).image (fun q₃ => q₃ + 1 - q₂) ⊆
      linearFormsPrimeFinset 2 ![1, (Q : ℤ)] ![b₀, b₁] (Ys : ℝ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨q₃, hq₃_mem, rfl⟩
    simp only [orderedTriprimeSliceFinset, Finset.mem_filter, Finset.mem_Icc] at hq₃_mem
    rcases hq₃_mem with ⟨⟨hq23, hq₃_le⟩, hq₃_prime, hD_lt, hp_prime⟩
    rw [mem_linearFormsPrimeFinset_iff, Nat.floor_natCast]
    have hle_Ys : q₃ + 1 - q₂ ≤ Ys := by
      change q₃ + 1 - q₂ ≤ (N + 2) / (q₁ * q₂) + 1 - q₂
      omega
    refine ⟨⟨by omega, hle_Ys⟩, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => Fin.elim0 r) j) i
    · refine ⟨q₃, hq₃_prime, ?_⟩
      simp only [Matrix.cons_val_zero, one_mul]
      dsimp [b₀]
      have h0 : (q₃ + 1 - q₂) + (q₂ - 1) = q₃ := by omega
      exact_mod_cast h0
    · refine ⟨Q * q₃ - 2, hp_prime, ?_⟩
      simp only [Matrix.cons_val_succ, Matrix.cons_val_zero]
      dsimp [b₁]
      have hnat : Q * (q₃ + 1 - q₂) + (Q * (q₂ - 1) - 2) = Q * q₃ - 2 := by
        have hq₃_eq : q₃ = (q₃ + 1 - q₂) + (q₂ - 1) := by omega
        have hmul : Q * q₃ = Q * (q₃ + 1 - q₂) + Q * (q₂ - 1) := by
          conv_lhs => rw [hq₃_eq]
          exact Nat.mul_add Q (q₃ + 1 - q₂) (q₂ - 1)
        omega
      exact_mod_cast hnat
  have hinj : Set.InjOn (fun q₃ : ℕ => q₃ + 1 - q₂)
      (orderedTriprimeSliceFinset q₁ q₂ D N : Set ℕ) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, orderedTriprimeSliceFinset, Finset.mem_filter,
      Finset.mem_Icc] at ha hb
    dsimp only at heq
    have := ha.1.1
    have := hb.1.1
    omega
  have hcard : (orderedTriprimeSliceFinset q₁ q₂ D N).card ≤
      linearFormsPrimeCount 2 ![1, (Q : ℤ)] ![b₀, b₁] (Ys : ℝ) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have hdet : ((1 : ℤ) * b₁ - (Q : ℤ) * b₀).natAbs ∣ 2 * Q := by
    have hdet_eq : (1 : ℤ) * b₁ - (Q : ℤ) * b₀ = -2 := by
      dsimp [b₀, b₁]
      rw [Nat.cast_sub hQ_ge2, Nat.cast_mul]
      push_cast
      ring
    rw [hdet_eq]
    exact dvd_mul_right 2 Q
  have hQ_pos : 0 < Q := Nat.mul_pos hq₁.pos hq₂.pos
  have hsel := twoLinearFormsPrimeCount_le
    (a₀ := 1) (b₀ := b₀) (a₁ := (Q : ℤ)) (b₁ := b₁) (E := 2 * Q)
    (by decide) (by exact_mod_cast hQ_pos.ne') (by omega)
    (dvd_mul_right 2 Q) (one_dvd (2 * Q)) (by simp) hdet (Nat.cast_nonneg Ys) hz₀
  have htot2 : ((2 * Q).totient : ℝ) = (Q.totient : ℝ) := by
    dsimp [Q]
    exact_mod_cast totient_two_mul_odd_primes hq₁ hq₂ h1 h2
  have hq1_sub : (0 : ℝ) < (q₁ : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast h1
    linarith
  have hq2_sub : (0 : ℝ) < (q₂ : ℝ) - 1 := by
    have h3 : (3 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast h2
    linarith
  have htot_ge : ((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1) ≤ (Q.totient : ℝ) := by
    have h := mul_pred_le_totient_mul_primes hq₁ hq₂
    have hcast : (((q₁ - 1) * (q₂ - 1) : ℕ) : ℝ) ≤ (Q.totient : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hloc : ((2 * Q : ℕ) : ℝ) / ((2 * Q).totient : ℝ) ≤
      2 * ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1)) := by
    rw [htot2]
    have h2Q : ((2 * Q : ℕ) : ℝ) = 2 * ((q₁ : ℝ) * (q₂ : ℝ)) := by
      dsimp [Q]; push_cast; ring
    have hrhs : 2 * ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1)) =
        (2 * ((q₁ : ℝ) * (q₂ : ℝ))) / (((q₁ : ℝ) - 1) * ((q₂ : ℝ) - 1)) := by
      field_simp [hq1_sub.ne', hq2_sub.ne']
    rw [h2Q, hrhs]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hq1_sub hq2_sub) htot_ge
  refine (Nat.cast_le.mpr hcard).trans (hsel.trans ?_)
  have hsq : (((2 * Q : ℕ) : ℝ) / ((2 * Q).totient : ℝ)) ^ 2 ≤
      (2 * ((q₁ : ℝ) / ((q₁ : ℝ) - 1)) * ((q₂ : ℝ) / ((q₂ : ℝ) - 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hloc 2
  have hmain := mul_le_mul_of_nonneg_right hsq
    (div_nonneg (Nat.cast_nonneg Ys) (sq_nonneg (Real.log ((⌊Real.sqrt z₀⌋₊ : ℝ) + 1))))
  linarith

/-- **Global Switched Two-Form Selberg Bound on `siftedTriprimeShifts z D N`** (`z ≥ 3`):
Sums `orderedTriprimeSliceFinset_card_le_switchedTwoFormSelberg` across all active ordered pairs
`(q₁, q₂) ∈ orderedTriprimeBasePairs z N` with pair-dependent Selberg cutoffs `z₀(q₁, q₂)`. -/
theorem siftedTriprimeShifts_card_le_sum_switchedTwoFormSelberg
    {z : ℕ} (hz3 : 3 ≤ z) (D N : ℕ) (z₀ : ℕ × ℕ → ℕ)
    (hz₀ : ∀ pq ∈ orderedTriprimeBasePairs z N, 1 ≤ z₀ pq) :
    ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ∑ pq ∈ orderedTriprimeBasePairs z N,
        ((2 * ((pq.1 : ℝ) / ((pq.1 : ℝ) - 1)) * ((pq.2 : ℝ) / ((pq.2 : ℝ) - 1))) ^ 2 *
          ((((N + 2) / (pq.1 * pq.2) + 1 - pq.2 : ℕ) : ℝ) /
            (Real.log ((⌊Real.sqrt (z₀ pq)⌋₊ : ℝ) + 1)) ^ 2) +
          2 * (z₀ pq : ℝ) + (z₀ pq : ℝ) ^ 2 * (1 + Real.log (z₀ pq : ℝ)) ^ 4) := by
  rw [siftedTriprimeShifts_card_eq_sum_orderedTriprimeSlices z D N, Nat.cast_sum]
  refine Finset.sum_le_sum fun pq hpq => ?_
  have hpq_mem := hpq
  simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc] at hpq_mem
  rcases hpq_mem with ⟨⟨⟨hz1, _⟩, ⟨hz2, _⟩⟩, hq₁, hq₂, _, _⟩
  exact orderedTriprimeSliceFinset_card_le_switchedTwoFormSelberg hq₁ hq₂
    (le_trans hz3 hz1) (le_trans hz3 hz2) D N (hz₀ pq hpq)

/-! ### Part 4: Global Chen-Switched Selberg Progression Interchange Bound -/

/-- Duplicate-free finset of all ordered prime triples `(q₁, q₂, q₃)` with `z ≤ q₁ ≤ q₂ ≤ q₃` and
`D + 2 < q₁ * q₂ * q₃ ≤ N + 2` (before testing primality of `q₁ * q₂ * q₃ - 2`). -/
def orderedTriprimeTriples (z D N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (orderedTriprimeBasePairs z N).biUnion fun pq =>
    ((Finset.Icc pq.2 ((N + 2) / (pq.1 * pq.2))).filter
      (fun q₃ => Nat.Prime q₃ ∧ D + 2 < pq.1 * pq.2 * q₃)).image
      (fun q₃ => (pq.1, pq.2, q₃))

/-- **Global Chen-Switched Selberg Upper-Bound Progression Identity**:
Unlike fiberwise per-`(q₁, q₂)` sieving (which is limited by the short inner interval
`(N + 2) / (q₁ q₂)`), applying a single global upper-bound Selberg weight `lam : ℕ → ℝ`
(`lam 1 = 1`, supported on `[1, z₀]` with `z₀ ≤ D`) to `n = q₁ q₂ q₃ - 2` across the full
triprime ensemble `orderedTriprimeTriples z D N` bounds `(siftedTriprimeShifts z D N).card` by a
global bilinear progression sum over `lcm(d₁, d₂) ≤ z₀^2`. -/
theorem siftedTriprimeShifts_card_le_globalSwitchedSelberg
    {z D N z₀ : ℕ} (hz₀1 : 1 ≤ z₀) (hz₀D : z₀ ≤ D) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    ((siftedTriprimeShifts z D N).card : ℝ) ≤
      ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
        lam d₁ * lam d₂ *
          (((orderedTriprimeTriples z D N).filter
            (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
  let M₃ := orderedTriprimeTriples z D N
  let P₃ := M₃.filter (fun t => Nat.Prime (t.1 * t.2.1 * t.2.2 - 2))
  let W (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 z₀, if d ∣ m then lam d else 0
  have hbij_card : (siftedTriprimeShifts z D N).card ≤ P₃.card := by
    have hinj_map : ∀ p ∈ siftedTriprimeShifts z D N,
        ∃ t ∈ P₃, t.1 * t.2.1 * t.2.2 - 2 = p := by
      intro p hp
      simp only [siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter,
        Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨⟨hDp, hpN⟩, hp_prime, hrough⟩, hΩ3⟩
      rcases exists_ordered_triprime_of_bigOmega_eq_three hrough hΩ3 with
        ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq₁₂, hq₂₃, hmul⟩
      refine ⟨(q₁, q₂, q₃), ?_, by dsimp; omega⟩
      simp only [P₃, M₃, orderedTriprimeTriples, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_Icc]
      refine ⟨⟨(q₁, q₂), ?_, q₃, ⟨⟨hq₂₃, ?_⟩, hq₃, by dsimp; omega⟩, rfl⟩, ?_⟩
      · simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hq₁_le : q₁ ≤ N + 2 := by
          have : 1 ≤ q₂ * q₃ := Nat.mul_pos hq₂.pos hq₃.pos
          have : q₁ * 1 ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ this
          rw [← mul_assoc, hmul] at this
          omega
        have hq₂_le : q₂ ≤ N + 2 := by
          have : 1 ≤ q₁ * q₃ := Nat.mul_pos hq₁.pos hq₃.pos
          have : 1 * q₂ ≤ (q₁ * q₃) * q₂ := Nat.mul_le_mul_right q₂ this
          have hrew : (q₁ * q₃) * q₂ = q₁ * q₂ * q₃ := by ring
          rw [hrew, hmul] at this
          omega
        have hsq : q₁ * q₂ * q₂ ≤ N + 2 := by
          have : q₁ * q₂ * q₂ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) hq₂₃
          omega
        exact ⟨⟨⟨hzq₁, hq₁_le⟩, ⟨le_trans hzq₁ hq₁₂, hq₂_le⟩⟩, hq₁, hq₂, hq₁₂, hsq⟩
      · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)).mpr (by rw [mul_comm, hmul]; omega)
      · have heq_p : q₁ * q₂ * q₃ - 2 = p := by omega
        rwa [heq_p]
    have hsurj_img : siftedTriprimeShifts z D N ⊆
        P₃.image (fun t => t.1 * t.2.1 * t.2.2 - 2) := by
      intro p hp
      rcases hinj_map p hp with ⟨t, ht, htp⟩
      exact Finset.mem_image.mpr ⟨t, ht, htp⟩
    exact (Finset.card_le_card hsurj_img).trans Finset.card_image_le
  have hW_one : ∀ t ∈ P₃, W (t.1 * t.2.1 * t.2.2 - 2) = 1 := by
    intro t ht
    have ht_mem := Finset.mem_filter.mp ht
    have hp_prime : Nat.Prime (t.1 * t.2.1 * t.2.2 - 2) := ht_mem.2
    have hD_lt : D + 2 < t.1 * t.2.1 * t.2.2 := by
      rcases Finset.mem_biUnion.mp ht_mem.1 with ⟨pq, _, hq3⟩
      rcases Finset.mem_image.mp hq3 with ⟨q₃, hq3f, heqt⟩
      have hgt := (Finset.mem_filter.mp hq3f).2.2
      rw [← heqt]
      exact hgt
    have h1_mem : 1 ∈ Finset.Icc 1 z₀ := Finset.mem_Icc.mpr ⟨le_refl 1, hz₀1⟩
    dsimp [W]
    rw [Finset.sum_eq_single 1]
    · simp [hlam1]
    · intro d hd hd1
      have hd_le : d ≤ z₀ := (Finset.mem_Icc.mp hd).2
      have hndvd : ¬ (d ∣ (t.1 * t.2.1 * t.2.2 - 2)) := by
        intro hdvd
        rcases (Nat.dvd_prime hp_prime).mp hdvd with h1 | hp_eq
        · exact hd1 h1
        · omega
      simp [hndvd]
    · intro hnot
      exact absurd h1_mem hnot
  have hP_le_M : (P₃.card : ℝ) ≤ ∑ t ∈ M₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2 := by
    have hP_eq : (P₃.card : ℝ) = ∑ t ∈ P₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2 := by
      calc
        (P₃.card : ℝ) = ∑ _t ∈ P₃, (1 : ℝ) := by simp
        _ = ∑ t ∈ P₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2 := by
          refine Finset.sum_congr rfl fun t ht => by rw [hW_one t ht]; norm_num
    rw [hP_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ M₃)
      (fun t _ _ => sq_nonneg _)
  have hexp : (∑ t ∈ M₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2) =
      ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
        lam d₁ * lam d₂ *
          ((M₃.filter (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
    calc
      (∑ t ∈ M₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2)
          = ∑ t ∈ M₃, ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
              (if d₁ ∣ (t.1 * t.2.1 * t.2.2 - 2) then lam d₁ else 0) *
              (if d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2) then lam d₂ else 0) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [sq]
            dsimp [W]
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      _ = ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀, ∑ t ∈ M₃,
            (if Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2) then lam d₁ * lam d₂ else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun t _ => ?_
            by_cases h1 : d₁ ∣ (t.1 * t.2.1 * t.2.2 - 2)
            · by_cases h2 : d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2)
              · have hl : Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2) := Nat.lcm_dvd h1 h2
                simp [h1, h2, hl]
              · have hnl : ¬ (Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2)) := fun hl =>
                  h2 (dvd_trans (Nat.dvd_lcm_right _ _) hl)
                simp [h1, h2, hnl]
            · have hnl : ¬ (Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2)) := fun hl =>
                h1 (dvd_trans (Nat.dvd_lcm_left _ _) hl)
              simp [h1, hnl]
      _ = ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
            lam d₁ * lam d₂ *
              ((M₃.filter (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hexp]
  exact (Nat.cast_le.mpr hbij_card).trans hP_le_M

/-- **Unrestricted-`z₀` Global Chen-Switched Selberg Progression Bound**:
Removes the `z₀ ≤ D` restriction of `siftedTriprimeShifts_card_le_globalSwitchedSelberg` by
splitting prime candidates `p = q₁ q₂ q₃ - 2` into `p ≤ z₀` (at most `z₀` integers) and `p > z₀`
(where `p` is prime and exceeds `z₀`, so `W(p) = lam 1 = 1` identically). This permits global
Selberg levels `z₀ = ⌊N^{θ_switch / 2}⌋₊` (`z₀^2 = N^{θ_switch}` with `θ_switch = 4 / 7 - ε`,
`3 / 5 - ε`, or `5 / 8 - ε`) arbitrarily larger than `D = ⌊N^{0.27}⌋₊`. -/
theorem siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg
    {z D N z₀ : ℕ} (hz₀1 : 1 ≤ z₀) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    ((siftedTriprimeShifts z D N).card : ℝ) ≤
      (z₀ : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
          lam d₁ * lam d₂ *
            (((orderedTriprimeTriples z D N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
  classical
  let S := siftedTriprimeShifts z D N
  let S_low := S.filter (fun p => p ≤ z₀)
  let S_high := S.filter (fun p => ¬ (p ≤ z₀))
  have hsplit_S : S.card = S_low.card + S_high.card :=
    (Finset.card_filter_add_card_filter_not (fun p => p ≤ z₀) (s := S)).symm
  have hlow_le : S_low.card ≤ z₀ := by
    have hsub : S_low ⊆ Finset.Icc 1 z₀ := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpz⟩
      have hp_prime : Nat.Prime p :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2.1
      exact Finset.mem_Icc.mpr ⟨hp_prime.pos, hpz⟩
    have hcard_Icc : (Finset.Icc 1 z₀).card = z₀ := by
      rw [Nat.card_Icc]; omega
    exact (Finset.card_le_card hsub).trans_eq hcard_Icc
  let M₃ := orderedTriprimeTriples z D N
  let P₃_high := M₃.filter (fun t =>
    Nat.Prime (t.1 * t.2.1 * t.2.2 - 2) ∧ z₀ < t.1 * t.2.1 * t.2.2 - 2)
  let W (m : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 z₀, if d ∣ m then lam d else 0
  have hbij_high : S_high.card ≤ P₃_high.card := by
    have hsub : S_high ⊆ P₃_high.image (fun t => t.1 * t.2.1 * t.2.2 - 2) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hnot_le⟩
      have hgt : z₀ < p := Nat.lt_of_not_le hnot_le
      simp only [S, siftedTriprimeShifts, siftedTwinCandidates, Finset.mem_filter,
        Finset.mem_Ioc] at hpS
      rcases hpS with ⟨⟨⟨hDp, hpN⟩, hp_prime, hrough⟩, hΩ3⟩
      rcases exists_ordered_triprime_of_bigOmega_eq_three hrough hΩ3 with
        ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hzq₁, hq₁₂, hq₂₃, hmul⟩
      refine Finset.mem_image.mpr ⟨(q₁, q₂, q₃), ?_, by dsimp; omega⟩
      simp only [P₃_high, M₃, orderedTriprimeTriples, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_Icc]
      have heq_p : q₁ * q₂ * q₃ - 2 = p := by omega
      refine ⟨⟨(q₁, q₂), ?_, q₃, ⟨⟨hq₂₃, ?_⟩, hq₃, by dsimp; omega⟩, rfl⟩, ?_, ?_⟩
      · simp only [orderedTriprimeBasePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        have hq₁_le : q₁ ≤ N + 2 := by
          have : 1 ≤ q₂ * q₃ := Nat.mul_pos hq₂.pos hq₃.pos
          have : q₁ * 1 ≤ q₁ * (q₂ * q₃) := Nat.mul_le_mul_left q₁ this
          rw [← mul_assoc, hmul] at this; omega
        have hq₂_le : q₂ ≤ N + 2 := by
          have : 1 ≤ q₁ * q₃ := Nat.mul_pos hq₁.pos hq₃.pos
          have : 1 * q₂ ≤ (q₁ * q₃) * q₂ := Nat.mul_le_mul_right q₂ this
          have hrew : (q₁ * q₃) * q₂ = q₁ * q₂ * q₃ := by ring
          rw [hrew, hmul] at this; omega
        have hsq : q₁ * q₂ * q₂ ≤ N + 2 := by
          have : q₁ * q₂ * q₂ ≤ q₁ * q₂ * q₃ := Nat.mul_le_mul_left (q₁ * q₂) hq₂₃
          omega
        exact ⟨⟨⟨hzq₁, hq₁_le⟩, ⟨le_trans hzq₁ hq₁₂, hq₂_le⟩⟩, hq₁, hq₂, hq₁₂, hsq⟩
      · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hq₁.pos hq₂.pos)).mpr (by rw [mul_comm, hmul]; omega)
      · rwa [heq_p]
      · rwa [heq_p]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hW_one : ∀ t ∈ P₃_high, W (t.1 * t.2.1 * t.2.2 - 2) = 1 := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨hp_prime, hgt_z₀⟩
    have h1_mem : 1 ∈ Finset.Icc 1 z₀ := Finset.mem_Icc.mpr ⟨le_refl 1, hz₀1⟩
    dsimp [W]
    rw [Finset.sum_eq_single 1]
    · simp [hlam1]
    · intro d hd hd1
      have hd_le : d ≤ z₀ := (Finset.mem_Icc.mp hd).2
      have hndvd : ¬ (d ∣ (t.1 * t.2.1 * t.2.2 - 2)) := by
        intro hdvd
        rcases (Nat.dvd_prime hp_prime).mp hdvd with h1 | hp_eq
        · exact hd1 h1
        · omega
      simp [hndvd]
    · intro hnot
      exact absurd h1_mem hnot
  have hP_le_M : (P₃_high.card : ℝ) ≤ ∑ t ∈ M₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2 := by
    have hP_eq : (P₃_high.card : ℝ) = ∑ t ∈ P₃_high, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2 := by
      calc
        (P₃_high.card : ℝ) = ∑ _t ∈ P₃_high, (1 : ℝ) := by simp
        _ = ∑ t ∈ P₃_high, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2 :=
          Finset.sum_congr rfl fun t ht => by rw [hW_one t ht]; norm_num
    rw [hP_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ M₃)
      (fun _ _ _ => sq_nonneg _)
  have hexp : (∑ t ∈ M₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2) =
      ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
        lam d₁ * lam d₂ *
          ((M₃.filter (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
    calc
      (∑ t ∈ M₃, (W (t.1 * t.2.1 * t.2.2 - 2)) ^ 2)
          = ∑ t ∈ M₃, ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
              (if d₁ ∣ (t.1 * t.2.1 * t.2.2 - 2) then lam d₁ else 0) *
              (if d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2) then lam d₂ else 0) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [sq]; dsimp [W]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun d₁ _ => Finset.mul_sum _ _ _
      _ = ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀, ∑ t ∈ M₃,
            (if Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2) then lam d₁ * lam d₂ else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun t _ => ?_
            by_cases h1 : d₁ ∣ (t.1 * t.2.1 * t.2.2 - 2)
            · by_cases h2 : d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2)
              · have hl : Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2) := Nat.lcm_dvd h1 h2
                simp [h1, h2, hl]
              · have hnl : ¬ (Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2)) := fun hl =>
                  h2 (dvd_trans (Nat.dvd_lcm_right _ _) hl)
                simp [h1, h2, hnl]
            · have hnl : ¬ (Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2)) := fun hl =>
                h1 (dvd_trans (Nat.dvd_lcm_left _ _) hl)
              simp [h1, hnl]
      _ = ∑ d₁ ∈ Finset.Icc 1 z₀, ∑ d₂ ∈ Finset.Icc 1 z₀,
            lam d₁ * lam d₂ *
              ((M₃.filter (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ) := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_cast : ((siftedTriprimeShifts z D N).card : ℝ) =
      (S_low.card : ℝ) + (S_high.card : ℝ) := by exact_mod_cast hsplit_S
  have hlow_cast : (S_low.card : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast hlow_le
  have hhigh_cast : (S_high.card : ℝ) ≤ (P₃_high.card : ℝ) := by exact_mod_cast hbij_high
  rw [hS_cast, ← hexp]
  linarith

end TruthMines.TwinPrimeParityBarrier
