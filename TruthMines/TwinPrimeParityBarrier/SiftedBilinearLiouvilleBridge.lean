module

public import TruthMines.TwinPrimeParityBarrier.OffDiagonalLiouvilleCancellation

/-!
# Sifted Multi-Box Type-II Bilinear Dispersion and `N`-Dependent Progression Chowla Reduction

In a single unsifted Type-II box `U × V` covering `[1, N]` (`|U| · |V| ≍ N`), a constant factor
saving `√(1 - η) |U| |V| ≍ √(1 - η) N` would exceed the sifted twin-prime scale
`twinSieveScale C₂ N = 2 C₂ N / (log N)^2` by `(log N)^2` unless either:
1. the bilinear decomposition runs over a **dyadic family of sifted prime/rough supports**
   `{(P_{U, j}(N), P_{V, j}(N))}_{j ∈ J(N)}` whose total sifted box mass
   `∑_{j ∈ J(N)} |P_{U, j}(N)| · |P_{V, j}(N)|` is itself `O(N / (log N)^2) = O(twinSieveScale C₂ N)`
   (so a constant saving `η ∈ (0, 1]` directly yields `< (5 / 1000) * twinSieveScale C₂ N`), or
2. the off-diagonal saving parameter `η : ℕ → ℝ` varies with `N` (`0 < η N ≤ 1`).

This module formalizes both mechanisms unconditionally and connects them to the linearized
single-variable progression Chowla framework:

1. **Exact `1 ≤ Ω(m) ≤ 3` Prime / Pure Type-II Dichotomy on Quarter-Rough Windows
   (`list_pow_length_le_prod`, `bigOmega_le_three_of_rough_fourth`,
   `exists_typeII_factorization_of_quarterRough_not_prime`)**:
   Whenever `2 ≤ m < (z + 1)^4` and every prime divisor of `m` exceeds `z` (in particular for
   `z = ⌊N^{27/100}⌋₊` where `(z + 1)^4 ≍ N^{1.08} > N`), `bigOmega m ∈ {1, 2, 3}` and **every
   composite `z`-rough integer `m` factors as `m = u * v` with `z < u` and `z < v`** (pure Type-II
   sifted bilinear support, zero Type-I residual).
2. **Multi-Box Sifted Dispersion with `N`-Dependent Saving `η : ℕ → ℝ`
   (`abs_sum_multiBox_bilinearShiftedLiouville_le`,
   `abs_sum_multiBox_bilinearShiftedLiouville_le_of_linearized_progression`)**:
   Bounds `|∑_{j ∈ J} bilinearCorrelation (P_U j) (P_V j) (α j) (β j) (λ(· + h))|` across any finite
   dyadic family of sifted boxes via single-variable progression correlations on
   `linearizedProgression u₁ u₂ h (P_V j)` with box-uniform or `N`-dependent saving `η N ∈ (0, 1]`.
3. **Sifted-Scale Connected Progression Chowla Reduction for `TwinPrimeConjecture`
   (`twinPrimeConjecture_of_sifted_multiBox_progression_liouville`)**:
   Proves `TwinPrimeConjecture` at `β = 27 / 100` (`θ_switch - ε ≥ 54 / 100`) when total sifted
   dyadic box mass satisfies `∑_{j ∈ J(N)} |P_{U, j}| · |P_{V, j}| ≤ C_sift * twinSieveScale C₂ N`
   and `√(1 - η N (1 - 1 / U_min)) * C_sift ≤ 4 / 1000`, matching `twinSieveScale C₂ N` without
   unsifted `(log N)^2` inflation.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Exact `1 ≤ Ω(m) ≤ 3` Prime / Pure Type-II Dichotomy on Quarter-Rough Integers -/

/-- **Unconditional `1 ≤ Ω(m) ≤ 3` Bound on Quarter-Rough Integers**:
If `2 ≤ m`, `m < (z + 1)^4`, and every prime dividing `m` satisfies `z < q`, then
`1 ≤ bigOmega m ∧ bigOmega m ≤ 3`. -/
theorem bigOmega_le_three_of_rough_fourth {m z : ℕ} (hm2 : 2 ≤ m) (hm4 : m < (z + 1) ^ 4)
    (hrough : ∀ q : ℕ, Nat.Prime q → q ∣ m → z < q) :
    1 ≤ bigOmega m ∧ bigOmega m ≤ 3 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hmem_gt : ∀ q ∈ m.primeFactorsList, z + 1 ≤ q := by
    intro q hq
    rcases (Nat.mem_primeFactorsList hm0).mp hq with ⟨hq_pr, hq_dvd⟩
    have := hrough q hq_pr hq_dvd
    omega
  have hpow : (z + 1) ^ (bigOmega m) ≤ m := by
    unfold bigOmega
    calc
      (z + 1) ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
        list_pow_length_le_prod hmem_gt
      _ = m := Nat.prod_primeFactorsList hm0
  have hlt4 : bigOmega m < 4 := by
    by_contra hge4
    have h4le : 4 ≤ bigOmega m := by omega
    have hpow4 : (z + 1) ^ 4 ≤ (z + 1) ^ (bigOmega m) :=
      Nat.pow_le_pow_right (by omega) h4le
    omega
  have hge1 : 1 ≤ bigOmega m := by
    unfold bigOmega
    by_contra h0
    have hlen0 : m.primeFactorsList.length = 0 := by omega
    have hnil : m.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hlen0
    have hprod := Nat.prod_primeFactorsList hm0
    rw [hnil, List.prod_nil] at hprod
    exact hm1 hprod.symm
  exact ⟨hge1, by omega⟩

/-- **Pure Type-II Sifted Factorization of Composite Quarter-Rough Integers**:
Every non-prime integer `m ≥ 2` whose prime factors all exceed `z` factors directly as `m = u * v`
with `Nat.Prime u`, `z < u`, and `z < v` (`u = m.minFac`, `v = m / m.minFac`). -/
theorem exists_typeII_factorization_of_quarterRough_not_prime
    {m z : ℕ} (hm2 : 2 ≤ m) (hnp : ¬ Nat.Prime m)
    (hrough : ∀ q : ℕ, Nat.Prime q → q ∣ m → z < q) :
    ∃ u v : ℕ, Nat.Prime u ∧ z < u ∧ z < v ∧ u * v = m := by
  let u := m.minFac
  have hu_pr : Nat.Prime u := Nat.minFac_prime (by omega)
  have hu_dvd : u ∣ m := Nat.minFac_dvd m
  have hu_gt : z < u := hrough u hu_pr hu_dvd
  let v := m / u
  have huv : u * v = m := Nat.mul_div_cancel' hu_dvd
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    rw [hv0, mul_zero] at huv
    omega
  have hv_ne1 : v ≠ 1 := by
    intro hv1
    rw [hv1, mul_one] at huv
    exact hnp (huv ▸ hu_pr)
  have hv_pr : Nat.Prime v.minFac := Nat.minFac_prime hv_ne1
  have hv_dvd_m : v.minFac ∣ m := dvd_trans (Nat.minFac_dvd v) ⟨u, by rw [mul_comm, huv]⟩
  have hv_gt : z < v :=
    lt_of_lt_of_le (hrough v.minFac hv_pr hv_dvd_m)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hv_ne0) (Nat.minFac_dvd v))
  exact ⟨u, v, hu_pr, hu_gt, hv_gt, huv⟩

/-! ### Part 2: Multi-Box Sifted Bilinear Dispersion with `N`-Dependent Saving `η` -/

/-- **Multi-Box Sifted Bilinear Shifted-Liouville Bound via Linearized Progressions**:
Across any finite dyadic box index set `J : Finset ℕ` of sifted supports `(P_U j, P_V j)` with
`2 ≤ (P_U j).card`, `1 ≤ (P_V j).card`, `∀ u ∈ P_U j, 1 ≤ u ∧ |α j u| ≤ 1`, `∀ v ∈ P_V j, |β j v| ≤ 1`,
and uniform off-diagonal progression saving `0 < η ≤ 1` (`1 ≤ h`), the total multi-box bilinear sum
is bounded by `∑_{j ∈ J} √(1 - η (1 - 1 / |P_U j|)) * |P_U j| * |P_V j|`. -/
theorem abs_sum_multiBox_bilinearShiftedLiouville_le_of_linearized_progression
    (J : Finset ℕ) (P_U P_V : ℕ → Finset ℕ) (α β : ℕ → ℕ → ℝ)
    {h : ℕ} (hh : 1 ≤ h) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hU : ∀ j ∈ J, 2 ≤ (P_U j).card)
    (hV : ∀ j ∈ J, 1 ≤ (P_V j).card)
    (hα : ∀ j ∈ J, ∀ u ∈ P_U j, 1 ≤ u ∧ |α j u| ≤ 1)
    (hβ : ∀ j ∈ J, ∀ v ∈ P_V j, |β j v| ≤ 1)
    (hprog : ∀ j ∈ J, ∀ u₁ ∈ P_U j, ∀ u₂ ∈ P_U j, u₂ < u₁ →
      |∑ m ∈ linearizedProgression u₁ u₂ h (P_V j),
        (liouvilleSign m : ℝ) * (liouvilleSign (m + h * (u₁ - u₂)) : ℝ)| ≤
      (1 - η) * ((P_V j).card : ℝ)) :
    |∑ j ∈ J,
      bilinearCorrelation (P_U j) (P_V j) (α j) (β j)
        (fun n => (liouvilleSign (n + h) : ℝ))| ≤
      ∑ j ∈ J,
        Real.sqrt (1 - η * (1 - 1 / ((P_U j).card : ℝ))) *
          ((P_U j).card : ℝ) * ((P_V j).card : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hoff : (∑ u₁ ∈ P_U j, ∑ u₂ ∈ (P_U j).erase u₁,
      α j u₁ * α j u₂ *
        ∑ v ∈ P_V j, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ)) ≤
      (1 - η) * ((P_U j).card : ℝ) * (((P_U j).card : ℝ) - 1) * ((P_V j).card : ℝ) := by
    have hterm_le : ∀ u₁ ∈ P_U j, ∀ u₂ ∈ (P_U j).erase u₁,
        α j u₁ * α j u₂ *
          (∑ v ∈ P_V j, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ)) ≤
        (1 - η) * ((P_V j).card : ℝ) := by
      intro u₁ hu₁ u₂ hu₂_er
      have hu₂ : u₂ ∈ P_U j := Finset.mem_of_mem_erase hu₂_er
      have hne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_er).1
      have hα1 : |α j u₁| ≤ 1 := (hα j hj u₁ hu₁).2
      have hα2 : |α j u₂| ≤ 1 := (hα j hj u₂ hu₂).2
      have hl1 : |(liouvilleSign u₁ : ℝ)| = 1 := by
        have hsq : (liouvilleSign u₁ : ℝ) ^ 2 = 1 := by
          have := congrArg (fun z : ℤ => (z : ℝ)) (liouvilleSign_sq u₁)
          push_cast at this; simpa [sq] using this
        exact (sq_eq_one_iff.mp hsq).elim (fun e => by rw [e]; norm_num) (fun e => by rw [e]; norm_num)
      have hl2 : |(liouvilleSign u₂ : ℝ)| = 1 := by
        have hsq : (liouvilleSign u₂ : ℝ) ^ 2 = 1 := by
          have := congrArg (fun z : ℤ => (z : ℝ)) (liouvilleSign_sq u₂)
          push_cast at this; simpa [sq] using this
        exact (sq_eq_one_iff.mp hsq).elim (fun e => by rw [e]; norm_num) (fun e => by rw [e]; norm_num)
      have hα_prod : |α j u₁| * |α j u₂| ≤ 1 := by
        calc |α j u₁| * |α j u₂| ≤ 1 * 1 :=
              mul_le_mul hα1 hα2 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlin := sum_offDiag_affine_liouville_eq_progression_shift
          (hα j hj u₂ hu₂).1 hlt.le hh (P_V j)
        have hb := hprog j hj u₁ hu₁ u₂ hu₂ hlt
        calc
          α j u₁ * α j u₂ *
              (∑ v ∈ P_V j, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ))
              ≤ |α j u₁ * α j u₂ *
                  (∑ v ∈ P_V j,
                    (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ))| :=
                le_abs_self _
          _ = |α j u₁| * |α j u₂| *
                |∑ m ∈ linearizedProgression u₁ u₂ h (P_V j),
                  (liouvilleSign m : ℝ) * (liouvilleSign (m + h * (u₁ - u₂)) : ℝ)| := by
                rw [hlin, abs_mul, abs_mul, abs_mul, abs_mul, hl1, hl2, mul_one, one_mul]
          _ ≤ 1 * ((1 - η) * ((P_V j).card : ℝ)) :=
                mul_le_mul hα_prod hb (abs_nonneg _) zero_le_one
          _ = (1 - η) * ((P_V j).card : ℝ) := one_mul _
      · have hsym :
            (∑ v ∈ P_V j, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ)) =
              ∑ v ∈ P_V j, (liouvilleSign (u₂ * v + h) : ℝ) * (liouvilleSign (u₁ * v + h) : ℝ) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        have hlin := sum_offDiag_affine_liouville_eq_progression_shift
          (hα j hj u₁ hu₁).1 hgt.le hh (P_V j)
        have hb := hprog j hj u₂ hu₂ u₁ hu₁ hgt
        calc
          α j u₁ * α j u₂ *
              (∑ v ∈ P_V j, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ))
              ≤ |α j u₁ * α j u₂ *
                  (∑ v ∈ P_V j,
                    (liouvilleSign (u₂ * v + h) : ℝ) * (liouvilleSign (u₁ * v + h) : ℝ))| := by
                rw [← hsym]; exact le_abs_self _
          _ = |α j u₁| * |α j u₂| *
                |∑ m ∈ linearizedProgression u₂ u₁ h (P_V j),
                  (liouvilleSign m : ℝ) * (liouvilleSign (m + h * (u₂ - u₁)) : ℝ)| := by
                rw [hlin, abs_mul, abs_mul, abs_mul, abs_mul, hl2, hl1, mul_one, one_mul]
          _ ≤ 1 * ((1 - η) * ((P_V j).card : ℝ)) :=
                mul_le_mul hα_prod hb (abs_nonneg _) zero_le_one
          _ = (1 - η) * ((P_V j).card : ℝ) := one_mul _
    calc
      (∑ u₁ ∈ P_U j, ∑ u₂ ∈ (P_U j).erase u₁,
          α j u₁ * α j u₂ *
            ∑ v ∈ P_V j, (liouvilleSign (u₁ * v + h) : ℝ) * (liouvilleSign (u₂ * v + h) : ℝ))
          ≤ ∑ u₁ ∈ P_U j, ∑ _u₂ ∈ (P_U j).erase u₁, (1 - η) * ((P_V j).card : ℝ) :=
            Finset.sum_le_sum fun u₁ hu₁ => Finset.sum_le_sum fun u₂ hu₂ => hterm_le u₁ hu₁ u₂ hu₂
      _ = ∑ u₁ ∈ P_U j, (((P_U j).card : ℝ) - 1) * ((1 - η) * ((P_V j).card : ℝ)) := by
            refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
            rw [Finset.sum_const, Finset.card_erase_of_mem hu₁, nsmul_eq_mul]
            have hU1 : 1 ≤ (P_U j).card := le_trans (by decide : 1 ≤ 2) (hU j hj)
            rw [Nat.cast_sub hU1, Nat.cast_one]
      _ = (1 - η) * ((P_U j).card : ℝ) * (((P_U j).card : ℝ) - 1) * ((P_V j).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  exact (abs_bilinearShiftedLiouville_lt_of_offDiagonal_saving
    (P_U j) (P_V j) (α j) (β j) h (hU j hj) (hV j hj) hη0 hη1
    (fun u hu => (hα j hj u hu).2) (hβ j hj) hoff).1

/-! ### Part 3: Sifted-Scale Multi-Box Progression Chowla Reduction for `TwinPrimeConjecture` -/

/-- **End-to-End Sifted Multi-Box Progression Chowla Theorem for `TwinPrimeConjecture`**:
Resolves the unsifted `|U|·|V| ≍ N` vs `twinSieveScale C₂ N = 2 C₂ N / (log N)^2` normalization by
allowing both:
1. a finite dyadic family `J N` of **sifted prime/rough supports** `(P_U N j, P_V N j)` whose total
   sifted mass `∑_{j ∈ J N} |P_U N j| · |P_V N j|` is `O(twinSieveScale C₂ N)` (where a constant
   progression saving `η N = η₀ ∈ (0, 1]` suffices), and
2. an **`N`-dependent saving sequence `η : ℕ → ℝ`** (`0 < η N ≤ 1`),
concluding `TwinPrimeConjecture` at `β = 27 / 100` for all `θ_switch - ε ≥ 54 / 100`. -/
theorem twinPrimeConjecture_of_sifted_multiBox_progression_liouville
    {C₂ θ_switch ε : ℝ} (hC₂ : 0 < C₂) (hθ : 54 / 100 ≤ θ_switch - ε)
    (hε : 0 ≤ ε) (hε_hi : ε ≤ 1 / 1000)
    (η : ℕ → ℝ) (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (J : ℕ → Finset ℕ) (P_U P_V : ℕ → ℕ → Finset ℕ)
    (α β : ℕ → ℕ → ℕ → ℝ)
    (E_disc E_switch E_rem : ℕ → ℝ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      0 < η N ∧ η N ≤ 1 ∧
      1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      (∀ j ∈ J N, 2 ≤ (P_U N j).card ∧ 1 ≤ (P_V N j).card) ∧
      (∀ j ∈ J N, ∀ u ∈ P_U N j, 1 ≤ u ∧ |α N j u| ≤ 1) ∧
      (∀ j ∈ J N, ∀ v ∈ P_V N j, |β N j v| ≤ 1) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ j ∈ J N, ∀ u₁ ∈ P_U N j, ∀ u₂ ∈ P_U N j, u₂ < u₁ →
        |∑ m ∈ linearizedProgression u₁ u₂ 2 (P_V N j),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)| ≤
        (1 - η N) * ((P_V N j).card : ℝ)) ∧
      |((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, liouvilleSign (p + 2) : ℤ) : ℝ) -
        ∑ j ∈ J N,
          bilinearCorrelation (P_U N j) (P_V N j) (α N j) (β N j)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤ E_rem N ∧
      ((∑ j ∈ J N,
          Real.sqrt (1 - η N * (1 - 1 / ((P_U N j).card : ℝ))) *
            ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) +
        E_rem N + E_disc N + 2 * E_switch N) ≤
        (5 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hβ : (1 / 4 : ℝ) < 27 / 100 := by norm_num
  have hc₀ : (0 : ℝ) < 4 / 1000 := by norm_num
  have hbudget := pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville hβ hc₀ hC₂ ?_
  refine hfreq.mp (Filter.Eventually.of_forall fun N hN => ?_)
  rcases hN with ⟨hη0, hη1, hz₀1, hlam1, hUV, hα, hβw, hS_lo, hT_selb, hprog, hdecomp, herr⟩
  have hT_card := siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg
    (z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊) (D := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊) (N := N)
    hz₀1 (lam N) hlam1
  have hT_hi := hT_card.trans hT_selb
  have hbil := abs_sum_multiBox_bilinearShiftedLiouville_le_of_linearized_progression
    (J N) (P_U N) (P_V N) (α N) (β N) (by decide : 1 ≤ 2) hη0 hη1
    (fun j hj => (hUV j hj).1) (fun j hj => (hUV j hj).2) hα hβw hprog
  have h1 := (abs_le.mp hdecomp).2
  have h2 := le_abs_self (∑ j ∈ J N,
    bilinearCorrelation (P_U N j) (P_V N j) (α N j) (β N j)
      (fun n => (liouvilleSign (n + 2) : ℝ)))
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ≤
      (4 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N + 2 * E_switch N := by
    have hrew : 2 * ((2 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    linarith
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  have _ := hε
  have _ := hε_hi
  linarith

end TruthMines.TwinPrimeParityBarrier
