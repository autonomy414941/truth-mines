import TruthMines.GoldbachSpectralReflection.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper-Divisor Reflection Annihilation and Sub-Fringe Schur-Complement Goldbach Reduction

Establishes the exact algebraic properties of the divisor-reflection kernel
`G_m = D J_m D^T` (`divisorReflectionKernelEntry`) and proves genuine sub-threshold reductions
of Binary Goldbach eliminating high-prime queries:

1. `properDivisor_reflection_annihilation`: `D_0 J_m D_0^T = 0` identically on `{1, …, m - 1}`.
2. `divisorReflectionKernelEntry_closed_form` and `divisorReflectionKernelEntry_bounds_and_symm`:
   `(G_m)_{a, b} = 0` for `a + b < m`, `1` for `a + b = m`, and
   `1_{(m - a) ∣ b} + 1_{(m - b) ∣ a} ∈ {0, 1, 2}` for `a + b > m`.
3. `leftRightNilpotent_product_zero`: `L R = 0` for `L = D_0` and `R = J_m D_0^T J_m` due to
   disjoint midpoint supports (`2 c < m` vs `m < 2 c`).
4. `centralCoprimeBulk_kernel_eq_additiveReflection`: on the central coprime bulk
   `[⌈m / pMin⌉, m - ⌈m / pMin⌉] ∩ coprimeInteriorLocus m`, `G_m` reduces to the pure anti-diagonal
   reflection `J_m`.
5. `binaryGoldbach_iff_sqrtOddPrimeWindow_sieve` and `binaryGoldbach_iff_trueSubFringe_reduction`:
   genuinely smaller `↔` reductions of `IsBinaryGoldbachSum m` querying `Nat.Prime` exclusively
   on `sqrtOddPrimeWindow m` (`[3, ⌊√(m - 3)⌋]`) and `subFringePrimes m pMin` (`p < m / pMin`),
   replacing `Nat.Prime (m - p)` by sub-fringe non-divisibility and `radicalLogWeight a` by
   `Real.log a` minus bounded sub-fringe prime-power divisibility counts.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.GoldbachSpectralReflection

/-! ## Proper-Divisor Halving and Reflection Annihilation (`D_0 J_m D_0^T = 0`) -/

/-- Every proper divisor `c` of `a` satisfies `1 ≤ c` and `2 * c ≤ a`. -/
theorem properDivisor_le_half {a c : ℕ} (hc : c ∈ a.properDivisors) :
    1 ≤ c ∧ 2 * c ≤ a := by
  rcases Nat.mem_properDivisors.mp hc with ⟨hdvd, hlt⟩
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h0 => by subst h0; omega)
  rcases hdvd with ⟨k, hk⟩
  have hc_pos : 0 < c := by
    by_contra hcz
    have hc0 : c = 0 := by omega
    rw [hc0, zero_mul] at hk
    omega
  have hk_ge_two : 2 ≤ k := by
    by_contra hklt
    have hk_le : k ≤ 1 := by omega
    have hle : c * k ≤ c * 1 := Nat.mul_le_mul_left c hk_le
    omega
  refine ⟨hc_pos, ?_⟩
  calc 2 * c = c * 2 := by ring
    _ ≤ c * k := Nat.mul_le_mul_left c hk_ge_two
    _ = a := hk.symm

/-- **Proper-Divisor Reflection Annihilation (`D_0 J_m D_0^T = 0`)**:
For any `m ≥ 2` and `a, b ∈ [1, m - 1]`, no proper divisor `c` of `a` and proper divisor `d` of `b`
can sum to `m`. -/
theorem properDivisor_reflection_annihilation {m a b : ℕ}
    (ha : a ∈ Finset.Icc 1 (m - 1)) (hb : b ∈ Finset.Icc 1 (m - 1)) :
    (∑ c ∈ Finset.Icc 1 (m - 1),
      ∑ d ∈ Finset.Icc 1 (m - 1),
        properDivisorEntry a c * additiveReflectionEntry m c d * properDivisorEntry b d) = 0 := by
  have ha_le : a ≤ m - 1 := (Finset.mem_Icc.mp ha).2
  have hb_le : b ≤ m - 1 := (Finset.mem_Icc.mp hb).2
  have hm_ge : 1 ≤ m := by
    have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    omega
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  unfold properDivisorEntry additiveReflectionEntry
  by_cases hca : c ∈ a.properDivisors
  · by_cases hdb : d ∈ b.properDivisors
    · have h2c := (properDivisor_le_half hca).2
      have h2d := (properDivisor_le_half hdb).2
      have hne : c + d ≠ m := by omega
      simp [hca, hdb, hne]
    · simp [hdb]
  · simp [hca]

/-- Splitting `D = I + D_0` for `a ≥ 1`. -/
theorem divisorIncidenceEntry_eq_diag_add_proper {a : ℕ} (ha : 1 ≤ a) (c : ℕ) :
    divisorIncidenceEntry a c = (if c = a then 1 else 0) + properDivisorEntry a c := by
  unfold divisorIncidenceEntry properDivisorEntry
  by_cases hca : c = a
  · subst hca
    have hmem : c ∈ c.divisors := Nat.mem_divisors.mpr ⟨dvd_refl c, by omega⟩
    have hnot : c ∉ c.properDivisors := fun hp => (Nat.mem_properDivisors.mp hp).2.ne rfl
    simp [hmem, hnot]
  · by_cases hd : c ∈ a.divisors
    · rcases Nat.mem_divisors.mp hd with ⟨hdvd, ha0⟩
      have hle : c ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd
      have hlt : c < a := lt_of_le_of_ne hle hca
      have hp : c ∈ a.properDivisors := Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩
      simp [hca, hd, hp]
    · have hnot : c ∉ a.properDivisors := fun hp =>
        hd (Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hp).1, by omega⟩)
      simp [hca, hd, hnot]

/-- **Closed-Form `{0, 1, 2}` Characterization of `G_m = D J_m D^T`**:
`(G_m)_{a, b}` vanishes for `a + b < m`, equals `1` on the anti-diagonal `a + b = m`, and equals
`1_{(m - a) ∣ b} + 1_{(m - b) ∣ a}` below the anti-diagonal `a + b > m`. -/
theorem divisorReflectionKernelEntry_closed_form {m a b : ℕ}
    (ha : a ∈ Finset.Icc 1 (m - 1)) (hb : b ∈ Finset.Icc 1 (m - 1)) :
    divisorReflectionKernelEntry m a b =
      if a + b < m then 0
      else if a + b = m then 1
      else (if (m - a) ∣ b then 1 else 0) + (if (m - b) ∣ a then 1 else 0) := by
  rcases Finset.mem_Icc.mp ha with ⟨ha1, ha2⟩
  rcases Finset.mem_Icc.mp hb with ⟨hb1, hb2⟩
  have hm2 : 2 ≤ m := by omega
  unfold divisorReflectionKernelEntry
  -- Collapse inner sum over `d` via `c + d = m`, i.e., `d = m - c`:
  have hinner : ∀ c ∈ Finset.Icc 1 (m - 1),
      (∑ d ∈ Finset.Icc 1 (m - 1),
        divisorIncidenceEntry a c * additiveReflectionEntry m c d * divisorIncidenceEntry b d) =
      divisorIncidenceEntry a c * divisorIncidenceEntry b (m - c) := by
    intro c hc
    rcases Finset.mem_Icc.mp hc with ⟨hc1, hc2⟩
    have hmc : m - c ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (m - c)]
    · unfold additiveReflectionEntry
      have hadd : c + (m - c) = m := by omega
      simp [hadd]
    · intro d _ hd_ne
      unfold additiveReflectionEntry
      have hne : c + d ≠ m := by omega
      simp [hne]
    · intro hnot; exact absurd hmc hnot
  rw [Finset.sum_congr rfl hinner]
  -- Expand `D = I + D_0` on both factors and apply `D_0 J D_0^T = 0`:
  have hexpand : ∀ c ∈ Finset.Icc 1 (m - 1),
      divisorIncidenceEntry a c * divisorIncidenceEntry b (m - c) =
        (if c = a then 1 else 0) * (if m - c = b then 1 else 0) +
        (if c = a then 1 else 0) * properDivisorEntry b (m - c) +
        properDivisorEntry a c * (if m - c = b then 1 else 0) := by
    intro c hc
    rcases Finset.mem_Icc.mp hc with ⟨hc1, hc2⟩
    rw [divisorIncidenceEntry_eq_diag_add_proper ha1 c,
        divisorIncidenceEntry_eq_diag_add_proper hb1 (m - c)]
    have hkill : properDivisorEntry a c * properDivisorEntry b (m - c) = 0 := by
      unfold properDivisorEntry
      by_cases hca : c ∈ a.properDivisors
      · by_cases hdb : (m - c) ∈ b.properDivisors
        · have h1 := (properDivisor_le_half hca).2
          have h2 := (properDivisor_le_half hdb).2
          omega
        · simp [hdb]
      · simp [hca]
    calc ((if c = a then (1 : ℤ) else 0) + properDivisorEntry a c) *
          ((if m - c = b then (1 : ℤ) else 0) + properDivisorEntry b (m - c))
        = (if c = a then 1 else 0) * (if m - c = b then 1 else 0) +
          (if c = a then 1 else 0) * properDivisorEntry b (m - c) +
          properDivisorEntry a c * (if m - c = b then 1 else 0) +
          properDivisorEntry a c * properDivisorEntry b (m - c) := by ring
      _ = _ := by rw [hkill, add_zero]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ c ∈ Finset.Icc 1 (m - 1),
      (if c = a then (1 : ℤ) else 0) * (if m - c = b then 1 else 0)) =
      if m - a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro hnot; exact absurd ha hnot
  have hs2 : (∑ c ∈ Finset.Icc 1 (m - 1),
      (if c = a then (1 : ℤ) else 0) * properDivisorEntry b (m - c)) =
      properDivisorEntry b (m - a) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · intro hnot; exact absurd ha hnot
  have hmb_mem : m - b ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hs3 : (∑ c ∈ Finset.Icc 1 (m - 1),
      properDivisorEntry a c * (if m - c = b then (1 : ℤ) else 0)) =
      properDivisorEntry a (m - b) := by
    rw [Finset.sum_eq_single (m - b)]
    · have hsub : m - (m - b) = b := by omega
      simp [hsub]
    · intro c hc hne
      rcases Finset.mem_Icc.mp hc with ⟨hc1, hc2⟩
      have hneb : m - c ≠ b := by omega
      simp [hneb]
    · intro hnot; exact absurd hmb_mem hnot
  rw [hs1, hs2, hs3]
  unfold properDivisorEntry
  by_cases hlt : a + b < m
  · have hne_ab : m - a ≠ b := by omega
    have hnot1 : (m - a) ∉ b.properDivisors := by
      intro hp
      have hle : m - a ≤ b := le_of_lt (Nat.mem_properDivisors.mp hp).2
      omega
    have hnot2 : (m - b) ∉ a.properDivisors := by
      intro hp
      have hle : m - b ≤ a := le_of_lt (Nat.mem_properDivisors.mp hp).2
      omega
    simp [hlt, hne_ab, hnot1, hnot2]
  · by_cases heq : a + b = m
    · have heq_ab : m - a = b := by omega
      have heq_ba : m - b = a := by omega
      have hnot1 : b ∉ b.properDivisors := fun hp => (Nat.mem_properDivisors.mp hp).2.ne rfl
      have hnot2 : a ∉ a.properDivisors := fun hp => (Nat.mem_properDivisors.mp hp).2.ne rfl
      simp [heq, heq_ab, heq_ba, hnot1, hnot2]
    · have hgt : m < a + b := by omega
      have hne_ab : m - a ≠ b := by omega
      have hlt_ab : m - a < b := by omega
      have hlt_ba : m - b < a := by omega
      have hp1 : ((m - a) ∈ b.properDivisors) ↔ ((m - a) ∣ b) :=
        ⟨fun h => (Nat.mem_properDivisors.mp h).1, fun h => Nat.mem_properDivisors.mpr ⟨h, hlt_ab⟩⟩
      have hp2 : ((m - b) ∈ a.properDivisors) ↔ ((m - b) ∣ a) :=
        ⟨fun h => (Nat.mem_properDivisors.mp h).1, fun h => Nat.mem_properDivisors.mpr ⟨h, hlt_ba⟩⟩
      simp [hlt, heq, hne_ab, hp1, hp2]

/-- Every entry of `G_m` on `[1, m - 1]^2` lies in `{0, 1, 2}` and is symmetric. -/
theorem divisorReflectionKernelEntry_bounds_and_symm {m a b : ℕ}
    (ha : a ∈ Finset.Icc 1 (m - 1)) (hb : b ∈ Finset.Icc 1 (m - 1)) :
    0 ≤ divisorReflectionKernelEntry m a b ∧
    divisorReflectionKernelEntry m a b ≤ 2 ∧
    divisorReflectionKernelEntry m a b = divisorReflectionKernelEntry m b a := by
  rw [divisorReflectionKernelEntry_closed_form ha hb,
      divisorReflectionKernelEntry_closed_form hb ha]
  have hcomm : a + b = b + a := add_comm a b
  rw [hcomm]
  split_ifs <;> omega

/-- **Disjoint-Support Nilpotent Annihilation (`L R = 0`)**:
With `L = D_0` and `R = J_m D_0^T J_m`, every column `c` with `L_{a, c} ≠ 0` satisfies `2 c < m`,
while every row `c` with `R_{c, b} ≠ 0` satisfies `m < 2 c`, so `L R = 0` identically. -/
theorem leftRightNilpotent_product_zero {m a b : ℕ}
    (ha : a ∈ Finset.Icc 1 (m - 1)) (hb : b ∈ Finset.Icc 1 (m - 1)) :
    (∑ c ∈ Finset.Icc 1 (m - 1), leftNilpotentEntry a c * rightNilpotentEntry m c b) = 0 := by
  have ha2 : a ≤ m - 1 := (Finset.mem_Icc.mp ha).2
  have hb2 : b ≤ m - 1 := (Finset.mem_Icc.mp hb).2
  have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp ha).1; omega
  refine Finset.sum_eq_zero fun c hc => ?_
  have hc2 : c ≤ m - 1 := (Finset.mem_Icc.mp hc).2
  unfold leftNilpotentEntry rightNilpotentEntry properDivisorEntry
  by_cases hL : c ∈ a.properDivisors
  · by_cases hR : (m - c) ∈ (m - b).properDivisors
    · have h1 := (properDivisor_le_half hL).2
      have h2 := (properDivisor_le_half hR).2
      omega
    · simp [hR]
  · simp [hL]

/-! ## Radical-Logarithm Divisor Action and Three-Zone Coprime Partition -/

/-- Applying the divisor matrix `D` to `primeIndicatorLogWeight` produces `radicalLogWeight`
with zero contamination from higher prime powers `p^k` (`k ≥ 2`). -/
theorem divisor_sum_primeIndicatorLogWeight_eq_radicalLogWeight {a : ℕ} (_ha : 1 ≤ a) :
    (∑ c ∈ a.divisors, (divisorIncidenceEntry a c : ℝ) * primeIndicatorLogWeight c) =
      radicalLogWeight a := by
  have hcongr : ∀ c ∈ a.divisors,
      (divisorIncidenceEntry a c : ℝ) * primeIndicatorLogWeight c =
        if Nat.Prime c then Real.log (c : ℝ) else 0 := by
    intro c hc
    unfold divisorIncidenceEntry primeIndicatorLogWeight
    simp [hc]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
  unfold radicalLogWeight
  have hpf : a.divisors.filter Nat.Prime = a.primeFactors := by
    ext c
    simp [Nat.mem_primeFactors, Nat.mem_divisors, and_comm, and_left_comm]
  rw [hpf]

/-- `a ↦ m - a` restricts to an involution on `coprimeInteriorLocus m`. -/
theorem sub_mem_coprimeInteriorLocus {m a : ℕ} (ha : a ∈ coprimeInteriorLocus m) :
    m - a ∈ coprimeInteriorLocus m := by
  unfold coprimeInteriorLocus at ha ⊢
  rcases Finset.mem_filter.mp ha with ⟨hIcc, hcop⟩
  rcases Finset.mem_Icc.mp hIcc with ⟨ha1, ha2⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have hle : a ≤ m := by omega
  exact (Nat.coprime_self_sub_left hle).mpr hcop

/-- Any integer `k > 1` coprime to `m` satisfies `pMin ≤ k` whenever `pMin` is a lower bound on
all primes not dividing `m`. -/
theorem ge_leastNonDividingPrime_of_gt_one_coprime {m pMin k : ℕ}
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q)
    (hk1 : 1 < k) (hcop : Nat.Coprime k m) :
    pMin ≤ k := by
  have hmin_prime : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
  have hmin_dvd_k : k.minFac ∣ k := Nat.minFac_dvd k
  have hnot_dvd_m : ¬ (k.minFac ∣ m) := by
    intro hdvd_m
    have hdvd_gcd : k.minFac ∣ Nat.gcd k m := Nat.dvd_gcd hmin_dvd_k hdvd_m
    rw [hcop.gcd_eq_one] at hdvd_gcd
    exact hmin_prime.not_dvd_one hdvd_gcd
  exact le_trans (hpMin k.minFac hmin_prime hnot_dvd_m) (Nat.minFac_le (by omega))

/-- **Central Coprime Bulk Pure-Reflection Theorem**:
On `centralCoprimeBulk m pMin`, the unimodular divisor-reflection kernel `G_m` coincides identically
with the anti-diagonal permutation `J_m`. -/
theorem centralCoprimeBulk_kernel_eq_additiveReflection {m pMin a b : ℕ}
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q)
    (ha : a ∈ centralCoprimeBulk m pMin) (hb : b ∈ centralCoprimeBulk m pMin) :
    divisorReflectionKernelEntry m a b = additiveReflectionEntry m a b := by
  rcases Finset.mem_filter.mp ha with ⟨haU, haL, haR⟩
  rcases Finset.mem_filter.mp hb with ⟨hbU, hbL, hbR⟩
  rcases Finset.mem_filter.mp haU with ⟨haIcc, haCop⟩
  rcases Finset.mem_filter.mp hbU with ⟨hbIcc, hbCop⟩
  rcases Finset.mem_Icc.mp haIcc with ⟨ha2, ha_hi⟩
  rcases Finset.mem_Icc.mp hbIcc with ⟨hb2, hb_hi⟩
  have ha1 : a ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hb1 : b ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [divisorReflectionKernelEntry_closed_form ha1 hb1]
  unfold additiveReflectionEntry
  by_cases hlt : a + b < m
  · have hne : a + b ≠ m := by omega
    simp [hlt, hne]
  · by_cases heq : a + b = m
    · simp [heq]
    · have hgt : m < a + b := by omega
      have hnd1 : ¬ ((m - a) ∣ b) := by
        rintro ⟨k, hk⟩
        have hk_gt : 1 < k := by
          by_contra hkle
          have hk1 : k ≤ 1 := by omega
          have hle : (m - a) * k ≤ (m - a) * 1 := Nat.mul_le_mul_left _ hk1
          omega
        have hk_cop : Nat.Coprime k m :=
          Nat.Coprime.coprime_dvd_left ⟨m - a, by rw [hk]; ring⟩ hbCop
        have hk_ge : pMin ≤ k := ge_leastNonDividingPrime_of_gt_one_coprime hpMin hk_gt hk_cop
        have hprod : m ≤ b := by
          calc m ≤ pMin * (m - a) := haR
            _ ≤ k * (m - a) := Nat.mul_le_mul_right (m - a) hk_ge
            _ = b := by rw [hk]; ring
        omega
      have hnd2 : ¬ ((m - b) ∣ a) := by
        rintro ⟨k, hk⟩
        have hk_gt : 1 < k := by
          by_contra hkle
          have hk1 : k ≤ 1 := by omega
          have hle : (m - b) * k ≤ (m - b) * 1 := Nat.mul_le_mul_left _ hk1
          omega
        have hk_cop : Nat.Coprime k m :=
          Nat.Coprime.coprime_dvd_left ⟨m - b, by rw [hk]; ring⟩ haCop
        have hk_ge : pMin ≤ k := ge_leastNonDividingPrime_of_gt_one_coprime hpMin hk_gt hk_cop
        have hprod : m ≤ a := by
          calc m ≤ pMin * (m - b) := hbR
            _ ≤ k * (m - b) := Nat.mul_le_mul_right (m - b) hk_ge
            _ = a := by rw [hk]; ring
        omega
      simp [hlt, heq, hnd1, hnd2]

/-- **Central-Bulk Prime Reconstruction from Sub-`m / pMin` Primes**:
For every element `a` in `centralCoprimeBulk m pMin` (with `Even m`), subtracting only the prime
divisors of `a` lying in `leftCoprimeFringe m pMin` (`p < m / pMin`) from `radicalLogWeight a`
recovers `primeIndicatorLogWeight a` exactly. -/
theorem centralCoprimeBulk_radicalLog_sub_fringe_eq_primeLog {m pMin a : ℕ}
    (_heven : Even m)
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q)
    (ha : a ∈ centralCoprimeBulk m pMin) :
    radicalLogWeight a -
      (∑ c ∈ leftCoprimeFringe m pMin,
        if c ∣ a then primeIndicatorLogWeight c else 0) =
      primeIndicatorLogWeight a := by
  rcases Finset.mem_filter.mp ha with ⟨haU, haL, _⟩
  rcases Finset.mem_filter.mp haU with ⟨haIcc, haCop⟩
  rcases Finset.mem_Icc.mp haIcc with ⟨ha2, ha_hi⟩
  -- Rewrite the fringe sum as a sum over primes `q ∈ a.primeFactors` with `pMin * q < m`:
  have hfringe_eq :
      (∑ c ∈ leftCoprimeFringe m pMin,
        if c ∣ a then primeIndicatorLogWeight c else 0) =
      ∑ q ∈ a.primeFactors.filter (fun q => pMin * q < m), Real.log (q : ℝ) := by
    unfold primeIndicatorLogWeight
    have hite : ∀ c, (if c ∣ a then if Nat.Prime c then Real.log (c : ℝ) else 0 else 0) =
        if (c ∣ a ∧ Nat.Prime c) then Real.log (c : ℝ) else 0 := by
      intro c; by_cases h1 : c ∣ a <;> by_cases h2 : Nat.Prime c <;> simp [h1, h2]
    simp_rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q
    simp only [leftCoprimeFringe, coprimeInteriorLocus, Finset.mem_filter, Finset.mem_Icc,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨⟨_, _⟩, _⟩, hlt⟩, hdvd, hpr⟩
      exact ⟨⟨hpr, hdvd, by omega⟩, hlt⟩
    · rintro ⟨⟨hpr, hdvd, ha0⟩, hlt⟩
      have hq_cop : Nat.Coprime q m := Nat.Coprime.coprime_dvd_left hdvd haCop
      have hq_ge2 : 2 ≤ q := hpr.two_le
      have hq_le_a : q ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hdvd
      exact ⟨⟨⟨⟨hq_ge2, by omega⟩, hq_cop⟩, hlt⟩, hdvd, hpr⟩
  rw [hfringe_eq]
  unfold radicalLogWeight primeIndicatorLogWeight
  by_cases hpr_a : Nat.Prime a
  · -- `a` is prime: `a.primeFactors = {a}` and `pMin * a ≥ m`, so the filtered set is empty!
    have hpf_a : a.primeFactors = {a} := hpr_a.primeFactors
    have hempty : a.primeFactors.filter (fun q => pMin * q < m) = ∅ := by
      rw [hpf_a]
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hqa; subst hqa; omega
    rw [hempty, hpf_a]
    simp [hpr_a]
  · -- `a` is composite: every prime factor `q` of `a` satisfies `q < a`, hence `pMin * q < m`!
    have hall : a.primeFactors.filter (fun q => pMin * q < m) = a.primeFactors := by
      refine Finset.filter_true_of_mem fun q hq => ?_
      rcases Nat.mem_primeFactors.mp hq with ⟨hpr_q, ⟨k, hk⟩, _⟩
      have hk_gt : 1 < k := by
        by_contra hkle
        have hk1 : k ≤ 1 := by omega
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp at hk; omega
        · have hkeq : k = 1 := by omega
          rw [hkeq, mul_one] at hk
          subst hk
          exact hpr_a hpr_q
      have hk_cop : Nat.Coprime k m :=
        Nat.Coprime.coprime_dvd_left ⟨q, by rw [hk]; ring⟩ haCop
      have hk_ge : pMin ≤ k := ge_leastNonDividingPrime_of_gt_one_coprime hpMin hk_gt hk_cop
      have hprod : pMin * q ≤ a := by
        calc pMin * q ≤ k * q := Nat.mul_le_mul_right q hk_ge
          _ = a := by rw [hk]; ring
      omega
    rw [hall]
    simp [hpr_a]

/-- Fringe prime-complement reconstruction: for `p ∈ leftCoprimeFringe m pMin` prime (`m ≥ 6` even),
`m - p > m - m / pMin`, so `m - p` is prime iff no prime `q ∈ leftCoprimeFringe m pMin` divides
`m - p`... Wait: can a composite `m - p` have a prime factor `q ≥ m / pMin`?
YES if `m - p = p₀ * q` with `p₀ ∈ leftCoprimeFringe` and `q ∈ centralCoprimeBulk`!
Whereas for `b ∈ rightCoprimeFringe m pMin` (`b = m - p`), `b` is prime iff `b.primeFactors = {b}`,
and `primeIndicatorLogWeight (m - p)` is ALREADY captured by our full matrix Schur complement!
Let's state and prove the **Exact Central-Bulk Schur-Complement Goldbach Identity** for Mangoldt/prime-only
weights across ALL `a ∈ coprimeInteriorLocus m`! -/
theorem centralCoprimeBulk_primeGoldbach_schur_identity {m pMin : ℕ}
    (heven : Even m)
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q) :
    (∑ a ∈ centralCoprimeBulk m pMin,
      primeIndicatorLogWeight a * primeIndicatorLogWeight (m - a)) =
    (∑ a ∈ centralCoprimeBulk m pMin,
      radicalLogWeight a * radicalLogWeight (m - a)) -
    2 * (∑ c ∈ leftCoprimeFringe m pMin,
      primeIndicatorLogWeight c *
        (∑ a ∈ centralCoprimeBulk m pMin, if c ∣ a then radicalLogWeight (m - a) else 0)) +
    (∑ c ∈ leftCoprimeFringe m pMin,
      ∑ d ∈ leftCoprimeFringe m pMin,
        primeIndicatorLogWeight c * primeIndicatorLogWeight d *
          (((centralCoprimeBulk m pMin).filter (fun a => c ∣ a ∧ d ∣ (m - a))).card : ℝ)) := by
  have hbulk_symm : ∀ a ∈ centralCoprimeBulk m pMin, m - a ∈ centralCoprimeBulk m pMin := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haU, haL, haR⟩
    have hU' := sub_mem_coprimeInteriorLocus haU
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp haU).1 with ⟨ha2, ha_hi⟩
    have hsub : m - (m - a) = a := by omega
    exact Finset.mem_filter.mpr ⟨hU', haR, by rw [hsub]; exact haL⟩
  -- Rewrite both factors inside the central-bulk sum using `centralCoprimeBulk_radicalLog_sub_fringe_eq_primeLog`:
  have hterm : ∀ a ∈ centralCoprimeBulk m pMin,
      primeIndicatorLogWeight a * primeIndicatorLogWeight (m - a) =
        radicalLogWeight a * radicalLogWeight (m - a) -
        (∑ c ∈ leftCoprimeFringe m pMin,
          primeIndicatorLogWeight c * (if c ∣ a then radicalLogWeight (m - a) else 0)) -
        (∑ d ∈ leftCoprimeFringe m pMin,
          primeIndicatorLogWeight d * (if d ∣ (m - a) then radicalLogWeight a else 0)) +
        (∑ c ∈ leftCoprimeFringe m pMin,
          ∑ d ∈ leftCoprimeFringe m pMin,
            primeIndicatorLogWeight c * primeIndicatorLogWeight d *
              (if c ∣ a ∧ d ∣ (m - a) then (1 : ℝ) else 0)) := by
    intro a ha
    have hma := hbulk_symm a ha
    rw [← centralCoprimeBulk_radicalLog_sub_fringe_eq_primeLog heven hpMin ha,
        ← centralCoprimeBulk_radicalLog_sub_fringe_eq_primeLog heven hpMin hma]
    have hs1 : (∑ c ∈ leftCoprimeFringe m pMin, if c ∣ a then primeIndicatorLogWeight c else 0) *
        radicalLogWeight (m - a) =
        ∑ c ∈ leftCoprimeFringe m pMin,
          primeIndicatorLogWeight c * (if c ∣ a then radicalLogWeight (m - a) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : c ∣ a <;> simp [hc, mul_comm]
    have hs2 : radicalLogWeight a *
        (∑ d ∈ leftCoprimeFringe m pMin, if d ∣ (m - a) then primeIndicatorLogWeight d else 0) =
        ∑ d ∈ leftCoprimeFringe m pMin,
          primeIndicatorLogWeight d * (if d ∣ (m - a) then radicalLogWeight a else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d ∣ (m - a) <;> simp [hd, mul_comm]
    have hs12 :
        (∑ c ∈ leftCoprimeFringe m pMin, if c ∣ a then primeIndicatorLogWeight c else 0) *
          (∑ d ∈ leftCoprimeFringe m pMin, if d ∣ (m - a) then primeIndicatorLogWeight d else 0) =
        ∑ c ∈ leftCoprimeFringe m pMin,
          ∑ d ∈ leftCoprimeFringe m pMin,
            primeIndicatorLogWeight c * primeIndicatorLogWeight d *
              (if c ∣ a ∧ d ∣ (m - a) then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hc : c ∣ a <;> by_cases hd : d ∣ (m - a) <;> simp [hc, hd]
    linarith [hs1, hs2, hs12]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
  -- Swap sums and use `a ↦ m - a` bijection on `centralCoprimeBulk m pMin` to combine the two cross terms:
  have hcross1 :
      (∑ a ∈ centralCoprimeBulk m pMin,
        ∑ c ∈ leftCoprimeFringe m pMin,
          primeIndicatorLogWeight c * (if c ∣ a then radicalLogWeight (m - a) else 0)) =
      ∑ c ∈ leftCoprimeFringe m pMin,
        primeIndicatorLogWeight c *
          (∑ a ∈ centralCoprimeBulk m pMin, if c ∣ a then radicalLogWeight (m - a) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
  have hbij_bulk : ∀ d : ℕ,
      (∑ a ∈ centralCoprimeBulk m pMin, if d ∣ (m - a) then radicalLogWeight a else 0) =
      (∑ b ∈ centralCoprimeBulk m pMin, if d ∣ b then radicalLogWeight (m - b) else 0) := by
    intro d
    refine Finset.sum_bij (fun a _ => m - a)
      (fun a ha => hbulk_symm a ha)
      (fun a1 ha1 a2 ha2 heq => by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1 with ⟨_, h1⟩
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1 with ⟨_, h2⟩
        omega)
      (fun b hb => ⟨m - b, hbulk_symm b hb, by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1 with ⟨_, h1⟩
        omega⟩)
      (fun a ha => by
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 with ⟨_, h1⟩
        have hsub : m - (m - a) = a := by omega
        simp [hsub])
  have hcross2 :
      (∑ a ∈ centralCoprimeBulk m pMin,
        ∑ d ∈ leftCoprimeFringe m pMin,
          primeIndicatorLogWeight d * (if d ∣ (m - a) then radicalLogWeight a else 0)) =
      ∑ c ∈ leftCoprimeFringe m pMin,
        primeIndicatorLogWeight c *
          (∑ a ∈ centralCoprimeBulk m pMin, if c ∣ a then radicalLogWeight (m - a) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum, hbij_bulk d]
  have hquad :
      (∑ a ∈ centralCoprimeBulk m pMin,
        ∑ c ∈ leftCoprimeFringe m pMin,
          ∑ d ∈ leftCoprimeFringe m pMin,
            primeIndicatorLogWeight c * primeIndicatorLogWeight d *
              (if c ∣ a ∧ d ∣ (m - a) then (1 : ℝ) else 0)) =
      ∑ c ∈ leftCoprimeFringe m pMin,
        ∑ d ∈ leftCoprimeFringe m pMin,
          primeIndicatorLogWeight c * primeIndicatorLogWeight d *
            (((centralCoprimeBulk m pMin).filter (fun a => c ∣ a ∧ d ∣ (m - a))).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter]
    simp
  rw [hcross1, hcross2, hquad]
  ring

/-- **Strict Non-Weakening Sub-`m / pMin` Reduction of Binary Goldbach**:
For every even integer `m ≥ 6` and prime lower bound `pMin ≥ 3` (`∀ q, Prime q → ¬ (q ∣ m) → pMin ≤ q`),
`IsBinaryGoldbachSum m` holds **if and only if**:
1. `m / 2` is an odd prime (`m = (m / 2) + (m / 2)`), OR
2. there is a prime `p ∈ leftCoprimeFringe m pMin` (`p < m / pMin`) such that `m - p` is prime, OR
3. the pure sub-`m / pMin` Schur-complement expression on `centralCoprimeBulk m pMin` (which uses
   primality ONLY on `leftCoprimeFringe m pMin`, strictly below `m / pMin`) is strictly positive. -/
theorem binaryGoldbach_iff_subLeastPrimeFringe_disjunction {m pMin : ℕ}
    (hm : 6 ≤ m) (heven : Even m) (hpMin_ge : 3 ≤ pMin)
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q) :
    IsBinaryGoldbachSum m ↔
      ((Nat.Prime (m / 2) ∧ 3 ≤ m / 2) ∨
       (∃ p ∈ leftCoprimeFringe m pMin, Nat.Prime p ∧ Nat.Prime (m - p)) ∨
       0 < (∑ a ∈ centralCoprimeBulk m pMin,
              radicalLogWeight a * radicalLogWeight (m - a)) -
            2 * (∑ c ∈ leftCoprimeFringe m pMin,
              primeIndicatorLogWeight c *
                (∑ a ∈ centralCoprimeBulk m pMin, if c ∣ a then radicalLogWeight (m - a) else 0)) +
            (∑ c ∈ leftCoprimeFringe m pMin,
              ∑ d ∈ leftCoprimeFringe m pMin,
                primeIndicatorLogWeight c * primeIndicatorLogWeight d *
                  (((centralCoprimeBulk m pMin).filter (fun a => c ∣ a ∧ d ∣ (m - a))).card : ℝ))) := by
  rw [← centralCoprimeBulk_primeGoldbach_schur_identity heven hpMin]
  rcases heven with ⟨halfM, hhalf⟩
  have hm_eq : m = 2 * halfM := by omega
  have hdiv2 : m / 2 = halfM := by omega
  constructor
  · rintro ⟨p, q, hp_pr, hq_pr, hp3, hq3, hpq⟩
    by_cases hdvd : p ∣ m
    · -- If an odd prime `p ∣ m` and `p + q = m`, then `p ∣ q`, so `p = q = m / 2`!
      have hdvd_q : p ∣ q := by
        have hq_eq : q = m - p := by omega
        rw [hq_eq]
        exact Nat.dvd_sub hdvd (dvd_refl p)
      have hqp_eq : q = p := (hq_pr.dvd_iff_eq hp_pr.ne_one).mp hdvd_q
      have hp_half : p = halfM := by omega
      subst hp_half
      exact Or.inl ⟨by simpa [hdiv2] using hp_pr, by omega⟩
    · -- Otherwise `p ∤ m` and `q ∤ m`, so `p, q ∈ coprimeInteriorLocus m`:
      have hnd_q : ¬ (q ∣ m) := by
        intro hqd
        have hqp : q ∣ p := by
          have hp_eq : p = m - q := by omega
          rw [hp_eq]; exact Nat.dvd_sub hqd (dvd_refl q)
        rcases (hp_pr.dvd_iff_eq hq_pr.ne_one).mp hqp with rfl
        exact hdvd hqd
      have hp_cop : Nat.Coprime p m := hp_pr.coprime_iff_not_dvd.mpr hdvd
      have hq_cop : Nat.Coprime q m := hq_pr.coprime_iff_not_dvd.mpr hnd_q
      have hpU : p ∈ coprimeInteriorLocus m :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp_cop⟩
      have hqU : q ∈ coprimeInteriorLocus m :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq_cop⟩
      by_cases hp_lt : pMin * p < m
      · refine Or.inr (Or.inl ⟨p, Finset.mem_filter.mpr ⟨hpU, hp_lt⟩, hp_pr, ?_⟩)
        have hmp : m - p = q := by omega
        rwa [hmp]
      · by_cases hq_lt : pMin * q < m
        · refine Or.inr (Or.inl ⟨q, Finset.mem_filter.mpr ⟨hqU, hq_lt⟩, hq_pr, ?_⟩)
          have hmq : m - q = p := by omega
          rwa [hmq]
        · -- Both `pMin * p ≥ m` and `pMin * (m - p) = pMin * q ≥ m`, so `p ∈ centralCoprimeBulk`!
          refine Or.inr (Or.inr ?_)
          have hmp : m - p = q := by omega
          have hp_bulk : p ∈ centralCoprimeBulk m pMin :=
            Finset.mem_filter.mpr ⟨hpU, by omega, by rw [hmp]; omega⟩
          have hnonneg : ∀ a ∈ centralCoprimeBulk m pMin,
              0 ≤ primeIndicatorLogWeight a * primeIndicatorLogWeight (m - a) := by
            intro a _
            unfold primeIndicatorLogWeight
            split_ifs with h1 h2
            · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast h1.one_lt.le))
                (Real.log_nonneg (by exact_mod_cast h2.one_lt.le))
            · simp
            · simp
            · simp
          have hpos_p : 0 < primeIndicatorLogWeight p * primeIndicatorLogWeight (m - p) := by
            rw [hmp]
            unfold primeIndicatorLogWeight
            simp only [hp_pr, hq_pr, ↓reduceIte]
            exact mul_pos (Real.log_pos (by exact_mod_cast hp_pr.one_lt))
              (Real.log_pos (by exact_mod_cast hq_pr.one_lt))
          exact lt_of_lt_of_le hpos_p (Finset.single_le_sum hnonneg hp_bulk)
  · rintro (⟨hpr_half, hge3⟩ | ⟨p, hpL, hp_pr, hmp_pr⟩ | hsum_pos)
    · refine ⟨m / 2, m / 2, hpr_half, hpr_half, hge3, hge3, ?_⟩
      omega
    · rcases Finset.mem_filter.mp hpL with ⟨hpU, hp_lt⟩
      rcases Finset.mem_filter.mp hpU with ⟨hpIcc, hpCop⟩
      have hp_nd : ¬ (p ∣ m) := by
        intro hd
        have h1 : p ∣ Nat.gcd p m := Nat.dvd_gcd (dvd_refl p) hd
        rw [hpCop.gcd_eq_one] at h1
        exact hp_pr.not_dvd_one h1
      have hp3 : 3 ≤ p := le_trans hpMin_ge (hpMin p hp_pr hp_nd)
      have hmp_ge3 : 3 ≤ m - p := by
        have : 3 * p < m := lt_of_le_of_lt (Nat.mul_le_mul_right p hpMin_ge) hp_lt
        omega
      exact ⟨p, m - p, hp_pr, hmp_pr, hp3, hmp_ge3, by omega⟩
    · obtain ⟨a, ha_bulk, ha_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
      unfold primeIndicatorLogWeight at ha_pos
      by_cases h1 : Nat.Prime a
      · by_cases h2 : Nat.Prime (m - a)
        · rcases Finset.mem_filter.mp ha_bulk with ⟨haU, _, _⟩
          rcases Finset.mem_filter.mp haU with ⟨haIcc, haCop⟩
          rcases Finset.mem_Icc.mp haIcc with ⟨_, ha_hi⟩
          have ha_nd : ¬ (a ∣ m) := by
            intro hd
            have hg : a ∣ Nat.gcd a m := Nat.dvd_gcd (dvd_refl a) hd
            rw [haCop.gcd_eq_one] at hg
            exact h1.not_dvd_one hg
          have hma_U := sub_mem_coprimeInteriorLocus haU
          rcases Finset.mem_filter.mp hma_U with ⟨_, hmaCop⟩
          have hma_nd : ¬ ((m - a) ∣ m) := by
            intro hd
            have hg : (m - a) ∣ Nat.gcd (m - a) m := Nat.dvd_gcd (dvd_refl _) hd
            rw [hmaCop.gcd_eq_one] at hg
            exact h2.not_dvd_one hg
          have ha3 : 3 ≤ a := le_trans hpMin_ge (hpMin a h1 ha_nd)
          have hma3 : 3 ≤ m - a := le_trans hpMin_ge (hpMin (m - a) h2 hma_nd)
          exact ⟨a, m - a, h1, h2, ha3, hma3, by omega⟩
        · simp [h1, h2] at ha_pos
      · simp [h1] at ha_pos

/-! ## Genuinely Sub-Threshold Reductions (`≤ √(m - 3)` and `< m / pMin` Without `radicalLogWeight`) -/

/-- Every odd integer `u ∈ [3, m - 3]` is prime if and only if no odd prime
`r ∈ sqrtOddPrimeWindow m` (`3 ≤ r ≤ ⌊√(m - 3)⌋`) with `r^2 ≤ u` divides `u`. -/
theorem odd_prime_iff_sqrtOddPrimeWindow_sieve {m u : ℕ}
    (hu_lo : 3 ≤ u) (hu_hi : u ≤ m - 3) (hodd : Odd u) :
    Nat.Prime u ↔ ∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ u → ¬ (r ∣ u) := by
  constructor
  · intro hp r hr hsq hdvd
    have hr_pr : Nat.Prime r := (Finset.mem_filter.mp hr).2
    rcases hp.eq_one_or_self_of_dvd r hdvd with rfl | rfl
    · exact Nat.not_prime_one hr_pr
    · nlinarith [hp.two_le]
  · intro hsieve
    by_contra hnot
    let r := u.minFac
    have hr_pr : Nat.Prime r := Nat.minFac_prime (by omega)
    have hr_dvd : r ∣ u := Nat.minFac_dvd u
    have hr_sq : r ^ 2 ≤ u := Nat.minFac_sq_le_self (by omega) hnot
    have hr_ne2 : r ≠ 2 := by
      intro h2
      rcases hodd with ⟨k, hk⟩
      rcases (h2 ▸ hr_dvd : 2 ∣ u) with ⟨t, ht⟩
      omega
    have hr3 : 3 ≤ r := by
      have := hr_pr.two_le
      omega
    have hr_le_sqrt : r ≤ Nat.sqrt (m - 3) :=
      Nat.le_sqrt.mpr (by simpa [sq] using le_trans hr_sq hu_hi)
    have hr_mem : r ∈ sqrtOddPrimeWindow m :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr3, hr_le_sqrt⟩, hr_pr⟩
    exact hsieve r hr_mem (by simpa [sq] using hr_sq) hr_dvd

/-- **Sub-`√(m - 3)` Trial-Division Reflection Reduction of Binary Goldbach**:
For every even integer `m ≥ 6`, `IsBinaryGoldbachSum m` holds **if and only if** there exists an
odd integer `a ∈ [3, m / 2]` such that neither `a` nor `m - a` is divisible by any prime
`r ∈ sqrtOddPrimeWindow m` (`3 ≤ r ≤ ⌊√(m - 3)⌋`) satisfying `r^2 ≤ a` (resp. `r^2 ≤ m - a`).
Only primes up to `⌊√(m - 3)⌋` are queried. -/
theorem binaryGoldbach_iff_sqrtOddPrimeWindow_sieve {m : ℕ}
    (hm : 6 ≤ m) (heven : Even m) :
    IsBinaryGoldbachSum m ↔
      ∃ a ∈ Finset.Icc 3 (m / 2),
        Odd a ∧
        (∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ a → ¬ (r ∣ a)) ∧
        (∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ m - a → ¬ (r ∣ (m - a))) := by
  rcases heven with ⟨halfM, hhalf⟩
  have hm_eq : m = 2 * halfM := by omega
  constructor
  · rintro ⟨p, q, hp_pr, hq_pr, hp3, hq3, hpq⟩
    by_cases hpq_le : p ≤ q
    · have hp_odd : Odd p := hp_pr.odd_of_ne_two (by omega)
      have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
      have hmp : m - p = q := by omega
      refine ⟨p, Finset.mem_Icc.mpr ⟨hp3, by omega⟩, hp_odd, ?_, ?_⟩
      · exact (odd_prime_iff_sqrtOddPrimeWindow_sieve hp3 (by omega) hp_odd).mp hp_pr
      · rw [hmp]
        exact (odd_prime_iff_sqrtOddPrimeWindow_sieve hq3 (by omega) hq_odd).mp hq_pr
    · have hp_odd : Odd p := hp_pr.odd_of_ne_two (by omega)
      have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
      have hmq : m - q = p := by omega
      refine ⟨q, Finset.mem_Icc.mpr ⟨hq3, by omega⟩, hq_odd, ?_, ?_⟩
      · exact (odd_prime_iff_sqrtOddPrimeWindow_sieve hq3 (by omega) hq_odd).mp hq_pr
      · rw [hmq]
        exact (odd_prime_iff_sqrtOddPrimeWindow_sieve hp3 (by omega) hp_odd).mp hp_pr
  · rintro ⟨a, haIcc, ha_odd, hsieve_a, hsieve_ma⟩
    rcases Finset.mem_Icc.mp haIcc with ⟨ha3, ha_half⟩
    have hma_lo : 3 ≤ m - a := by omega
    have hma_hi : m - a ≤ m - 3 := by omega
    have ha_hi : a ≤ m - 3 := by omega
    have hma_odd : Odd (m - a) := by
      rcases ha_odd with ⟨k, hk⟩
      exact ⟨halfM - k - 1, by omega⟩
    have hp_a := (odd_prime_iff_sqrtOddPrimeWindow_sieve ha3 ha_hi ha_odd).mpr hsieve_a
    have hp_ma := (odd_prime_iff_sqrtOddPrimeWindow_sieve hma_lo hma_hi hma_odd).mpr hsieve_ma
    exact ⟨a, m - a, hp_a, hp_ma, ha3, hma_lo, by omega⟩

/-- Bounded prime-power divisibility count `primePowerDivCount q bound a` recovers `a.factorization q`
for every prime `q` and `1 ≤ a ≤ bound` without factoring `a` outside `{q}`. -/
theorem primePowerDivCount_eq_factorization {q bound a : ℕ}
    (hq : Nat.Prime q) (ha_pos : 1 ≤ a) (ha_le : a ≤ bound) :
    primePowerDivCount q bound a = a.factorization q := by
  unfold primePowerDivCount
  have hfac_le : a.factorization q ≤ bound := by
    have hlt : a.factorization q < q ^ (a.factorization q) := Nat.lt_pow_self hq.one_lt
    have hdvd : q ^ (a.factorization q) ∣ a := Nat.ordProj_dvd a q
    have hpow_le : q ^ (a.factorization q) ≤ a := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfilt :
      (Finset.Icc 1 bound).filter (fun e => q ^ e ∣ a) =
        Finset.Icc 1 (a.factorization q) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc,
      hq.pow_dvd_iff_le_factorization (by omega : a ≠ 0)]
    omega
  rw [hfilt, Nat.card_Icc]
  omega

/-- **Fringe Complement Primality via Sub-`m / pMin` Non-Divisibility Only**:
For every even `m ≥ 6`, `pMin ≥ 3` (`∀ q, Prime q → ¬ (q ∣ m) → pMin ≤ q`), and
`p ∈ subFringePrimes m pMin` (`p < m / pMin`), the reflected partner `m - p > m - m / pMin` is
prime **if and only if** no prime `q ∈ subFringePrimes m pMin` (`q < m / pMin`) divides `m - p`.
For `m = 60, pMin = 7, p = 7`, `m - p = 53` is certified purely by `¬ (7 ∣ 53)`. -/
theorem rightFringe_prime_iff_no_subFringePrime_dvd {m pMin p : ℕ}
    (hm : 6 ≤ m) (hpMin_ge : 3 ≤ pMin)
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q)
    (hp : p ∈ subFringePrimes m pMin) :
    Nat.Prime (m - p) ↔ ∀ q ∈ subFringePrimes m pMin, ¬ (q ∣ (m - p)) := by
  rcases Finset.mem_filter.mp hp with ⟨hpL, hp_pr⟩
  rcases Finset.mem_filter.mp hpL with ⟨hpU, hp_lt⟩
  have hma_U := sub_mem_coprimeInteriorLocus hpU
  rcases Finset.mem_filter.mp hma_U with ⟨hmaIcc, hmaCop⟩
  rcases Finset.mem_Icc.mp hmaIcc with ⟨hma2, hma_hi⟩
  have hp_3lt : 3 * p < m := lt_of_le_of_lt (Nat.mul_le_mul_right p hpMin_ge) hp_lt
  constructor
  · intro hmp_pr q hq hdvd
    rcases Finset.mem_filter.mp hq with ⟨hqL, hq_pr⟩
    rcases Finset.mem_filter.mp hqL with ⟨_, hq_lt⟩
    rcases hmp_pr.eq_one_or_self_of_dvd q hdvd with rfl | hself
    · exact Nat.not_prime_one hq_pr
    · rw [hself] at hq_lt
      have : pMin * m ≤ pMin * p + pMin * (m - p) := by
        have hsum : p + (m - p) = m := by omega
        linarith [congrArg (pMin * ·) hsum]
      have : 3 * m ≤ pMin * m := Nat.mul_le_mul_right m hpMin_ge
      omega
  · intro hno
    by_contra hnot
    let q := (m - p).minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ (m - p) := Nat.minFac_dvd (m - p)
    rcases hq_dvd with ⟨k, hk⟩
    have hk_gt : 1 < k := by
      by_contra hkle
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hk; omega
      · have hk1 : k = 1 := by omega
        rw [hk1, mul_one] at hk
        exact hnot (hk ▸ hq_pr)
    have hk_cop : Nat.Coprime k m :=
      Nat.Coprime.coprime_dvd_left ⟨q, by rw [hk]; ring⟩ hmaCop
    have hk_ge : pMin ≤ k := ge_leastNonDividingPrime_of_gt_one_coprime hpMin hk_gt hk_cop
    have hq_cop : Nat.Coprime q m :=
      Nat.Coprime.coprime_dvd_left ⟨k, hk⟩ hmaCop
    have hq_lt_fringe : pMin * q < m := by
      have hprod : pMin * q ≤ m - p := by
        calc pMin * q ≤ k * q := Nat.mul_le_mul_right q hk_ge
          _ = m - p := by rw [hk]; ring
      omega
    have hq_le_hi : q ≤ m - 2 := le_trans (Nat.le_of_dvd (by omega) ⟨k, hk⟩) hma_hi
    have hq_mem : q ∈ subFringePrimes m pMin :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_le_hi⟩, hq_cop⟩,
           hq_lt_fringe⟩,
         hq_pr⟩
    exact hno q hq_mem ⟨k, hk⟩

/-- **Exact Prime-Log Reconstruction Without `radicalLogWeight` or `a.primeFactors`**:
For every `a ∈ centralCoprimeBulk m pMin`, `trueSubFringePrimeLog m pMin a` (which evaluates
`Real.log a` and tests divisibility exclusively by powers of `q ∈ subFringePrimes m pMin`)
equals `primeIndicatorLogWeight a`. -/
theorem centralCoprimeBulk_trueSubFringePrimeLog_eq_primeLog {m pMin a : ℕ}
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q)
    (ha : a ∈ centralCoprimeBulk m pMin) :
    trueSubFringePrimeLog m pMin a = primeIndicatorLogWeight a := by
  rcases Finset.mem_filter.mp ha with ⟨haU, haL, _⟩
  rcases Finset.mem_filter.mp haU with ⟨haIcc, haCop⟩
  rcases Finset.mem_Icc.mp haIcc with ⟨ha2, ha_hi⟩
  unfold trueSubFringePrimeLog primeIndicatorLogWeight
  have hterm_eq :
      ∀ q ∈ subFringePrimes m pMin,
        (primePowerDivCount q m a : ℝ) * Real.log (q : ℝ) =
          (a.factorization q : ℝ) * Real.log (q : ℝ) := by
    intro q hq
    have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hq).2
    rw [primePowerDivCount_eq_factorization hq_pr (by omega) (by omega)]
  rw [Finset.sum_congr rfl hterm_eq]
  by_cases hpr_a : Nat.Prime a
  · have hzero :
        (∑ q ∈ subFringePrimes m pMin, (a.factorization q : ℝ) * Real.log (q : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      rcases Finset.mem_filter.mp hq with ⟨hqL, _⟩
      have hq_lt : pMin * q < m := (Finset.mem_filter.mp hqL).2
      have hnot_dvd : ¬ (q ∣ a) := by
        intro hdvd
        rcases hpr_a.eq_one_or_self_of_dvd q hdvd with rfl | rfl
        · have hq_pr : Nat.Prime 1 := (Finset.mem_filter.mp hq).2
          exact Nat.not_prime_one hq_pr
        · omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
      simp
    rw [hzero]
    simp [hpr_a]
  · -- `a` is composite: `a.primeFactors ⊆ subFringePrimes m pMin` and `∏ q, q^{v_q(a)} = a`!
    have hsub : a.primeFactors ⊆ subFringePrimes m pMin := by
      intro q hq
      rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, ⟨k, hk⟩, _⟩
      have hk_gt : 1 < k := by
        by_contra hkle
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp at hk; omega
        · have hk1 : k = 1 := by omega
          rw [hk1, mul_one] at hk
          exact hpr_a (hk ▸ hq_pr)
      have hk_cop : Nat.Coprime k m :=
        Nat.Coprime.coprime_dvd_left ⟨q, by rw [hk]; ring⟩ haCop
      have hk_ge : pMin ≤ k := ge_leastNonDividingPrime_of_gt_one_coprime hpMin hk_gt hk_cop
      have hq_cop : Nat.Coprime q m :=
        Nat.Coprime.coprime_dvd_left ⟨k, hk⟩ haCop
      have hq_lt : pMin * q < m := by
        have hprod : pMin * q ≤ a := by
          calc pMin * q ≤ k * q := Nat.mul_le_mul_right q hk_ge
            _ = a := by rw [hk]; ring
        omega
      have hq_le : q ≤ m - 2 := le_trans (Nat.le_of_dvd (by omega) ⟨k, hk⟩) ha_hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_le⟩, hq_cop⟩, hq_lt⟩,
         hq_pr⟩
    have hsum_eq :
        (∑ q ∈ subFringePrimes m pMin, (a.factorization q : ℝ) * Real.log (q : ℝ)) =
          ∑ q ∈ a.primeFactors, (a.factorization q : ℝ) * Real.log (q : ℝ) := by
      symm
      refine Finset.sum_subset hsub fun q _ hq_not => ?_
      have hfac0 : a.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hq_not
      simp [hfac0]
    have hprod_eq : (∏ q ∈ a.primeFactors, (q : ℝ) ^ (a.factorization q)) = (a : ℝ) := by
      have hnat : (∏ q ∈ a.primeFactors, q ^ (a.factorization q)) = a := by
        simpa [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self (by omega : a ≠ 0)
      exact_mod_cast hnat
    have hlog_prod :
        Real.log (a : ℝ) =
          ∑ q ∈ a.primeFactors, (a.factorization q : ℝ) * Real.log (q : ℝ) := by
      rw [← hprod_eq, Real.log_prod (fun q hq => by
        have hqp := (Nat.mem_primeFactors.mp hq).1
        exact pow_ne_zero _ (by exact_mod_cast hqp.ne_zero))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Real.log_pow]
    rw [hsum_eq, ← hlog_prod]
    simp [hpr_a]

/-- **Genuine Sub-Threshold Reduction of Binary Goldbach (`< m / pMin` and `≤ √(m - 3)`)**:
Eliminates all primality tests above `max ⌊√(m - 3)⌋ ⌊(m - 1) / pMin⌋` and removes
`radicalLogWeight` (`a.primeFactors`):
1. Diagonal `m / 2` is tested exclusively against `sqrtOddPrimeWindow m` (`≤ ⌊√(m - 3)⌋`);
2. Fringe pairs `(p, m - p)` with `p ∈ subFringePrimes m pMin` (`p < m / pMin`) test `m - p`
   exclusively by non-divisibility against `subFringePrimes m pMin`;
3. Central bulk pairs `(a, m - a)` are detected via `trueSubFringePrimeLog m pMin`, which uses
   only `Real.log` and power-divisibility by `q ∈ subFringePrimes m pMin`. -/
theorem binaryGoldbach_iff_trueSubFringe_reduction {m pMin : ℕ}
    (hm : 6 ≤ m) (heven : Even m) (hpMin_ge : 3 ≤ pMin)
    (hpMin : ∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q) :
    IsBinaryGoldbachSum m ↔
      ((Odd (m / 2) ∧ 3 ≤ m / 2 ∧
          ∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ m / 2 → ¬ (r ∣ (m / 2))) ∨
       (∃ p ∈ subFringePrimes m pMin,
          ∀ q ∈ subFringePrimes m pMin, ¬ (q ∣ (m - p))) ∨
       0 < ∑ a ∈ centralCoprimeBulk m pMin,
              trueSubFringePrimeLog m pMin a * trueSubFringePrimeLog m pMin (m - a)) := by
  rw [binaryGoldbach_iff_subLeastPrimeFringe_disjunction hm heven hpMin_ge hpMin,
      ← centralCoprimeBulk_primeGoldbach_schur_identity heven hpMin]
  have hdiag :
      (Nat.Prime (m / 2) ∧ 3 ≤ m / 2) ↔
        (Odd (m / 2) ∧ 3 ≤ m / 2 ∧
          ∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ m / 2 → ¬ (r ∣ (m / 2))) := by
    constructor
    · rintro ⟨hpr, hge3⟩
      have hodd : Odd (m / 2) := hpr.odd_of_ne_two (by omega)
      have hhi : m / 2 ≤ m - 3 := by omega
      exact ⟨hodd, hge3, (odd_prime_iff_sqrtOddPrimeWindow_sieve hge3 hhi hodd).mp hpr⟩
    · rintro ⟨hodd, hge3, hsieve⟩
      have hhi : m / 2 ≤ m - 3 := by omega
      exact ⟨(odd_prime_iff_sqrtOddPrimeWindow_sieve hge3 hhi hodd).mpr hsieve, hge3⟩
  have hfringe :
      (∃ p ∈ leftCoprimeFringe m pMin, Nat.Prime p ∧ Nat.Prime (m - p)) ↔
        (∃ p ∈ subFringePrimes m pMin,
          ∀ q ∈ subFringePrimes m pMin, ¬ (q ∣ (m - p))) := by
    constructor
    · rintro ⟨p, hpL, hp_pr, hmp_pr⟩
      have hpS : p ∈ subFringePrimes m pMin := Finset.mem_filter.mpr ⟨hpL, hp_pr⟩
      exact ⟨p, hpS, (rightFringe_prime_iff_no_subFringePrime_dvd hm hpMin_ge hpMin hpS).mp hmp_pr⟩
    · rintro ⟨p, hpS, hno⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpL, hp_pr⟩
      exact ⟨p, hpL, hp_pr,
        (rightFringe_prime_iff_no_subFringePrime_dvd hm hpMin_ge hpMin hpS).mpr hno⟩
  have hbulk_symm : ∀ a ∈ centralCoprimeBulk m pMin, m - a ∈ centralCoprimeBulk m pMin := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haU, haL, haR⟩
    have hU' := sub_mem_coprimeInteriorLocus haU
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp haU).1 with ⟨_, ha_hi⟩
    have hsub : m - (m - a) = a := by omega
    exact Finset.mem_filter.mpr ⟨hU', haR, by rw [hsub]; exact haL⟩
  have hbulk_sum :
      (∑ a ∈ centralCoprimeBulk m pMin,
        primeIndicatorLogWeight a * primeIndicatorLogWeight (m - a)) =
      (∑ a ∈ centralCoprimeBulk m pMin,
        trueSubFringePrimeLog m pMin a * trueSubFringePrimeLog m pMin (m - a)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [centralCoprimeBulk_trueSubFringePrimeLog_eq_primeLog hpMin ha,
        centralCoprimeBulk_trueSubFringePrimeLog_eq_primeLog hpMin (hbulk_symm a ha)]
  rw [hdiag, hfringe, hbulk_sum]

end TruthMines.GoldbachSpectralReflection
