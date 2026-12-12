import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.Real.Pi.Bounds
import TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts.QuadraticSubfieldsAndMalleCounts

/-!
# Dedekind Ideal-Norm Factorization Multiplicity, All-Degree Minkowski Class-Number Bounds, and Unconditional `g = 0` & `d ≤ 1` `ClassGroupTorsionWith` Slices

This module develops explicit Dedekind-domain ideal-counting and geometry-of-numbers class-group
bounds for arbitrary number fields `K` of degree `d = Module.finrank ℚ K`:

1. **Dedekind Prime-Ideal Norm Factorization & Fixed-Norm Ideal Multiplicity**:
   - `card_primesOverSpanNat_le_finrank`: for every rational prime `p`, at most `finrank ℚ K`
     prime ideals of `𝓞 K` divide `Ideal.span {(p : 𝓞 K)}`.
   - `card_ideals_absNorm_eq_le_prod_factorization`: for every `n > 0`,
     `Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ finrank ℚ K`.
2. **Symbolic Sub-Polynomial Divisor & Bounded-Norm Ideal Counting**:
   - `prod_factorization_succ_le_subpoly` & `card_nonzero_ideals_absNorm_le_subpoly`: for all
     `m, B ≥ 1`, proves the explicit symbolic bound
     `Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 ≤ B} ≤ m ^ (d * 2 ^ m) * B ^ (1 + d / m)`.
3. **All-Degree Minkowski–Dedekind `O_{d, k}(|discr K|^{1/2 + 1/(2k)})` Class-Number Bound and Unconditional `ClassGroupTorsionWith` Slices**:
   - `classNumber_le_minkowski_dedekind_subpoly`: combines bounded-norm ideal counting with
     Minkowski's convex-body theorem (`NumberField.exists_ideal_in_class_of_norm_le`) to bound
     `NumberField.classNumber K` (and hence `#Cl(𝓞 K)[l]` for all `l`) by
     `minkowskiDedekindConst d k * |discr K| ^ (1 / 2 + 1 / (2 * k))` for every `k ≥ 1`.
   - `alpoge_classGroup_torsion_degree_le_one_proved` & `alpoge_classGroup_torsion_at_zero_proved`:
     unconditionally settles the entire `d ≤ 1` slice (for all `g, l`) and the entire `g = 0` slice
     (for **all** degrees `d`, **all** torsion exponents `l ≥ 1`, and **all** number fields `K`) of
     Alpöge's `ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)`.
-/

set_option autoImplicit false

namespace TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts

open scoped Classical Finset BigOperators NumberField nonZeroDivisors

/-! ## Section 1: Dedekind Prime-Ideal Norm Factorization and Fixed-Norm Ideal Multiplicity -/

/-- Prime ideals of `𝓞 K` occurring in the normalized prime factorization of `(p)`. -/
noncomputable def primesOverSpanNat (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset

lemma multiset_pow_card_le_prod {c : ℕ} {M : Multiset ℕ} (h : ∀ x ∈ M, c ≤ x) :
    c ^ M.card ≤ M.prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    refine Nat.mul_le_mul (h a (Multiset.mem_cons_self a s)) ?_
    exact ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))

lemma prime_dvd_absNorm_of_mem_primesOverSpanNat {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {P : Ideal (𝓞 K)} (hP : P ∈ primesOverSpanNat K p) :
    p ∣ Ideal.absNorm P := by
  let J : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hNormJ : Ideal.absNorm J = p ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K]
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hpos : 0 < p ^ Module.finrank ℚ K := pow_pos hp.pos _
    rw [← hNormJ, hbot, Ideal.absNorm_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hmem : P ∈ UniqueFactorizationMonoid.normalizedFactors J :=
    Multiset.mem_toFinset.mp hP
  obtain ⟨hPrime, hPdvd⟩ :=
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff hJ_ne).mp hmem
  have hNorm_dvd : Ideal.absNorm P ∣ p ^ Module.finrank ℚ K := by
    rw [← hNormJ]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd)
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hNorm_dvd
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, pow_zero, Ideal.absNorm_eq_one_iff] at hk_eq
    exact hPrime.ne_one (hk_eq.trans Ideal.one_eq_top.symm)
  rw [hk_eq]
  exact dvd_pow_self p hk_ne

/-- At most `Module.finrank ℚ K` prime ideals of `𝓞 K` lie over any rational prime `p`. -/
theorem card_primesOverSpanNat_le_finrank (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    (primesOverSpanNat K p).card ≤ Module.finrank ℚ K := by
  let J : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hNormJ : Ideal.absNorm J = p ^ Module.finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K]
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hpos : 0 < p ^ Module.finrank ℚ K := pow_pos hp.pos _
    rw [← hNormJ, hbot, Ideal.absNorm_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  let M := UniqueFactorizationMonoid.normalizedFactors J
  have hprod : (M.map Ideal.absNorm).prod = p ^ Module.finrank ℚ K := by
    rw [← map_multiset_prod Ideal.absNorm M, Ideal.prod_normalizedFactors_eq_self hJ_ne, hNormJ]
  have hge : ∀ x ∈ M.map Ideal.absNorm, p ≤ x := by
    intro x hx
    obtain ⟨P, hPM, rfl⟩ := Multiset.mem_map.mp hx
    have hdvd : p ∣ Ideal.absNorm P :=
      prime_dvd_absNorm_of_mem_primesOverSpanNat hp (Multiset.mem_toFinset.mpr hPM)
    obtain ⟨hPrime, _⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hJ_ne).mp hPM
    have hpos : 0 < Ideal.absNorm P :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hPrime.ne_zero)
    exact Nat.le_of_dvd hpos hdvd
  have hpow : p ^ M.card ≤ p ^ Module.finrank ℚ K := by
    have := multiset_pow_card_le_prod hge
    rwa [Multiset.card_map, hprod] at this
  have hM_le : M.card ≤ Module.finrank ℚ K := (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow
  exact (Multiset.toFinset_card_le M).trans hM_le

lemma mem_primesOverSpanNat_of_prime_dvd_absNorm {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Prime P) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Ideal.absNorm P) :
    P ∈ primesOverSpanNat K p := by
  have hP_ne : P ≠ ⊥ := hP.ne_zero
  have : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP_ne
  obtain ⟨q, m, _, hq_mem, hq_prime, hP_norm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hpq_dvd : p ∣ q := hp.dvd_of_dvd_pow (hP_norm ▸ hdvd)
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq_dvd
  subst hpq
  have hPdvd : P ∣ Ideal.span {(p : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hq_mem)
  have hJ_ne : (Ideal.span {(p : 𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ := by
    intro hbot
    have hNormJ : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ Module.finrank ℚ K := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K]
    have hpos : 0 < p ^ Module.finrank ℚ K := pow_pos hp.pos _
    rw [← hNormJ, hbot, Ideal.absNorm_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  exact Multiset.mem_toFinset.mpr
    ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hJ_ne).mpr ⟨hP, hPdvd⟩)

lemma count_normalizedFactors_le_factorization {K : Type*} [Field K] [NumberField K]
    {I P : Ideal (𝓞 K)} (hI : I ≠ ⊥) {p : ℕ} (hp : p.Prime) (hpP : p ∣ Ideal.absNorm P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) ≤
      (Ideal.absNorm I).factorization p := by
  let c := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)
  have hle : Multiset.replicate c P ≤ UniqueFactorizationMonoid.normalizedFactors I :=
    Multiset.le_count_iff_replicate_le.mp le_rfl
  have hdvd_I : P ^ c ∣ I := by
    have h1 := Multiset.prod_dvd_prod_of_le hle
    rwa [Multiset.prod_replicate, Ideal.prod_normalizedFactors_eq_self hI] at h1
  have hdvd_norm : (Ideal.absNorm P) ^ c ∣ Ideal.absNorm I := by
    rw [← map_pow Ideal.absNorm P c]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd_I)
  have hpc_dvd : p ^ c ∣ Ideal.absNorm I := (pow_dvd_pow_of_dvd hpP c).trans hdvd_norm
  have hNorm_ne : Ideal.absNorm I ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hI
  exact (hp.pow_dvd_iff_le_factorization hNorm_ne).mp hpc_dvd

/-- **Dedekind Ideal-Norm Factorization Multiplicity Bound**:
For every number field `K` of degree `d = Module.finrank ℚ K` and every positive integer `n`, the
number of ideals `I : Ideal (𝓞 K)` of absolute norm `n` is at most
`∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ Module.finrank ℚ K`. -/
theorem card_ideals_absNorm_eq_le_prod_factorization (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 0 < n) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ≤
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ Module.finrank ℚ K := by
  let E := ∀ p : ↥n.primeFactors, ↥(primesOverSpanNat K p.1) → Fin (n.factorization p.1 + 1)
  have hI_ne : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, I.1 ≠ ⊥ := by
    intro I hbot
    have h0 := I.2
    rw [hbot, Ideal.absNorm_bot] at h0
    omega
  let Φ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n} → E := fun I p P =>
    ⟨Multiset.count P.1 (UniqueFactorizationMonoid.normalizedFactors I.1), by
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hpP : p.1 ∣ Ideal.absNorm P.1 :=
        prime_dvd_absNorm_of_mem_primesOverSpanNat hp P.2
      have hle := count_normalizedFactors_le_factorization (hI_ne I) hp hpP
      rw [I.2] at hle
      exact Nat.lt_succ_of_le hle⟩
  have hΦ_inj : Function.Injective Φ := by
    intro I₁ I₂ hEq
    apply Subtype.ext
    rw [← Ideal.prod_normalizedFactors_eq_self (hI_ne I₁),
      ← Ideal.prod_normalizedFactors_eq_self (hI_ne I₂)]
    congr 1
    refine Multiset.ext.mpr fun P => ?_
    by_cases hmem : P ∈ UniqueFactorizationMonoid.normalizedFactors I₁.1 ∨
        P ∈ UniqueFactorizationMonoid.normalizedFactors I₂.1
    · have hPrime_and_dvd : Prime P ∧ Ideal.absNorm P ∣ n := by
        rcases hmem with h1 | h2
        · obtain ⟨hPr, hDv⟩ :=
            (UniqueFactorizationMonoid.mem_normalizedFactors_iff (hI_ne I₁)).mp h1
          exact ⟨hPr, I₁.2 ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hDv)⟩
        · obtain ⟨hPr, hDv⟩ :=
            (UniqueFactorizationMonoid.mem_normalizedFactors_iff (hI_ne I₂)).mp h2
          exact ⟨hPr, I₂.2 ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hDv)⟩
      obtain ⟨hPr, hNorm_dvd_n⟩ := hPrime_and_dvd
      have hNorm_ne_one : Ideal.absNorm P ≠ 1 := by
        rw [ne_eq, Ideal.absNorm_eq_one_iff]
        exact fun htop => hPr.ne_one (htop.trans Ideal.one_eq_top.symm)
      let p := (Ideal.absNorm P).minFac
      have hp : p.Prime := Nat.minFac_prime hNorm_ne_one
      have hpP : p ∣ Ideal.absNorm P := Nat.minFac_dvd _
      have hp_mem : p ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpP.trans hNorm_dvd_n, hn.ne'⟩
      have hP_over : P ∈ primesOverSpanNat K p :=
        mem_primesOverSpanNat_of_prime_dvd_absNorm hPr hp hpP
      exact congrArg Fin.val (congrFun (congrFun hEq ⟨p, hp_mem⟩) ⟨P, hP_over⟩)
    · push Not at hmem
      rw [Multiset.count_eq_zero.mpr hmem.1, Multiset.count_eq_zero.mpr hmem.2]
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    Ideal.finite_setOfPred_absNorm_eq n
  have hcard_le : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} ≤ Fintype.card E := by
    let _ : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Φ hΦ_inj
  have hcardE : Fintype.card E =
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ (primesOverSpanNat K p).card := by
    dsimp [E]
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Finset.prod_coe_sort n.primeFactors
      (fun p => (n.factorization p + 1) ^ (primesOverSpanNat K p).card)
  refine hcard_le.trans (hcardE.le.trans ?_)
  refine Finset.prod_le_prod fun p hp => ?_
  exact Nat.pow_le_pow_right (Nat.succ_pos _)
    (card_primesOverSpanNat_le_finrank K (Nat.prime_of_mem_primeFactors hp))

/-! ## Section 2: Symbolic Sub-Polynomial Divisor and Bounded-Norm Ideal Counting -/

lemma succ_le_two_pow (v : ℕ) : v + 1 ≤ 2 ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have h1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- Exact `ℕ`-power form of the sub-polynomial divisor product bound:
`(∏ p ∈ n.primeFactors, (n.factorization p + 1)) ^ m ≤ (m ^ (2 ^ m)) ^ m * n`. -/
lemma prod_factorization_succ_pow_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (n.factorization p + 1)) ^ m ≤ (m ^ (2 ^ m)) ^ m * n := by
  let P_small := n.primeFactors.filter (· < 2 ^ m)
  let P_large := n.primeFactors.filter (fun p => ¬ p < 2 ^ m)
  have hsmall_card : P_small.card ≤ 2 ^ m := by
    have hsub : P_small ⊆ Finset.range (2 ^ m) := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hsplit_in :
      ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ m =
        (∏ p ∈ P_small, (n.factorization p + 1) ^ m) *
          (∏ p ∈ P_large, (n.factorization p + 1) ^ m) :=
    (Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < 2 ^ m)
      (fun p => (n.factorization p + 1) ^ m)).symm
  have hsmall_term : ∀ p ∈ P_small,
      (n.factorization p + 1) ^ m ≤ m ^ m * p ^ (n.factorization p) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    let v := n.factorization p
    let q := v / m
    have hv_lt : v < m * (q + 1) := by
      have hdiv := Nat.div_add_mod v m
      have hmod := Nat.mod_lt v hm
      dsimp [q, v] at *
      nlinarith
    have hv_le : v + 1 ≤ m * 2 ^ q := by
      calc
        v + 1 ≤ m * (q + 1) := hv_lt
        _ ≤ m * 2 ^ q := Nat.mul_le_mul_left m (succ_le_two_pow q)
    calc
      (v + 1) ^ m ≤ (m * 2 ^ q) ^ m := Nat.pow_le_pow_left hv_le m
      _ = m ^ m * 2 ^ (q * m) := by rw [mul_pow, ← pow_mul]
      _ ≤ m ^ m * 2 ^ v := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ?_)
          rw [mul_comm]
          exact Nat.mul_div_le v m
      _ ≤ m ^ m * p ^ v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_prime.two_le v)
  have hlarge_term : ∀ p ∈ P_large,
      (n.factorization p + 1) ^ m ≤ p ^ (n.factorization p) := by
    intro p hp
    have hp_ge : 2 ^ m ≤ p := Nat.not_lt.mp (Finset.mem_filter.mp hp).2
    let v := n.factorization p
    calc
      (v + 1) ^ m ≤ (2 ^ v) ^ m := Nat.pow_le_pow_left (succ_le_two_pow v) m
      _ = (2 ^ m) ^ v := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ p ^ v := Nat.pow_le_pow_left hp_ge v
  have hprod_p :
      (∏ p ∈ P_small, p ^ (n.factorization p)) * (∏ p ∈ P_large, p ^ (n.factorization p)) = n := by
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [← Finset.prod_pow, hsplit_in]
  calc
    (∏ p ∈ P_small, (n.factorization p + 1) ^ m) *
        (∏ p ∈ P_large, (n.factorization p + 1) ^ m)
      ≤ (∏ p ∈ P_small, (m ^ m * p ^ (n.factorization p))) *
          (∏ p ∈ P_large, p ^ (n.factorization p)) :=
        Nat.mul_le_mul
          (Finset.prod_le_prod hsmall_term)
          (Finset.prod_le_prod hlarge_term)
    _ = (m ^ m) ^ P_small.card *
          ((∏ p ∈ P_small, p ^ (n.factorization p)) *
            (∏ p ∈ P_large, p ^ (n.factorization p))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    _ = m ^ (m * P_small.card) * n := by rw [← pow_mul, hprod_p]
    _ ≤ m ^ (2 ^ m * m) * n := by
        refine Nat.mul_le_mul_right n (Nat.pow_le_pow_right hm ?_)
        rw [mul_comm (2 ^ m) m]
        exact Nat.mul_le_mul_left m hsmall_card
    _ = (m ^ (2 ^ m)) ^ m * n := by rw [pow_mul]

/-- Explicit real sub-polynomial divisor bound:
`∏_{p ∣ n} (v_p(n) + 1) ≤ m ^ (2 ^ m) * n ^ (1 / m)` for all `m, n ≥ 1`. -/
theorem prod_factorization_succ_le_subpoly {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((∏ p ∈ n.primeFactors, (n.factorization p + 1) : ℕ) : ℝ) ≤
      ((m ^ (2 ^ m) : ℕ) : ℝ) * (n : ℝ) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow_nat := prod_factorization_succ_pow_le hm hn
  have hcast :
      (((∏ p ∈ n.primeFactors, (n.factorization p + 1) : ℕ) : ℝ) ^ m) ≤
        (((m ^ (2 ^ m) : ℕ) : ℝ) ^ m) * (n : ℝ) := by
    exact_mod_cast hpow_nat
  have hrpow := Real.rpow_le_rpow (by positivity) hcast (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have hcancel : ∀ a : ℝ, 0 ≤ a → (a ^ m) ^ (1 / (m : ℝ)) = a := by
    intro a ha
    rw [← Real.rpow_natCast a m, ← Real.rpow_mul ha, mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rw [hcancel _ (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    hcancel _ (by positivity)] at hrpow
  exact hrpow

/-- **Bounded-Norm Nonzero Ideal Count in Arbitrary Degree**:
For any number field `K` of degree `d = Module.finrank ℚ K` and any `m, B ≥ 1`,
`Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 ≤ B} ≤ m ^ (d * 2 ^ m) * B ^ (1 + d / m)`. -/
theorem card_nonzero_ideals_absNorm_le_subpoly (K : Type*) [Field K] [NumberField K]
    {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ B} : ℝ) ≤
      ((m ^ (Module.finrank ℚ K * 2 ^ m) : ℕ) : ℝ) *
        (B : ℝ) ^ (1 + (Module.finrank ℚ K : ℝ) / (m : ℝ)) := by
  let d := Module.finrank ℚ K
  let S_le := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ B}
  have : Finite S_le := Ideal.finite_setOfPred_absNorm_le₀ B
  let _ : Fintype S_le := Fintype.ofFinite S_le
  have hmem_Icc : ∀ I : S_le, Ideal.absNorm (I.1 : Ideal (𝓞 K)) ∈ Finset.Icc 1 B := by
    intro I
    exact Finset.mem_Icc.mpr ⟨Ideal.absNorm_pos_of_nonZeroDivisors I.1, I.2⟩
  have hfiber_sum :
      Fintype.card S_le =
        ∑ n ∈ Finset.Icc 1 B,
          (Finset.univ.filter (fun I : S_le => Ideal.absNorm (I.1 : Ideal (𝓞 K)) = n)).card := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := fun I : S_le => Ideal.absNorm (I.1 : Ideal (𝓞 K)))
      (s := Finset.univ) (t := Finset.Icc 1 B) (fun I _ => hmem_Icc I)
    simpa using this
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hfiber_bound : ∀ n ∈ Finset.Icc 1 B,
      (((Finset.univ.filter
          (fun I : S_le => Ideal.absNorm (I.1 : Ideal (𝓞 K)) = n)).card : ℕ) : ℝ) ≤
        ((m ^ (d * 2 ^ m) : ℕ) : ℝ) * (B : ℝ) ^ ((d : ℝ) / (m : ℝ)) := by
    intro n hn_mem
    obtain ⟨hn1, hnB⟩ := Finset.mem_Icc.mp hn_mem
    have hn_pos : 0 < n := hn1
    let Fib : Finset S_le :=
      Finset.univ.filter (fun I : S_le => Ideal.absNorm (I.1 : Ideal (𝓞 K)) = n)
    have : Finite {J : Ideal (𝓞 K) // Ideal.absNorm J = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    let _ : Fintype {J : Ideal (𝓞 K) // Ideal.absNorm J = n} := Fintype.ofFinite _
    let emb : ↥Fib → {J : Ideal (𝓞 K) // Ideal.absNorm J = n} :=
      fun x => ⟨x.1.1.1, (Finset.mem_filter.mp x.2).2⟩
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      have hval : x.1.1.1 = y.1.1.1 :=
        congrArg (fun z : {J : Ideal (𝓞 K) // Ideal.absNorm J = n} => z.1) hxy
      exact Subtype.ext (Subtype.ext (Subtype.ext hval))
    have hcard_fib_nat :
        Fib.card ≤ (∏ p ∈ n.primeFactors, (n.factorization p + 1)) ^ d := by
      have h1 : Fib.card ≤ Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n} := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe Fib]
        exact Fintype.card_le_of_injective emb hemb_inj
      rw [← Finset.prod_pow]
      exact h1.trans (card_ideals_absNorm_eq_le_prod_factorization K hn_pos)
    have hcard_fib_real :
        ((Fib.card : ℕ) : ℝ) ≤
          (((∏ p ∈ n.primeFactors, (n.factorization p + 1) : ℕ) : ℝ)) ^ d := by
      exact_mod_cast hcard_fib_nat
    have hsub := prod_factorization_succ_le_subpoly hm hn_pos
    have hpow_d :
        (((∏ p ∈ n.primeFactors, (n.factorization p + 1) : ℕ) : ℝ)) ^ d ≤
          (((m ^ (2 ^ m) : ℕ) : ℝ) * (n : ℝ) ^ (1 / (m : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) hsub d
    have hrhs_eq :
        (((m ^ (2 ^ m) : ℕ) : ℝ) * (n : ℝ) ^ (1 / (m : ℝ))) ^ d =
          ((m ^ (d * 2 ^ m) : ℕ) : ℝ) * (n : ℝ) ^ ((d : ℝ) / (m : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (m : ℝ))) d,
        ← Real.rpow_mul (by positivity), one_div_mul_eq_div]
      congr 1
      push_cast
      rw [← pow_mul, mul_comm (2 ^ m) d]
    have hn_le_B_rpow :
        (n : ℝ) ^ ((d : ℝ) / (m : ℝ)) ≤ (B : ℝ) ^ ((d : ℝ) / (m : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnB) (by positivity)
    refine hcard_fib_real.trans (hpow_d.trans ?_)
    rw [hrhs_eq]
    exact mul_le_mul_of_nonneg_left hn_le_B_rpow (by positivity)
  rw [Nat.card_eq_fintype_card, hfiber_sum, Nat.cast_sum]
  calc
    (∑ n ∈ Finset.Icc 1 B,
        (((Finset.univ.filter
            (fun I : S_le => Ideal.absNorm (I.1 : Ideal (𝓞 K)) = n)).card : ℕ) : ℝ))
      ≤ ∑ _n ∈ Finset.Icc 1 B,
          ((m ^ (d * 2 ^ m) : ℕ) : ℝ) * (B : ℝ) ^ ((d : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum hfiber_bound
    _ = (B : ℝ) * (((m ^ (d * 2 ^ m) : ℕ) : ℝ) * (B : ℝ) ^ ((d : ℝ) / (m : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = ((m ^ (d * 2 ^ m) : ℕ) : ℝ) * (B : ℝ) ^ (1 + (d : ℝ) / (m : ℝ)) := by
        rw [Real.rpow_add hB_pos, Real.rpow_one]
        ring

/-! ## Section 3: All-Degree Minkowski–Dedekind Class-Number & `l`-Torsion Bounds and `g = 0` / `d ≤ 1` Slices -/

/-- Explicit constant `(d * k) ^ (d * 2 ^ (d * k)) * 2 ^ (2 * d)` in the Minkowski–Dedekind
all-degree class-number bound at exponent `1 / 2 + 1 / (2 * k)`. -/
def minkowskiDedekindConst (d k : ℕ) : ℕ :=
  (d * k) ^ (d * 2 ^ (d * k)) * 2 ^ (2 * d)

lemma minkowski_norm_bound_le_two_pow_mul_sqrt_discr (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
        (2 : ℝ) ^ Module.finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)| := by
  obtain ⟨I, hIC, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I, hIC, hInorm.trans ?_⟩
  let d := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hcomplex_le : NumberField.InfinitePlace.nrComplexPlaces K ≤ d := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hpi : (4 : ℝ) / Real.pi ≤ 2 := by
    have h3pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpow1 : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K ≤ (2 : ℝ) ^ d := by
    calc
      (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K
        ≤ (2 : ℝ) ^ NumberField.InfinitePlace.nrComplexPlaces K :=
          pow_le_pow_left₀ (by positivity) hpi _
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hcomplex_le
  have hfac : ((d.factorial : ℝ) / (d : ℝ) ^ d) ≤ 1 := by
    have hdd_pos : (0 : ℝ) < (d : ℝ) ^ d := pow_pos (by exact_mod_cast hd_pos) d
    rw [div_le_one hdd_pos]
    exact_mod_cast Nat.factorial_le_pow d
  calc
    (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
        ((d.factorial : ℝ) / (d : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|)
      ≤ (2 : ℝ) ^ d * (1 * Real.sqrt |(NumberField.discr K : ℝ)|) := by
        refine mul_le_mul hpow1 ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)
    _ = (2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)| := by ring

/-- **All-Degree Minkowski–Dedekind Class-Number Bound (`O_{d, k}(|discr K|^{1/2 + 1/(2k)})`)**:
For every number field `K` of degree `d = Module.finrank ℚ K` and every integer `k ≥ 1`,
`(NumberField.classNumber K : ℝ) ≤ minkowskiDedekindConst d k * |discr K| ^ (1 / 2 + 1 / (2 * k))`. -/
theorem classNumber_le_minkowski_dedekind_subpoly (K : Type*) [Field K] [NumberField K]
    {k : ℕ} (hk : 0 < k) :
    (NumberField.classNumber K : ℝ) ≤
      (minkowskiDedekindConst (Module.finrank ℚ K) k : ℝ) *
        |(NumberField.discr K : ℝ)| ^ (1 / 2 + 1 / (2 * (k : ℝ))) := by
  let d := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  let m := d * k
  have hm_pos : 0 < m := Nat.mul_pos hd_pos hk
  have hdiscr_ge_one : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
    have hne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
    have habs : (1 : ℤ) ≤ |NumberField.discr K| := Int.one_le_abs hne
    rw [← Int.cast_abs]
    exact_mod_cast habs
  let M : ℝ := (2 : ℝ) ^ d * Real.sqrt |(NumberField.discr K : ℝ)|
  have hM_ge_one : 1 ≤ M := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hsqrt : (1 : ℝ) ≤ Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hdiscr_ge_one
    dsimp [M]
    nlinarith
  let B : ℕ := Nat.floor M
  have hB_pos : 0 < B := Nat.floor_pos.mpr hM_ge_one
  have hB_le_M : (B : ℝ) ≤ M := Nat.floor_le (by linarith)
  let S_le := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ B}
  have : Finite S_le := Ideal.finite_setOfPred_absNorm_le₀ B
  let _ : Fintype S_le := Fintype.ofFinite S_le
  let rep : ClassGroup (𝓞 K) → S_le := fun C =>
    let hex := minkowski_norm_bound_le_two_pow_mul_sqrt_discr K C
    ⟨Classical.choose hex, Nat.le_floor (Classical.choose_spec hex).2⟩
  have hrep_inj : Function.Injective rep := by
    intro C₁ C₂ hEq
    have h1 := (Classical.choose_spec (minkowski_norm_bound_le_two_pow_mul_sqrt_discr K C₁)).1
    have h2 := (Classical.choose_spec (minkowski_norm_bound_le_two_pow_mul_sqrt_discr K C₂)).1
    rw [← h1, ← h2]
    exact congrArg (fun x : S_le => ClassGroup.mk0 x.1) hEq
  have hcn_le_S : NumberField.classNumber K ≤ Nat.card S_le := by
    unfold NumberField.classNumber
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective rep hrep_inj
  have hcn_real : (NumberField.classNumber K : ℝ) ≤ (Nat.card S_le : ℝ) := by
    exact_mod_cast hcn_le_S
  have hS_bound := card_nonzero_ideals_absNorm_le_subpoly K hm_pos hB_pos
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hexp_eq : 1 + (d : ℝ) / (m : ℝ) = 1 + 1 / (k : ℝ) := by
    dsimp [m]
    push_cast
    rw [div_mul_eq_div_div, div_self hd_ne]
  have hexp_le_two : 1 + 1 / (k : ℝ) ≤ 2 := by
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge_one (by positivity)
    linarith
  have hB_rpow :
      (B : ℝ) ^ (1 + 1 / (k : ℝ)) ≤
        ((2 : ℝ) ^ (2 * d)) * |(NumberField.discr K : ℝ)| ^ (1 / 2 + 1 / (2 * (k : ℝ))) := by
    calc
      (B : ℝ) ^ (1 + 1 / (k : ℝ))
        ≤ M ^ (1 + 1 / (k : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hB_le_M (by positivity)
      _ = ((2 : ℝ) ^ d) ^ (1 + 1 / (k : ℝ)) *
            (Real.sqrt |(NumberField.discr K : ℝ)|) ^ (1 + 1 / (k : ℝ)) := by
          dsimp [M]
          exact Real.mul_rpow (by positivity) (by positivity)
      _ ≤ ((2 : ℝ) ^ d) ^ (2 : ℝ) *
            |(NumberField.discr K : ℝ)| ^ (1 / 2 + 1 / (2 * (k : ℝ))) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hexp_le_two
          · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
            refine le_of_eq (congrArg (|(NumberField.discr K : ℝ)| ^ ·) ?_)
            ring
      _ = ((2 : ℝ) ^ (2 * d)) *
            |(NumberField.discr K : ℝ)| ^ (1 / 2 + 1 / (2 * (k : ℝ))) := by
          congr 1
          rw [show (2 : ℝ) ^ (2 * d) = ((2 : ℝ) ^ d) ^ (2 : ℕ) by rw [← pow_mul, mul_comm],
            ← Real.rpow_natCast ((2 : ℝ) ^ d) 2]
          norm_num
  refine hcn_real.trans (hS_bound.trans ?_)
  rw [hexp_eq]
  calc
    ((m ^ (d * 2 ^ m) : ℕ) : ℝ) * (B : ℝ) ^ (1 + 1 / (k : ℝ))
      ≤ ((m ^ (d * 2 ^ m) : ℕ) : ℝ) *
          (((2 : ℝ) ^ (2 * d)) * |(NumberField.discr K : ℝ)| ^ (1 / 2 + 1 / (2 * (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left hB_rpow (by positivity)
    _ = (minkowskiDedekindConst d k : ℝ) *
          |(NumberField.discr K : ℝ)| ^ (1 / 2 + 1 / (2 * (k : ℝ))) := by
        unfold minkowskiDedekindConst
        dsimp [m]
        push_cast
        ring

/-- Every `l`-torsion subgroup `Cl(𝓞 K)[l]` has cardinality bounded by `NumberField.classNumber K`. -/
theorem torsion_card_le_classNumber (K : Type*) [Field K] [NumberField K] (l : ℕ) :
    Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ NumberField.classNumber K := by
  unfold NumberField.classNumber
  let _ : Fintype {c : ClassGroup (𝓞 K) // c ^ l = 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

/-- Every degree-`1` number field `K` (`Module.finrank ℚ K = 1`) has class number `1`. -/
theorem classNumber_eq_one_of_finrank_eq_one (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1) :
    NumberField.classNumber K = 1 := by
  rw [NumberField.classNumber_eq_one_iff]
  have hQ_surj : Function.Surjective (algebraMap ℚ K) := by
    let f : ℚ →ₗ[ℚ] K := Algebra.linearMap ℚ K
    have hinj : Function.Injective f := (algebraMap ℚ K).injective
    have hrank : Module.finrank ℚ (LinearMap.range f) = Module.finrank ℚ K := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, hd]
    have htop : LinearMap.range f = ⊤ :=
      Submodule.eq_top_of_finrank_eq hrank
    intro x
    have hx : x ∈ LinearMap.range f := htop.symm ▸ Submodule.mem_top
    exact LinearMap.mem_range.mp hx
  have hZ_surj : Function.Surjective (algebraMap ℤ (𝓞 K)) := by
    intro x
    obtain ⟨r, hr⟩ := hQ_surj (x : K)
    have hx_int : IsIntegral ℤ (algebraMap ℚ K r) := by
      rw [hr]
      exact NumberField.RingOfIntegers.isIntegral_coe x
    obtain ⟨p, hp_monic, hp_eval⟩ := hx_int
    have hr_int : IsIntegral ℤ r := by
      refine ⟨p, hp_monic, ?_⟩
      apply (algebraMap ℚ K).injective
      rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq ℤ ℚ K]
      exact hp_eval
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change algebraMap ℤ K z = (x : K)
    rw [IsScalarTower.algebraMap_apply ℤ ℚ K]
    exact hr
  exact IsPrincipalIdealRing.of_surjective (algebraMap ℤ (𝓞 K)) hZ_surj

/-- **Unconditional Degree `d ≤ 1` Slice of Alpöge's `ClassGroupTorsionWith`**:
Both `fiveExponentialsConstant` and `towerConst` bounds hold unconditionally for all `g, l` and all
number fields `K` of degree `Module.finrank ℚ K ≤ 1`. -/
theorem alpoge_classGroup_torsion_degree_le_one_proved :
    (∀ d l g : ℕ, d ≤ 1 → 0 < l →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
        (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
          (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g : ℝ) * |(NumberField.discr K : ℝ)| ^ (1 / (g + 1 : ℝ))) ∧
    (∀ g l : ℕ, 0 < l → l ≤ g →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ 1 →
        (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
          (ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) *
            |(NumberField.discr K : ℝ)| ^ (1 / ((g : ℝ) + 1))) := by
  have hcore : ∀ (C : ℕ) (hC : 1 ≤ C) (g l : ℕ) (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K ≤ 1 →
        (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
          (C : ℝ) * |(NumberField.discr K : ℝ)| ^ (1 / ((g : ℝ) + 1)) := by
    intro C hC g l K _ _ hd_le
    have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hd1 : Module.finrank ℚ K = 1 := by omega
    have hcard_le_one : Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} ≤ 1 :=
      (torsion_card_le_classNumber K l).trans (classNumber_eq_one_of_finrank_eq_one K hd1).le
    have hdiscr_ge_one : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
      have habs : (1 : ℤ) ≤ |NumberField.discr K| :=
        Int.one_le_abs (NumberField.discr_ne_zero K)
      rw [← Int.cast_abs]
      exact_mod_cast habs
    have hrpow_ge_one : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ (1 / ((g : ℝ) + 1)) :=
      Real.one_le_rpow hdiscr_ge_one (by positivity)
    have hC_real : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hcard_real : (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ 1 := by
      exact_mod_cast hcard_le_one
    nlinarith
  refine ⟨?_, ?_⟩
  · intro d l g hd _ K _ _ hfin
    refine hcore _ (one_le_tower_succ 4 _) g l K (hfin ▸ hd)
  · intro g l _ _ K _ _ hd
    exact hcore _ (one_le_tower_succ 5 _) g l K hd

lemma minkowskiDedekindConst_one_le_fiveExponentials_zero (d l : ℕ) (hl : 0 < l) :
    minkowskiDedekindConst d 1 ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
        ((d + 1) * l) 0 := by
  have hd_pow : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  have hconst_le_tower : minkowskiDedekindConst d 1 ≤ AbcStatement.tower 3 (d + 4) := by
    unfold minkowskiDedekindConst
    simp only [mul_one]
    have h1 : d ^ (d * 2 ^ d) ≤ (2 ^ d) ^ (d * 2 ^ d) :=
      Nat.pow_le_pow_left hd_pow _
    have h2 : (2 ^ d) ^ (d * 2 ^ d) * 2 ^ (2 * d) = 2 ^ (d * (d * 2 ^ d) + 2 * d) := by
      rw [← pow_mul, ← pow_add]
    have hexp1 : d * (d * 2 ^ d) + 2 * d ≤ 2 ^ (3 * d + 2) := by
      have ha : d * (d * 2 ^ d) ≤ 2 ^ d * (2 ^ d * 2 ^ d) :=
        Nat.mul_le_mul hd_pow (Nat.mul_le_mul_right (2 ^ d) hd_pow)
      have hb : 2 ^ d * (2 ^ d * 2 ^ d) = 2 ^ (3 * d) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      have hc : 2 * d ≤ 2 ^ (3 * d) := by
        have h2d : 2 * d ≤ 2 ^ (2 * d) := Nat.lt_two_pow_self.le
        exact h2d.trans (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        d * (d * 2 ^ d) + 2 * d ≤ 2 ^ (3 * d) + 2 ^ (3 * d) := by omega
        _ = 2 ^ (3 * d + 1) := by rw [pow_succ]; omega
        _ ≤ 2 ^ (3 * d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hexp2 : 3 * d + 2 ≤ 2 ^ (d + 4) := by
      have h4 : 3 * d + 2 ≤ 4 * (d + 1) := by omega
      have hd1 : d + 1 ≤ 2 ^ (d + 1) := Nat.lt_two_pow_self.le
      calc
        3 * d + 2 ≤ 2 ^ 2 * 2 ^ (d + 1) := h4.trans (Nat.mul_le_mul_left 4 hd1)
        _ = 2 ^ (d + 3) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (d + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      d ^ (d * 2 ^ d) * 2 ^ (2 * d)
        ≤ (2 ^ d) ^ (d * 2 ^ d) * 2 ^ (2 * d) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (d * (d * 2 ^ d) + 2 * d) := h2
      _ ≤ 2 ^ (2 ^ (2 ^ (d + 4))) :=
          Nat.pow_le_pow_right (by decide)
            (hexp1.trans (Nat.pow_le_pow_right (by decide) hexp2))
  have harg : d + 4 ≤ 2 ^ (7 * ((d + 1) * l + 4) ^ 4) * (0 + 1) ^ 6 := by
    simp only [zero_add, one_pow, mul_one]
    have hdl : d + 4 ≤ (d + 1) * l + 4 := by
      have : d + 1 ≤ (d + 1) * l := Nat.le_mul_of_pos_right (d + 1) hl
      omega
    have hpow4 : (d + 1) * l + 4 ≤ ((d + 1) * l + 4) ^ 4 :=
      Nat.le_self_pow (by decide : 4 ≠ 0) _
    have h7 : ((d + 1) * l + 4) ^ 4 ≤ 7 * ((d + 1) * l + 4) ^ 4 := by omega
    exact (hdl.trans (hpow4.trans h7)).trans Nat.lt_two_pow_self.le
  exact hconst_le_tower.trans
    ((tower_mono_right 3 harg).trans (tower_mono_left (by decide : 3 ≤ 5) _))

/-- **Unconditional `g = 0` Slice of Alpöge's `ClassGroupTorsionWith` Across All Degrees `d` and All `l ≥ 1`**:
Settles `ClassGroupTorsionWith (fun d l g => fiveExponentialsConstant ((d + 1) * l) g)` at `g = 0`
for **every** degree `d : ℕ`, **every** torsion exponent `l ≥ 1`, and **every** number field `K`
with `Module.finrank ℚ K = d`. -/
theorem alpoge_classGroup_torsion_at_zero_proved :
    ∀ d l : ℕ, 0 < l →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
        (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
          (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) 0 : ℝ) * |(NumberField.discr K : ℝ)| ^ (1 / ((0 : ℝ) + 1)) := by
  intro d l hl K _ _ hfin
  subst hfin
  have htors : (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
      (NumberField.classNumber K : ℝ) := by
    exact_mod_cast torsion_card_le_classNumber K l
  have hcn := classNumber_le_minkowski_dedekind_subpoly K (k := 1) Nat.one_pos
  have hexp : (1 / 2 + 1 / (2 * ((1 : ℕ) : ℝ))) = 1 / ((0 : ℝ) + 1) := by norm_num
  rw [hexp] at hcn
  have hC : (minkowskiDedekindConst (Module.finrank ℚ K) 1 : ℝ) ≤
      (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
        ((Module.finrank ℚ K + 1) * l) 0 : ℝ) := by
    exact_mod_cast minkowskiDedekindConst_one_le_fiveExponentials_zero (Module.finrank ℚ K) l hl
  exact htors.trans (hcn.trans (mul_le_mul_of_nonneg_right hC (by positivity)))

/-! ## Section 4: Exact Prescribed-Constant Composite-to-Prime Torsion Equivalence (`d ≥ 2`, `p.Prime`, `g ≥ 1`) -/

lemma tower_succ_eq_tower_two_pow (h x : ℕ) :
    AbcStatement.tower (h + 1) x = AbcStatement.tower h (2 ^ x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change 2 ^ AbcStatement.tower (h + 1) x = 2 ^ AbcStatement.tower h (2 ^ x)
    rw [ih]

lemma two_mul_tower_le_tower_succ {h : ℕ} (hh : 1 ≤ h) (x : ℕ) :
    2 * AbcStatement.tower h x ≤ AbcStatement.tower h (x + 1) := by
  induction hh with
  | refl =>
    dsimp [AbcStatement.tower]
    rw [pow_succ']
  | @step m hm ih =>
    have hpos : 1 ≤ AbcStatement.tower m x := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm) with ⟨k, rfl⟩
      exact one_le_tower_succ k x
    have hexp : AbcStatement.tower m x + 1 ≤ AbcStatement.tower m (x + 1) := by
      have h2 : AbcStatement.tower m x + 1 ≤ 2 * AbcStatement.tower m x := by
        rw [two_mul]
        exact Nat.add_le_add_left hpos _
      exact h2.trans ih
    change 2 * 2 ^ AbcStatement.tower m x ≤ 2 ^ AbcStatement.tower m (x + 1)
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hexp

lemma tower_five_sq_le_tower_five_succ (x : ℕ) :
    (AbcStatement.tower 5 x) ^ 2 ≤ AbcStatement.tower 5 (x + 1) := by
  change (2 ^ AbcStatement.tower 4 x) ^ 2 ≤ 2 ^ AbcStatement.tower 4 (x + 1)
  rw [← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right (by decide) (two_mul_tower_le_tower_succ (by decide) x)

lemma fiveExponentialsConstant_mono_left {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (g : ℕ) :
    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant n₁ g ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant n₂ g := by
  refine tower_mono_right 5 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
  exact Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 4) 4)

/-- For every `d, g : ℕ` and every composite exponent `l ≥ 4`, squaring
`fiveExponentialsConstant ((d + 1) * (l / 2)) (2 * g + 1)` remains bounded by Alpöge's exact
prescribed constant `fiveExponentialsConstant ((d + 1) * l) g`. -/
theorem fiveExponentialsConstant_sq_double_shift_le (d g : ℕ) {l : ℕ} (hl : 4 ≤ l) :
    (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
      ((d + 1) * (l / 2)) (2 * g + 1)) ^ 2 ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
        ((d + 1) * l) g := by
  let u := (d + 1) * (l / 2) + 4
  let X := 2 ^ (7 * u ^ 4) * (2 * g + 1 + 1) ^ 6
  let Y := 2 ^ (7 * ((d + 1) * l + 4) ^ 4) * (g + 1) ^ 6
  have hsq : (AbcStatement.tower 5 X) ^ 2 ≤ AbcStatement.tower 5 (X + 1) :=
    tower_five_sq_le_tower_five_succ X
  suffices hXY : X + 1 ≤ Y by
    exact hsq.trans (tower_mono_right 5 hXY)
  have hX_rew : X = 2 ^ (7 * u ^ 4 + 6) * (g + 1) ^ 6 := by
    dsimp [X]
    have hg_eq : (2 * g + 1 + 1) ^ 6 = 2 ^ 6 * (g + 1) ^ 6 := by
      have : 2 * g + 1 + 1 = 2 * (g + 1) := by omega
      rw [this, mul_pow]
    rw [hg_eq, ← mul_assoc, ← pow_add]
  have hl_half : l / 2 + 2 ≤ l := by
    have h1 : 2 ≤ l / 2 := by omega
    have h2 : 2 * (l / 2) ≤ l := Nat.mul_div_le l 2
    omega
  have hu_lt : u + 1 ≤ (d + 1) * l + 4 := by
    have hmul : (d + 1) * (l / 2 + 2) ≤ (d + 1) * l := Nat.mul_le_mul_left (d + 1) hl_half
    have hexpand : (d + 1) * (l / 2) + 2 ≤ (d + 1) * (l / 2 + 2) := by
      have : (d + 1) * (l / 2 + 2) = (d + 1) * (l / 2) + 2 * (d + 1) := by ring
      omega
    have h1 := hexpand.trans hmul
    dsimp [u]
    omega
  have hpow4 : u ^ 4 + 1 ≤ ((d + 1) * l + 4) ^ 4 := by
    have hstep : u ^ 4 + 1 ≤ (u + 1) ^ 4 := by
      have hring : (u + 1) ^ 4 = u ^ 4 + 1 + (4 * u ^ 3 + 6 * u ^ 2 + 4 * u) := by ring
      rw [hring]
      exact Nat.le_add_right _ _
    exact hstep.trans (Nat.pow_le_pow_left hu_lt 4)
  have hexp : (7 * u ^ 4 + 6) + 1 ≤ 7 * ((d + 1) * l + 4) ^ 4 := by
    have h7 := Nat.mul_le_mul_left 7 hpow4
    have h7eq : 7 * (u ^ 4 + 1) = (7 * u ^ 4 + 6) + 1 := by ring
    rwa [h7eq] at h7
  have h2X_le_Y : 2 * X ≤ Y := by
    rw [hX_rew]
    dsimp [Y]
    have hpow2 : 2 * 2 ^ (7 * u ^ 4 + 6) ≤ 2 ^ (7 * ((d + 1) * l + 4) ^ 4) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) hexp
    calc
      2 * (2 ^ (7 * u ^ 4 + 6) * (g + 1) ^ 6)
        = (2 * 2 ^ (7 * u ^ 4 + 6)) * (g + 1) ^ 6 := (mul_assoc 2 _ _).symm
      _ ≤ 2 ^ (7 * ((d + 1) * l + 4) ^ 4) * (g + 1) ^ 6 :=
          Nat.mul_le_mul_right _ hpow2
  have hX_pos : 1 ≤ X := by
    rw [hX_rew]
    exact Nat.mul_pos (pow_pos (by decide) _) (pow_pos (Nat.succ_pos g) 6)
  calc
    X + 1 ≤ X + X := Nat.add_le_add_left hX_pos X
    _ = 2 * X := (two_mul X).symm
    _ ≤ Y := h2X_le_Y

/-- For all `d ≤ g` and `l ≤ g`, `fiveExponentialsConstant ((d + 1) * l) g ≤ towerConst g`. -/
theorem fiveExponentialsConstant_le_towerConst {d l g : ℕ} (hd : d ≤ g) (hl : l ≤ g) :
    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
      ((d + 1) * l) g ≤
      ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g := by
  unfold ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst
  rw [tower_succ_eq_tower_two_pow 5 ((g + 2) ^ 27)]
  refine tower_mono_right 5 ?_
  have hg_pow : (g + 1) ^ 6 ≤ 2 ^ (6 * (g + 1)) := by
    calc
      (g + 1) ^ 6 ≤ (2 ^ (g + 1)) ^ 6 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6
      _ = 2 ^ (6 * (g + 1)) := by rw [← pow_mul, mul_comm]
  let w := g + 2
  have hw2 : 2 ≤ w := by dsimp [w]; omega
  have hdl_le : (d + 1) * l + 4 ≤ w ^ 2 := by
    have h1 : (d + 1) * l ≤ (g + 1) * g := Nat.mul_le_mul (by omega) hl
    dsimp [w]
    nlinarith
  have hdl_pow4 : ((d + 1) * l + 4) ^ 4 ≤ w ^ 8 := by
    calc
      ((d + 1) * l + 4) ^ 4 ≤ (w ^ 2) ^ 4 := Nat.pow_le_pow_left hdl_le 4
      _ = w ^ 8 := by rw [← pow_mul]
  have hw3 : 8 ≤ w ^ 3 := by
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ w ^ 3 := Nat.pow_le_pow_left hw2 3
  have hterm1 : 7 * ((d + 1) * l + 4) ^ 4 ≤ w ^ 11 := by
    calc
      7 * ((d + 1) * l + 4) ^ 4 ≤ w ^ 3 * w ^ 8 :=
        Nat.mul_le_mul (by omega) hdl_pow4
      _ = w ^ 11 := by rw [← pow_add]
  have hterm2 : 6 * (g + 1) ≤ w ^ 11 := by
    have h6w : 6 * (g + 1) ≤ w ^ 3 * w := by
      have : 6 * (g + 1) ≤ 8 * w := by dsimp [w]; omega
      exact this.trans (Nat.mul_le_mul_right w hw3)
    calc
      6 * (g + 1) ≤ w ^ 4 := by simpa [pow_succ] using h6w
      _ ≤ w ^ 11 := Nat.pow_le_pow_right (by omega) (by decide)
  have hexp_total : 7 * ((d + 1) * l + 4) ^ 4 + 6 * (g + 1) ≤ w ^ 27 := by
    calc
      7 * ((d + 1) * l + 4) ^ 4 + 6 * (g + 1)
        ≤ w ^ 11 + w ^ 11 := Nat.add_le_add hterm1 hterm2
      _ = 2 * w ^ 11 := by omega
      _ ≤ w * w ^ 11 := Nat.mul_le_mul_right _ hw2
      _ = w ^ 12 := by ring
      _ ≤ w ^ 27 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    2 ^ (7 * ((d + 1) * l + 4) ^ 4) * (g + 1) ^ 6
      ≤ 2 ^ (7 * ((d + 1) * l + 4) ^ 4) * 2 ^ (6 * (g + 1)) :=
        Nat.mul_le_mul_left _ hg_pow
    _ = 2 ^ (7 * ((d + 1) * l + 4) ^ 4 + 6 * (g + 1)) := by rw [← pow_add]
    _ ≤ 2 ^ (w ^ 27) := Nat.pow_le_pow_right (by decide) hexp_total

/-- In any finite commutative group `G`, `#G[p * m] ≤ #G[p] * #G[m]`. -/
theorem card_torsion_mul_le (G : Type*) [CommGroup G] [Finite G] (p m : ℕ) :
    Nat.card {c : G // c ^ (p * m) = 1} ≤
      Nat.card {c : G // c ^ p = 1} * Nat.card {c : G // c ^ m = 1} := by
  let _ : Fintype G := Fintype.ofFinite G
  let T_pm := {c : G // c ^ (p * m) = 1}
  let T_p := {c : G // c ^ p = 1}
  let T_m := {c : G // c ^ m = 1}
  let _ : Fintype T_pm := Fintype.ofFinite T_pm
  let _ : Fintype T_p := Fintype.ofFinite T_p
  let _ : Fintype T_m := Fintype.ofFinite T_m
  let ψ : T_pm → T_m := fun x => ⟨x.1 ^ p, by rw [← pow_mul]; exact x.2⟩
  have hsum :
      Fintype.card T_pm =
        ∑ y ∈ (Finset.univ : Finset T_m),
          (Finset.univ.filter (fun x : T_pm => ψ x = y)).card := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := ψ) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simpa using this
  have hfib : ∀ y ∈ (Finset.univ : Finset T_m),
      (Finset.univ.filter (fun x : T_pm => ψ x = y)).card ≤ Fintype.card T_p := by
    intro y _
    let Fib : Finset T_pm := Finset.univ.filter (fun x : T_pm => ψ x = y)
    by_cases hne : Fib.Nonempty
    · let x₀ : T_pm := hne.choose
      have hx₀ : ψ x₀ = y := (Finset.mem_filter.mp hne.choose_spec).2
      let f : ↥Fib → T_p := fun x =>
        ⟨x.1.1 * x₀.1⁻¹, by
          have hx : x.1.1 ^ p = y.1 :=
            congrArg Subtype.val (Finset.mem_filter.mp x.2).2
          have hx0 : x₀.1 ^ p = y.1 := congrArg Subtype.val hx₀
          rw [mul_pow, inv_pow, hx, hx0, mul_inv_cancel]⟩
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ hEq
        have hmul : x₁.1.1 * x₀.1⁻¹ = x₂.1.1 * x₀.1⁻¹ :=
          congrArg (fun z : T_p => z.1) hEq
        exact Subtype.ext (Subtype.ext (mul_right_cancel hmul))
      rw [← Fintype.card_coe Fib]
      exact Fintype.card_le_of_injective f hf_inj
    · change Fib.card ≤ Fintype.card T_p
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum]
  calc
    (∑ y ∈ (Finset.univ : Finset T_m),
        (Finset.univ.filter (fun x : T_pm => ψ x = y)).card)
      ≤ ∑ _y ∈ (Finset.univ : Finset T_m), Fintype.card T_p := Finset.sum_le_sum hfib
    _ = Fintype.card T_m * Fintype.card T_p := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Fintype.card T_p * Fintype.card T_m := mul_comm _ _

/-- Prime-exponent, higher-degree (`d ≥ 2`, `p.Prime`, `g ≥ 1`) core of Alpöge's prescribed
five-exponentials class-group torsion bound. -/
def PrimeExponentHighDegreeClassGroupTorsion : Prop :=
  ∀ d p g : ℕ, 2 ≤ d → p.Prime → 1 ≤ g →
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) ≤
        (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
          ((d + 1) * p) g : ℝ) * |(NumberField.discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

/-- **Exact Prescribed-Constant Composite-to-Prime Torsion Equivalence**:
Without introducing any unspecified existential constant, Alpöge's prime-exponent `d ≥ 2`, `g ≥ 1`
bound `PrimeExponentHighDegreeClassGroupTorsion` is logically **equivalent** (`↔`) to **both**
full `ClassGroupTorsionWith` clauses of `ClassGroupsAndFieldsStatement` across all degrees `d`,
all composite and prime exponents `l ≥ 1`, and all `g ≥ 0` (for `fiveExponentialsConstant` and
`towerConst` simultaneously). -/
theorem alpoge_prescribed_constant_prime_torsion_equivalence :
    PrimeExponentHighDegreeClassGroupTorsion ↔
      (Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
        (fun d l g =>
          ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
            ((d + 1) * l) g) ∧
       CountingFields.ClassGroupTorsionWith
         ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst) := by
  constructor
  · intro hPrime
    have hFive :
        Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith
          (fun d l g =>
            ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
              ((d + 1) * l) g) := by
      intro d l
      induction l using Nat.strong_induction_on with
      | h l ih =>
        intro g hl K _ _ hfin
        by_cases hd1 : d ≤ 1
        · exact alpoge_classGroup_torsion_degree_le_one_proved.1 d l g hd1 hl K hfin
        · have hd2 : 2 ≤ d := by omega
          by_cases hl1 : l = 1
          · subst hl1
            have hcard1 : Nat.card {c : ClassGroup (𝓞 K) // c ^ 1 = 1} = 1 := by
              let _ : Unique {c : ClassGroup (𝓞 K) // c ^ 1 = 1} :=
                { default := ⟨1, one_pow 1⟩
                  uniq := fun x => Subtype.ext (by
                    have hx := x.2
                    rw [pow_one] at hx
                    exact hx) }
              exact Nat.card_unique
            have hC1 : (1 : ℝ) ≤
                (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                  ((d + 1) * 1) g : ℝ) := by
              exact_mod_cast (one_le_tower_succ 4 _)
            have hdiscr1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by
              refine Real.one_le_rpow ?_ (by positivity)
              rw [← Int.cast_abs]
              exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
            rw [hcard1, Nat.cast_one]
            calc
              (1 : ℝ) = 1 * 1 := by norm_num
              _ ≤ (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                    ((d + 1) * 1) g : ℝ) *
                  |(NumberField.discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) :=
                  mul_le_mul hC1 hdiscr1 zero_le_one (by linarith)
          · by_cases hl_prime : l.Prime
            · by_cases hg0 : g = 0
              · subst hg0
                have hz := alpoge_classGroup_torsion_at_zero_proved d l hl K hfin
                rwa [Nat.cast_zero]
              · exact hPrime d l g hd2 hl_prime (by omega) K hfin
            · have hl4 : 4 ≤ l := by
                by_contra hlt
                interval_cases l
                · exact hl1 rfl
                · exact hl_prime Nat.prime_two
                · exact hl_prime Nat.prime_three
              let p := l.minFac
              have hp_prime : p.Prime := Nat.minFac_prime hl1
              have hp_dvd : p ∣ l := Nat.minFac_dvd l
              let m := l / p
              have hpm : p * m = l := Nat.mul_div_cancel' hp_dvd
              have hm_ge_two : 2 ≤ m := by
                by_contra hm_lt
                have hm_le : m ≤ 1 := by omega
                interval_cases m
                · omega
                · rw [mul_one] at hpm
                  exact hl_prime (hpm ▸ hp_prime)
              have hp_ge_two : 2 ≤ p := hp_prime.two_le
              have hp_lt_l : p < l := by
                calc
                  p = p * 1 := (mul_one p).symm
                  _ < p * m := Nat.mul_lt_mul_of_pos_left hm_ge_two hp_prime.pos
                  _ = l := hpm
              have hm_lt_l : m < l := by
                calc
                  m = 1 * m := (one_mul m).symm
                  _ < p * m := Nat.mul_lt_mul_of_pos_right hp_prime.one_lt (by omega)
                  _ = l := hpm
              have hp_le_half : p ≤ l / 2 := by
                have : 2 * p ≤ l := by nlinarith
                omega
              have hm_le_half : m ≤ l / 2 := by
                have : 2 * m ≤ l := by nlinarith
                omega
              let g' := 2 * g + 1
              have h_p := ih p hp_lt_l g' hp_prime.pos K hfin
              have h_m := ih m hm_lt_l g' (by omega) K hfin
              have hgrp :
                  (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
                    (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) *
                      (Nat.card {c : ClassGroup (𝓞 K) // c ^ m = 1} : ℝ) := by
                rw [← hpm]
                exact_mod_cast card_torsion_mul_le (ClassGroup (𝓞 K)) p m
              have hCp :
                  ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                    ((d + 1) * p) g' ≤
                  ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                    ((d + 1) * (l / 2)) g' :=
                fiveExponentialsConstant_mono_left (Nat.mul_le_mul_left _ hp_le_half) g'
              have hCm :
                  ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                    ((d + 1) * m) g' ≤
                  ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                    ((d + 1) * (l / 2)) g' :=
                fiveExponentialsConstant_mono_left (Nat.mul_le_mul_left _ hm_le_half) g'
              have hC_prod :
                  ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                      ((d + 1) * p) g' : ℝ) *
                    (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                      ((d + 1) * m) g' : ℝ)) ≤
                  (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                    ((d + 1) * l) g : ℝ) := by
                have hnat :
                    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                      ((d + 1) * p) g' *
                    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                      ((d + 1) * m) g' ≤
                    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                      ((d + 1) * l) g := by
                  calc
                    ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * p) g' *
                      ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * m) g'
                      ≤ (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                          ((d + 1) * (l / 2)) g') ^ 2 := by
                          rw [sq]
                          exact Nat.mul_le_mul hCp hCm
                    _ ≤ ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                          ((d + 1) * l) g :=
                          fiveExponentialsConstant_sq_double_shift_le d g hl4
                exact_mod_cast hnat
              have hexp_sum :
                  |(NumberField.discr K : ℝ)| ^ (1 / (g' + 1 : ℝ)) *
                    |(NumberField.discr K : ℝ)| ^ (1 / (g' + 1 : ℝ)) =
                  |(NumberField.discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by
                rw [← Real.rpow_add (by
                  have := Int.one_le_abs (NumberField.discr_ne_zero K)
                  have h1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
                    rw [← Int.cast_abs]; exact_mod_cast this
                  linarith)]
                congr 1
                dsimp [g']
                have hg1_ne : ((g : ℝ) + 1) ≠ 0 := by positivity
                push_cast
                field_simp [hg1_ne]
                ring
              calc
                (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ)
                  ≤ (Nat.card {c : ClassGroup (𝓞 K) // c ^ p = 1} : ℝ) *
                      (Nat.card {c : ClassGroup (𝓞 K) // c ^ m = 1} : ℝ) := hgrp
                _ ≤ ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * p) g' : ℝ) *
                      |(NumberField.discr K : ℝ)| ^ (1 / (g' + 1 : ℝ))) *
                    ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * m) g' : ℝ) *
                      |(NumberField.discr K : ℝ)| ^ (1 / (g' + 1 : ℝ))) :=
                      mul_le_mul h_p h_m (by positivity) (by positivity)
                _ = ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * p) g' : ℝ) *
                      (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * m) g' : ℝ)) *
                    (|(NumberField.discr K : ℝ)| ^ (1 / (g' + 1 : ℝ)) *
                      |(NumberField.discr K : ℝ)| ^ (1 / (g' + 1 : ℝ))) := by ring
                _ = ((ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * p) g' : ℝ) *
                      (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                        ((d + 1) * m) g' : ℝ)) *
                    |(NumberField.discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) := by rw [hexp_sum]
                _ ≤ (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
                      ((d + 1) * l) g : ℝ) *
                    |(NumberField.discr K : ℝ)| ^ (1 / (g + 1 : ℝ)) :=
                      mul_le_mul_of_nonneg_right hC_prod (by positivity)
    refine ⟨hFive, ?_⟩
    intro g l hl hlg K _ _ hd_le
    have h1 := hFive (Module.finrank ℚ K) l g hl K rfl
    have hC_le :
        (ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant
          ((Module.finrank ℚ K + 1) * l) g : ℝ) ≤
        (ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst g : ℝ) := by
      exact_mod_cast fiveExponentialsConstant_le_towerConst hd_le hlg
    simpa only [Nat.cast_add, Nat.cast_one] using
      h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
  · rintro ⟨hFive, _⟩ d p g _ hp _ K _ _ hfin
    exact hFive d p g hp.pos K hfin

end TruthMines.ClassGroupsMinkowskiTorsionAndQuadraticCounts
