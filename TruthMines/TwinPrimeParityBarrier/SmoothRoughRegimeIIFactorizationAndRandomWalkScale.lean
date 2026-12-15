module

public import TruthMines.TwinPrimeParityBarrier.CrossingModulusInjectivityAndMeanSquareTwoPoint

/-!
# Smooth/Rough Factorization of Regime-II Weights, Three-Prime Sign-Reversal Obstruction, All-Positive Collar Convolution, and Random-Walk $N^{61/100}$ Power-Saving Calibration

This module establishes four unconditional structural results sharpening the analysis of both core
analytic bottlenecks in `CrossingModulusInjectivityAndMeanSquareTwoPoint.lean`:

1. **Exact Smooth/Rough Multiplicative Factorization of `hyperbolaRegimeI` and
   `oddHyperbolaRegimeII` (`hyperbolaRegimeI_eq_sign_mul_smoothPart`,
   `oddHyperbolaRegimeII_eq_sign_mul_smoothPart`, `crossingCollarRoughPartSlice_eq_smoothWeight_sum`)**:
   For every nonzero `k : ℕ`, writing `k = smoothPart z k * roughPart z k` factors out the rough
   parity `(-1) ^ roughOmega z k` completely:
   - `hyperbolaRegimeI z E₀ k = (-1) ^ roughOmega z k * hyperbolaRegimeI z E₀ (smoothPart z k)`
   - `oddHyperbolaRegimeII z E₀ k = (-1) ^ roughOmega z k * oddHyperbolaRegimeII z E₀ (smoothPart z k)`
     (for all odd `k` and `1 ≤ E₀`).
   Consequently, on every slice `k ∈ {1, 2, 3}`, the Regime-II weight decouples completely from the
   `z`-rough prime factors of `p + 2`.

2. **Exact Smooth-Modulus Weight Evaluations & Three-Prime Sign-Reversal Obstruction
   (`oddHyperbolaRegimeII_prime_of_mem_Ioo`, `oddHyperbolaRegimeII_mul_primes_eq_zero_of_split`,
   `oddHyperbolaRegimeII_mul_primes_eq_one_of_le`, `oddHyperbolaRegimeII_mul_three_primes_eq_neg_two`,
   `oddHyperbolaRegimeII_105_at_11_13`)**:
   Evaluates `ρ_II(z, E₀, S) = oddHyperbolaRegimeII z E₀ S` in closed form on prime and semiprime
   smooth parts (`+1` on collar primes `q ∈ (E₀, z)`, `0` on mixed-collar semiprimes `p₁ ≤ E₀ < p₂`,
   `+1` on sub-cutoff semiprimes `p₁ < p₂ ≤ E₀ < p₁ * p₂`), and proves that for every odd prime
   triple `p₁ < p₂ < p₃ ≤ E₀` with `E₀ < p₁ * p₂` and `p₃ < z` (concretely `S = 3 * 5 * 7 = 105` at
   `E₀ = 11, z = 13`, even inside `E₀ < S ≤ E₀^2`), `oddHyperbolaRegimeII z E₀ S = -2 < 0` —
   establishing a formal obstruction against any naive sign-positivity drop on `R₁` or `R₃`.

3. **All-Positive Finite Dirichlet Convolution `collarSiftedLiouville = λ * 1_{Sqfree(P, q)}` &
   Universal Fractional-Power Prefix-Cutoff Lower Bound
   (`collarSiftedLiouville_eq_sum_collarSqfreeDivisors`, `lt_regimeIIPrefixCutoff_succ_pow_of_squarefree`)**:
   Proves that for every nonzero `m : ℕ`, `collarSiftedLiouville P q m` is the unweighted convolution
   of `liouvilleSign` over squarefree divisors supported in `oddPrimesIoo P q`, and that every
   squarefree prefix `d` satisfies `E₀ < (regimeIIPrefixCutoff E₀ d + 1) ^ (d.primeFactors.card + 1)`.

4. **Outer-Variable `U₂ ≤ √N` Localization & Random-Walk $N^{61/100}$ Power-Saving Calibration on
   `weightedLongInnerTwoPointSqSum` (`concreteU₂_sq_le_of_mem_subBVLongInnerFineBoxes`,
   `eventually_subBV_randomWalk_weightedTwoPointSqSum_le_rpow61`)**:
   Proves `(concreteU₂ N b)^2 ≤ N` across 100% of `subBVLongInnerFineBoxes N` and shows that under
   any polylogarithmically-relaxed square-root cancellation bound `(∑_{m ∈ P} λ(m) λ(m + 2 h))^2 ≤
   C_rw * (1 + log N)^B * (ΔV_b / e)`, `weightedLongInnerTwoPointSqSum` itself achieves an
   **$N^{39/100}$ polynomial power saving** (`≤ C_rw * N^{61/100} ≤ N / (1 + log N)^21`). Routing
   through `eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq` adds `N / (1 + log N)^21` inside
   the fourth root (giving `O(N / (1 + log N)^{9/4}) = o(W)` on the Type-II off-diagonal);
   `BilinearR1R2CollapseAndLiteratureSieveBridge.lean` replaces that polylogarithmic clamp by the
   `10/100 < 14/100` sub-BV polynomial gap to prove `|vaughanTypeIISmoothBoxFiberSum| ≤ N^{199/200}`
   and connects the corollary below to `IsOddSplitWellFactorable J`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Smooth/Rough Multiplicative Factorization of `hyperbolaRegimeI` and `oddHyperbolaRegimeII` -/

private lemma liouvilleSign_list_prod_primes :
    ∀ L : List ℕ, (∀ p ∈ L, Nat.Prime p) →
      L.prod ≠ 0 ∧ liouvilleSign L.prod = (-1 : ℤ) ^ L.length
  | [], _ => ⟨by decide, by simp [liouvilleSign, bigOmega]⟩
  | q :: t, hall => by
    have hq : Nat.Prime q := hall q List.mem_cons_self
    rcases liouvilleSign_list_prod_primes t (fun p hp => hall p (List.mem_cons_of_mem q hp)) with
      ⟨ht_ne, ht_eq⟩
    refine ⟨Nat.mul_ne_zero hq.ne_zero ht_ne, ?_⟩
    simp only [List.prod_cons, List.length_cons]
    rw [liouvilleSign_prime_mul hq ht_ne, ht_eq, pow_succ]
    ring

/-- For every `z, k : ℕ`, `roughPart z k ≠ 0` and `liouvilleSign (roughPart z k) = (-1) ^ roughOmega z k`. -/
theorem liouvilleSign_roughPart_eq_pow_roughOmega (z k : ℕ) :
    roughPart z k ≠ 0 ∧ liouvilleSign (roughPart z k) = (-1 : ℤ) ^ roughOmega z k := by
  unfold roughPart roughOmega
  refine liouvilleSign_list_prod_primes _ fun p hp => ?_
  exact Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1

/-- For every nonzero `k : ℕ`, `smoothPart z k ≠ 0`, every prime divisor of `smoothPart z k` is `< z`,
`roughOmega z (smoothPart z k) = 0`, and `smoothPart z (smoothPart z k) = smoothPart z k`. -/
theorem smoothPart_idempotent_and_roughOmega_zero (z : ℕ) {k : ℕ} (hk : k ≠ 0) :
    smoothPart z k ≠ 0 ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ smoothPart z k → p < z) ∧
      roughOmega z (smoothPart z k) = 0 ∧
      smoothPart z (smoothPart z k) = smoothPart z k := by
  have hprod := smoothPart_mul_roughPart z hk
  have hsm_ne : smoothPart z k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact hk hprod.symm
  have hall_lt : ∀ p : ℕ, Nat.Prime p → p ∣ smoothPart z k → p < z := by
    intro p hp hpdvd
    unfold smoothPart at hpdvd
    have hmem_ex : ∀ {L : List ℕ}, p ∣ L.prod → ∃ a ∈ L, p ∣ a := by
      intro L
      induction L with
      | nil => intro hd; exact absurd hd hp.not_dvd_one
      | cons a t ih =>
        intro hd
        rw [List.prod_cons] at hd
        rcases hp.dvd_mul.mp hd with hpa | hpt
        · exact ⟨a, List.mem_cons_self, hpa⟩
        · rcases ih hpt with ⟨b, hb, hpb⟩
          exact ⟨b, List.mem_cons_of_mem a hb, hpb⟩
    rcases hmem_ex hpdvd with ⟨a, ha_mem, hpa⟩
    rcases List.mem_filter.mp ha_mem with ⟨ha_fac, ha_lt⟩
    have ha_pr : Nat.Prime a := Nat.prime_of_mem_primeFactorsList ha_fac
    have heq_pa : p = a := ((ha_pr.dvd_iff_eq hp.ne_one).mp hpa).symm
    have ha_lt_z : a < z := by simpa using ha_lt
    omega
  have hω0 : roughOmega z (smoothPart z k) = 0 := by
    unfold roughOmega
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    have hp_lt := hall_lt p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)
    simp [show ¬ (z ≤ p) by omega]
  have hr1 : roughPart z (smoothPart z k) = 1 := by
    unfold roughPart
    have hnil : (smoothPart z k).primeFactorsList.filter (fun p => decide (z ≤ p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hp_lt := hall_lt p (Nat.prime_of_mem_primeFactorsList hp)
        (Nat.dvd_of_mem_primeFactorsList hp)
      simp [show ¬ (z ≤ p) by omega]
    rw [hnil]; rfl
  have hidem : smoothPart z (smoothPart z k) = smoothPart z k := by
    have hm := smoothPart_mul_roughPart z hsm_ne
    rwa [hr1, mul_one] at hm
  exact ⟨hsm_ne, hall_lt, hω0, hidem⟩

/-- The `< z`-smooth squarefree divisors of `k ≠ 0` coincide identically with those of `smoothPart z k`. -/
theorem smoothSqfreeDivisors_eq_smoothPart (z : ℕ) {k : ℕ} (hk : k ≠ 0) :
    smoothSqfreeDivisors z k = smoothSqfreeDivisors z (smoothPart z k) := by
  classical
  have hsm_ne : smoothPart z k ≠ 0 := (smoothPart_idempotent_and_roughOmega_zero z hk).1
  ext e
  simp only [smoothSqfreeDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hek, _⟩, hsq, hlt⟩
    exact ⟨⟨dvd_smoothPart_of_smooth_dvd hk hek hlt, hsm_ne⟩, hsq, hlt⟩
  · rintro ⟨⟨hes, _⟩, hsq, hlt⟩
    have hsm_dvd : smoothPart z k ∣ k := ⟨roughPart z k, (smoothPart_mul_roughPart z hk).symm⟩
    exact ⟨⟨dvd_trans hes hsm_dvd, hk⟩, hsq, hlt⟩

/-- **Exact Smooth/Rough Multiplicative Factorization of `hyperbolaRegimeI`**:
For every nonzero `k : ℕ`,
`hyperbolaRegimeI z E₀ k = (-1) ^ roughOmega z k * hyperbolaRegimeI z E₀ (smoothPart z k)`. -/
theorem hyperbolaRegimeI_eq_sign_mul_smoothPart
    (z E₀ : ℕ) {k : ℕ} (hk : k ≠ 0) :
    hyperbolaRegimeI z E₀ k =
      (-1 : ℤ) ^ roughOmega z k * hyperbolaRegimeI z E₀ (smoothPart z k) := by
  classical
  set S := smoothPart z k
  set r := roughPart z k
  have hSr : S * r = k := smoothPart_mul_roughPart z hk
  have hS_ne : S ≠ 0 := (smoothPart_idempotent_and_roughOmega_zero z hk).1
  rcases liouvilleSign_roughPart_eq_pow_roughOmega z k with ⟨hr_ne, hr_sign⟩
  unfold hyperbolaRegimeI
  rw [smoothSqfreeDivisors_eq_smoothPart z hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases Finset.mem_filter.mp he with ⟨he_sm, _⟩
  unfold smoothSqfreeDivisors at he_sm
  have he_dvd_S : e ∣ S := (Nat.mem_divisors.mp (Finset.mem_filter.mp he_sm).1).1
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_S (Nat.pos_of_ne_zero hS_ne)
  have hdiv_eq : k / e = (S / e) * r := by
    have hmul : e * ((S / e) * r) = k := by
      rw [← mul_assoc, Nat.mul_div_cancel' he_dvd_S, hSr]
    rw [← hmul, Nat.mul_div_right _ he_pos]
  have hSe_ne : S / e ≠ 0 := by
    intro h0
    have := Nat.mul_div_cancel' he_dvd_S
    rw [h0, mul_zero] at this
    exact hS_ne this.symm
  rw [hdiv_eq, liouvilleSign_mul hSe_ne hr_ne, hr_sign, mul_comm]

/-- **Exact Smooth/Rough Multiplicative Factorization of `oddHyperbolaRegimeII`**:
For every odd `k` (`k % 2 = 1`) and `1 ≤ E₀`,
`oddHyperbolaRegimeII z E₀ k = (-1) ^ roughOmega z k * oddHyperbolaRegimeII z E₀ (smoothPart z k)`. -/
theorem oddHyperbolaRegimeII_eq_sign_mul_smoothPart
    (z : ℕ) {E₀ k : ℕ} (hk_odd : k % 2 = 1) (hE₀ : 1 ≤ E₀) :
    oddHyperbolaRegimeII z E₀ k =
      (-1 : ℤ) ^ roughOmega z k * oddHyperbolaRegimeII z E₀ (smoothPart z k) := by
  have hk_ne : k ≠ 0 := by omega
  rcases smoothPart_idempotent_and_roughOmega_zero z hk_ne with ⟨hS_ne, _, _, hS_idem⟩
  have hSr : smoothPart z k * roughPart z k = k := smoothPart_mul_roughPart z hk_ne
  have hS_odd : smoothPart z k % 2 = 1 := by
    have hmod := congrArg (· % 2) hSr
    rw [Nat.mul_mod, hk_odd] at hmod
    rcases Nat.mod_two_eq_zero_or_one (smoothPart z k) with h0 | h1
    · rw [h0, zero_mul, Nat.zero_mod] at hmod; omega
    · exact h1
  by_cases hle : smoothPart z k ≤ E₀
  · rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le hk_ne hle]
    have hle_S : smoothPart z (smoothPart z k) ≤ E₀ := by rwa [hS_idem]
    rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le hS_ne hle_S, mul_zero]
  · have hgt : E₀ < smoothPart z k := not_le.mp hle
    have hgt_S : E₀ < smoothPart z (smoothPart z k) := by rwa [hS_idem]
    rw [oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hk_odd hE₀ hgt,
      oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hS_odd hE₀ hgt_S,
      hyperbolaRegimeI_eq_sign_mul_smoothPart z E₀ hk_ne]
    ring

/-- **Decoupled Smooth-Weight Formula for `crossingCollarRoughPartSlice k` (`1 ≤ k`, `2 ≤ D`)**:
On every slice `k ≥ 1`, `crossingCollarRoughPartSlice k z E₀ D N` equals `(-1)^k` times the sum
over primes `p ∈ (D, N]` with `roughOmega z (p + 2) = k` and `E₀ < smoothPart z (p + 2)` of the
pure smooth-modulus weight `oddHyperbolaRegimeII z E₀ (smoothPart z (p + 2))`. -/
theorem crossingCollarRoughPartSlice_eq_smoothWeight_sum
    {k z E₀ D : ℕ} (hk : 1 ≤ k) (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) (N : ℕ) :
    crossingCollarRoughPartSlice k z E₀ D N =
      (-1 : ℝ) ^ k *
        ∑ p ∈ (Finset.Ioc D N).filter
            (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k ∧ E₀ < smoothPart z (p + 2)),
          (oddHyperbolaRegimeII z E₀ (smoothPart z (p + 2)) : ℝ) := by
  rw [crossingCollarRoughPartSlice_eq_sum_smoothPart_gt hk hz hE₀ N, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr, hω, _⟩
  have hp_gt2 : 2 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
  have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
  have hk_odd : (p + 2) % 2 = 1 := by omega
  rw [oddHyperbolaRegimeII_eq_sign_mul_smoothPart z hk_odd hE₀, hω]
  push_cast; ring

/-! ### Part 2: Exact Prime/Semiprime Evaluations & Three-Prime Sign-Reversal Obstruction -/

/-- Whenever every prime divisor of `S ≠ 0` is `< z`, `smoothPart z S = S`. -/
theorem smoothPart_eq_self_of_lt_z
    {z S : ℕ} (hS : S ≠ 0) (hlt : ∀ p : ℕ, Nat.Prime p → p ∣ S → p < z) :
    smoothPart z S = S := by
  have hr1 : roughPart z S = 1 := by
    unfold roughPart
    have hnil : S.primeFactorsList.filter (fun p => decide (z ≤ p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hp_lt := hlt p (Nat.prime_of_mem_primeFactorsList hp)
        (Nat.dvd_of_mem_primeFactorsList hp)
      simp [show ¬ (z ≤ p) by omega]
    rw [hnil]; rfl
  have hm := smoothPart_mul_roughPart z hS
  rwa [hr1, mul_one] at hm

/-- For any `< z`-smooth squarefree `S ≠ 0`, `smoothSqfreeDivisors z S = S.divisors`. -/
theorem smoothSqfreeDivisors_eq_divisors_of_squarefree
    {z S : ℕ} (hS_sq : Squarefree S) (hlt : ∀ p : ℕ, Nat.Prime p → p ∣ S → p < z) :
    smoothSqfreeDivisors z S = S.divisors := by
  classical
  ext e
  simp only [smoothSqfreeDivisors, Finset.mem_filter, and_iff_left_iff_imp]
  intro he
  have heS : e ∣ S := Nat.dvd_of_mem_divisors he
  exact ⟨hS_sq.squarefree_of_dvd heS, fun p hp hpe => hlt p hp (dvd_trans hpe heS)⟩

private lemma dvd_prime_mul_iff {d p : ℕ} (hp : Nat.Prime p) {m : ℕ} (_hcop : Nat.Coprime p m) :
    d ∣ p * m ↔ d ∣ m ∨ ∃ d' : ℕ, d' ∣ m ∧ d = p * d' := by
  constructor
  · intro hd
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right d p) with hg1 | hgp
    · left
      have hdcop : Nat.Coprime d p := hg1
      rw [mul_comm] at hd
      exact hdcop.dvd_of_dvd_mul_right hd
    · right
      have hpd : p ∣ d := hgp ▸ Nat.gcd_dvd_left d p
      refine ⟨d / p, ?_, (Nat.mul_div_cancel' hpd).symm⟩
      rcases hd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul : p * m = p * ((d / p) * k) := by
        rw [hk, ← mul_assoc, Nat.mul_div_cancel' hpd]
      exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  · rintro (hdm | ⟨d', hd'm, rfl⟩)
    · exact dvd_mul_of_dvd_right hdm p
    · exact mul_dvd_mul_left p hd'm

/-- **Collar-Prime Weight Identity (`oddHyperbolaRegimeII z E₀ q = 1` for odd prime `E₀ < q < z`)**:
Every odd prime `q ∈ (E₀, z)` (`1 ≤ E₀`) carries unit positive Regime-II weight `+1`. -/
theorem oddHyperbolaRegimeII_prime_of_mem_Ioo
    {z E₀ q : ℕ} (hE₀ : 1 ≤ E₀) (hq_pr : Nat.Prime q) (hq_odd : q % 2 = 1)
    (hEq : E₀ < q) (hqz : q < z) :
    oddHyperbolaRegimeII z E₀ q = 1 := by
  classical
  have hlt_q : ∀ p : ℕ, Nat.Prime p → p ∣ q → p < z := fun p hp hpq => by
    have := ((Nat.dvd_prime hq_pr).mp hpq).resolve_left hp.ne_one
    omega
  have hsm : smoothPart z q = q := smoothPart_eq_self_of_lt_z hq_pr.ne_zero hlt_q
  rw [oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hq_odd hE₀ (hsm.symm ▸ hEq)]
  unfold hyperbolaRegimeI
  rw [smoothSqfreeDivisors_eq_divisors_of_squarefree hq_pr.squarefree hlt_q]
  have hfilt : q.divisors.filter (fun e => e ≤ E₀) = {1} := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨heq, _⟩, heE⟩
      rcases (Nat.dvd_prime hq_pr).mp heq with rfl | rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨⟨one_dvd q, hq_pr.ne_zero⟩, hE₀⟩
  rw [hfilt, Finset.sum_singleton, Nat.div_one, liouvilleSign_prime hq_pr]
  norm_num

/-- **Mixed-Collar Semiprime Vanishing (`oddHyperbolaRegimeII z E₀ (p₁ * p₂) = 0`)**:
For distinct odd primes `p₁ ≤ E₀ < p₂ < z`, the Regime-II weight of `p₁ * p₂` vanishes identically. -/
theorem oddHyperbolaRegimeII_mul_primes_eq_zero_of_split
    {z E₀ p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (ho₁ : p₁ % 2 = 1) (ho₂ : p₂ % 2 = 1)
    (hle₁ : p₁ ≤ E₀) (hgt₂ : E₀ < p₂) (hltz₂ : p₂ < z) :
    oddHyperbolaRegimeII z E₀ (p₁ * p₂) = 0 := by
  classical
  have hE₀ : 1 ≤ E₀ := le_trans hp₁.pos hle₁
  have hp_lt : p₁ < p₂ := lt_of_le_of_lt hle₁ hgt₂
  have hcop : Nat.Coprime p₁ p₂ :=
    hp₁.coprime_iff_not_dvd.mpr fun h => by
      have := ((Nat.dvd_prime hp₂).mp h).resolve_left hp₁.ne_one; omega
  have hsq : Squarefree (p₁ * p₂) := (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩
  have hodd : (p₁ * p₂) % 2 = 1 := by rw [Nat.mul_mod, ho₁, ho₂]
  have hlt_z : ∀ p : ℕ, Nat.Prime p → p ∣ p₁ * p₂ → p < z := by
    intro p hp hpd
    rcases hp.dvd_mul.mp hpd with h1 | h2
    · have := ((Nat.dvd_prime hp₁).mp h1).resolve_left hp.ne_one; omega
    · have := ((Nat.dvd_prime hp₂).mp h2).resolve_left hp.ne_one; omega
  have hne : p₁ * p₂ ≠ 0 := Nat.mul_ne_zero hp₁.ne_zero hp₂.ne_zero
  have hsm : smoothPart z (p₁ * p₂) = p₁ * p₂ := smoothPart_eq_self_of_lt_z hne hlt_z
  have hgt_prod : E₀ < p₁ * p₂ := by
    have : 1 * p₂ ≤ p₁ * p₂ := Nat.mul_le_mul_right p₂ hp₁.pos
    omega
  rw [oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hodd hE₀ (hsm.symm ▸ hgt_prod)]
  unfold hyperbolaRegimeI
  rw [smoothSqfreeDivisors_eq_divisors_of_squarefree hsq hlt_z]
  have hfilt : (p₁ * p₂).divisors.filter (fun e => e ≤ E₀) = {1, p₁} := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hed, _⟩, heE⟩
      rcases (dvd_prime_mul_iff hp₁ hcop).mp hed with he2 | ⟨d', hd'2, rfl⟩
      · rcases (Nat.dvd_prime hp₂).mp he2 with rfl | rfl
        · exact Or.inl rfl
        · omega
      · rcases (Nat.dvd_prime hp₂).mp hd'2 with rfl | rfl
        · exact Or.inr (mul_one p₁)
        · omega
    · rintro (he | he)
      · rw [he]; exact ⟨⟨one_dvd _, hne⟩, hE₀⟩
      · rw [he]; exact ⟨⟨dvd_mul_right p₁ p₂, hne⟩, hle₁⟩
  rw [hfilt, Finset.sum_pair hp₁.one_lt.ne, Nat.div_one,
    Nat.mul_div_cancel_left p₂ hp₁.pos, liouvilleSign_prime_mul hp₁ hp₂.ne_zero,
    liouvilleSign_prime hp₂]
  norm_num

/-- **Sub-Cutoff Semiprime Weight Identity (`oddHyperbolaRegimeII z E₀ (p₁ * p₂) = 1`)**:
For odd primes `p₁ < p₂ ≤ E₀` with `E₀ < p₁ * p₂` and `p₂ < z`, the Regime-II weight is `+1`. -/
theorem oddHyperbolaRegimeII_mul_primes_eq_one_of_le
    {z E₀ p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (ho₁ : p₁ % 2 = 1) (ho₂ : p₂ % 2 = 1)
    (hlt₁₂ : p₁ < p₂) (hle₂ : p₂ ≤ E₀) (hgt_prod : E₀ < p₁ * p₂) (hltz₂ : p₂ < z) :
    oddHyperbolaRegimeII z E₀ (p₁ * p₂) = 1 := by
  classical
  have hE₀ : 1 ≤ E₀ := le_trans hp₂.pos hle₂
  have hcop : Nat.Coprime p₁ p₂ :=
    hp₁.coprime_iff_not_dvd.mpr fun h => by
      have := ((Nat.dvd_prime hp₂).mp h).resolve_left hp₁.ne_one; omega
  have hsq : Squarefree (p₁ * p₂) := (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩
  have hodd : (p₁ * p₂) % 2 = 1 := by rw [Nat.mul_mod, ho₁, ho₂]
  have hlt_z : ∀ p : ℕ, Nat.Prime p → p ∣ p₁ * p₂ → p < z := by
    intro p hp hpd
    rcases hp.dvd_mul.mp hpd with h1 | h2
    · have := ((Nat.dvd_prime hp₁).mp h1).resolve_left hp.ne_one; omega
    · have := ((Nat.dvd_prime hp₂).mp h2).resolve_left hp.ne_one; omega
  have hne : p₁ * p₂ ≠ 0 := Nat.mul_ne_zero hp₁.ne_zero hp₂.ne_zero
  have hsm : smoothPart z (p₁ * p₂) = p₁ * p₂ := smoothPart_eq_self_of_lt_z hne hlt_z
  rw [oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hodd hE₀ (hsm.symm ▸ hgt_prod)]
  unfold hyperbolaRegimeI
  rw [smoothSqfreeDivisors_eq_divisors_of_squarefree hsq hlt_z]
  have hfilt : (p₁ * p₂).divisors.filter (fun e => e ≤ E₀) = {1, p₁, p₂} := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hed, _⟩, heE⟩
      rcases (dvd_prime_mul_iff hp₁ hcop).mp hed with he2 | ⟨d', hd'2, rfl⟩
      · rcases (Nat.dvd_prime hp₂).mp he2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · rcases (Nat.dvd_prime hp₂).mp hd'2 with rfl | rfl
        · exact Or.inr (Or.inl (mul_one p₁))
        · omega
    · rintro (he | he | he)
      · rw [he]; exact ⟨⟨one_dvd _, hne⟩, hE₀⟩
      · rw [he]; exact ⟨⟨dvd_mul_right p₁ p₂, hne⟩, le_trans hlt₁₂.le hle₂⟩
      · rw [he]; exact ⟨⟨dvd_mul_left p₂ p₁, hne⟩, hle₂⟩
  have h1_not : (1 : ℕ) ∉ ({p₁, p₂} : Finset ℕ) := by
    simp [hp₁.one_lt.ne, hp₂.one_lt.ne]
  rw [hfilt, Finset.sum_insert h1_not, Finset.sum_pair hlt₁₂.ne,
    Nat.div_one, Nat.mul_div_cancel_left p₂ hp₁.pos, Nat.mul_div_cancel p₁ hp₂.pos,
    liouvilleSign_prime_mul hp₁ hp₂.ne_zero, liouvilleSign_prime hp₂, liouvilleSign_prime hp₁]
  norm_num

/-- **Three-Prime Sign-Reversal Obstruction (`oddHyperbolaRegimeII z E₀ (p₁ * p₂ * p₃) = -2 < 0`)**:
For any odd primes `p₁ < p₂ < p₃ ≤ E₀` with `E₀ < p₁ * p₂` and `p₃ < z`, the Regime-II weight
reverses sign to `-2 < 0` (even when `p₁ * p₂ * p₃ ≤ E₀^2`), ruling out any naive global
non-negativity assumption on `oddHyperbolaRegimeII z E₀ S` for `S > E₀`. -/
theorem oddHyperbolaRegimeII_mul_three_primes_eq_neg_two
    {z E₀ p₁ p₂ p₃ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hp₃ : Nat.Prime p₃)
    (ho₁ : p₁ % 2 = 1) (ho₂ : p₂ % 2 = 1) (ho₃ : p₃ % 2 = 1)
    (hlt₁₂ : p₁ < p₂) (hlt₂₃ : p₂ < p₃) (hle₃ : p₃ ≤ E₀)
    (hgt₁₂ : E₀ < p₁ * p₂) (hltz₃ : p₃ < z) :
    oddHyperbolaRegimeII z E₀ (p₁ * p₂ * p₃) = -2 := by
  classical
  have hE₀ : 1 ≤ E₀ := le_trans hp₃.pos hle₃
  have hcop₁₂ : Nat.Coprime p₁ p₂ :=
    hp₁.coprime_iff_not_dvd.mpr fun h => by
      have := ((Nat.dvd_prime hp₂).mp h).resolve_left hp₁.ne_one; omega
  have hcop₁₃ : Nat.Coprime p₁ p₃ :=
    hp₁.coprime_iff_not_dvd.mpr fun h => by
      have := ((Nat.dvd_prime hp₃).mp h).resolve_left hp₁.ne_one; omega
  have hcop₂₃ : Nat.Coprime p₂ p₃ :=
    hp₂.coprime_iff_not_dvd.mpr fun h => by
      have := ((Nat.dvd_prime hp₃).mp h).resolve_left hp₂.ne_one; omega
  have hcop₁_₂₃ : Nat.Coprime p₁ (p₂ * p₃) := hcop₁₂.mul_right hcop₁₃
  have hsq₂₃ : Squarefree (p₂ * p₃) :=
    (Nat.squarefree_mul hcop₂₃).mpr ⟨hp₂.squarefree, hp₃.squarefree⟩
  have hsq : Squarefree (p₁ * (p₂ * p₃)) :=
    (Nat.squarefree_mul hcop₁_₂₃).mpr ⟨hp₁.squarefree, hsq₂₃⟩
  rw [← mul_assoc] at hsq
  have hodd : (p₁ * p₂ * p₃) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod p₁ p₂, ho₁, ho₂, ho₃]
  have hlt_z : ∀ p : ℕ, Nat.Prime p → p ∣ p₁ * p₂ * p₃ → p < z := by
    intro p hp hpd
    rcases hp.dvd_mul.mp hpd with h12 | h3
    · rcases hp.dvd_mul.mp h12 with h1 | h2
      · have := ((Nat.dvd_prime hp₁).mp h1).resolve_left hp.ne_one; omega
      · have := ((Nat.dvd_prime hp₂).mp h2).resolve_left hp.ne_one; omega
    · have := ((Nat.dvd_prime hp₃).mp h3).resolve_left hp.ne_one; omega
  have hne : p₁ * p₂ * p₃ ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero
  have hsm : smoothPart z (p₁ * p₂ * p₃) = p₁ * p₂ * p₃ :=
    smoothPart_eq_self_of_lt_z hne hlt_z
  have hgt_all : E₀ < p₁ * p₂ * p₃ := by
    have : (p₁ * p₂) * 1 ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul_left (p₁ * p₂) hp₃.pos
    omega
  have hgt₁₃ : E₀ < p₁ * p₃ :=
    lt_of_lt_of_le hgt₁₂ (Nat.mul_le_mul_left p₁ hlt₂₃.le)
  have hgt₂₃ : E₀ < p₂ * p₃ :=
    lt_of_lt_of_le hgt₁₃ (Nat.mul_le_mul_right p₃ hlt₁₂.le)
  rw [oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hodd hE₀ (hsm.symm ▸ hgt_all)]
  unfold hyperbolaRegimeI
  rw [smoothSqfreeDivisors_eq_divisors_of_squarefree hsq hlt_z]
  have hfilt : (p₁ * p₂ * p₃).divisors.filter (fun e => e ≤ E₀) = {1, p₁, p₂, p₃} := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hed, _⟩, heE⟩
      rw [mul_assoc] at hed
      rcases (dvd_prime_mul_iff hp₁ hcop₁_₂₃).mp hed with he23 | ⟨d', hd'23, rfl⟩
      · rcases (dvd_prime_mul_iff hp₂ hcop₂₃).mp he23 with he3 | ⟨d'', hd''3, rfl⟩
        · rcases (Nat.dvd_prime hp₃).mp he3 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rcases (Nat.dvd_prime hp₃).mp hd''3 with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl (mul_one p₂)))
          · omega
      · rcases (dvd_prime_mul_iff hp₂ hcop₂₃).mp hd'23 with hd'3 | ⟨d'', hd''3, rfl⟩
        · rcases (Nat.dvd_prime hp₃).mp hd'3 with rfl | rfl
          · exact Or.inr (Or.inl (mul_one p₁))
          · omega
        · rcases (Nat.dvd_prime hp₃).mp hd''3 with hd'' | hd''
          · rw [hd'', mul_one] at heE; omega
          · rw [hd''] at heE
            have : p₁ * p₂ ≤ p₁ * (p₂ * p₃) :=
              Nat.mul_le_mul_left p₁ (Nat.le_mul_of_pos_right p₂ hp₃.pos)
            omega
    · rintro (he | he | he | he)
      · rw [he]; exact ⟨⟨one_dvd _, hne⟩, hE₀⟩
      · rw [he]; exact ⟨⟨⟨p₂ * p₃, by ring⟩, hne⟩, le_trans hlt₁₂.le (le_trans hlt₂₃.le hle₃)⟩
      · rw [he]; exact ⟨⟨⟨p₁ * p₃, by ring⟩, hne⟩, le_trans hlt₂₃.le hle₃⟩
      · rw [he]; exact ⟨⟨⟨p₁ * p₂, by ring⟩, hne⟩, hle₃⟩
  have h1_not : (1 : ℕ) ∉ ({p₁, p₂, p₃} : Finset ℕ) := by
    simp [hp₁.one_lt.ne, hp₂.one_lt.ne, hp₃.one_lt.ne]
  have hp1_not : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by
    simp [hlt₁₂.ne, (lt_trans hlt₁₂ hlt₂₃).ne]
  rw [hfilt, Finset.sum_insert h1_not, Finset.sum_insert hp1_not, Finset.sum_pair hlt₂₃.ne,
    Nat.div_one]
  have hdiv1 : (p₁ * p₂ * p₃) / p₁ = p₂ * p₃ := by
    rw [mul_assoc]; exact Nat.mul_div_cancel_left _ hp₁.pos
  have hdiv2 : (p₁ * p₂ * p₃) / p₂ = p₁ * p₃ := by
    have : p₁ * p₂ * p₃ = p₂ * (p₁ * p₃) := by ring
    rw [this]; exact Nat.mul_div_cancel_left _ hp₂.pos
  have hdiv3 : (p₁ * p₂ * p₃) / p₃ = p₁ * p₂ := Nat.mul_div_cancel _ hp₃.pos
  rw [hdiv1, hdiv2, hdiv3]
  have hl_123 : liouvilleSign (p₁ * p₂ * p₃) = -1 := by
    rw [mul_assoc, liouvilleSign_prime_mul hp₁ (Nat.mul_ne_zero hp₂.ne_zero hp₃.ne_zero),
      liouvilleSign_prime_mul hp₂ hp₃.ne_zero, liouvilleSign_prime hp₃]
    norm_num
  have hl_23 : liouvilleSign (p₂ * p₃) = 1 := by
    rw [liouvilleSign_prime_mul hp₂ hp₃.ne_zero, liouvilleSign_prime hp₃]; norm_num
  have hl_13 : liouvilleSign (p₁ * p₃) = 1 := by
    rw [liouvilleSign_prime_mul hp₁ hp₃.ne_zero, liouvilleSign_prime hp₃]; norm_num
  have hl_12 : liouvilleSign (p₁ * p₂) = 1 := by
    rw [liouvilleSign_prime_mul hp₁ hp₂.ne_zero, liouvilleSign_prime hp₂]; norm_num
  rw [hl_123, hl_23, hl_13, hl_12]
  norm_num

/-- Concrete minimal witness (`S = 105 = 3 * 5 * 7`, `E₀ = 11`, `z = 13`) inside `E₀ < S ≤ E₀ ^ 2`
where `oddHyperbolaRegimeII 13 11 105 = -2 < 0` (matching the Slice-`R₃` smooth-modulus regime). -/
theorem oddHyperbolaRegimeII_105_at_11_13 :
    oddHyperbolaRegimeII 13 11 105 = -2 ∧ 11 < 105 ∧ 105 ≤ 11 ^ 2 := by
  refine ⟨?_, by decide, by decide⟩
  have h105 : (105 : ℕ) = 3 * 5 * 7 := by decide
  rw [h105]
  exact oddHyperbolaRegimeII_mul_three_primes_eq_neg_two
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Part 3: All-Positive Collar Convolution & Universal Prefix-Cutoff Power Lower Bound -/

/-- Squarefree divisors of `m` whose prime divisors all belong to `oddPrimesIoo P q`. -/
noncomputable def collarSqfreeDivisors (P q m : ℕ) : Finset ℕ := by
  classical
  exact m.divisors.filter
    (fun f => Squarefree f ∧ ∀ r : ℕ, Nat.Prime r → r ∣ f → r ∈ oddPrimesIoo P q)

/-- **All-Positive Finite Dirichlet Convolution Identity for `collarSiftedLiouville`**:
For every nonzero `m : ℕ` and arbitrary cutoffs `P, q : ℕ`,
`collarSiftedLiouville P q m = ∑_{f ∈ collarSqfreeDivisors P q m} liouvilleSign (m / f)`
(with unit `+1` weights on `f`, because `λ(m / f) = λ(m) * μ(f)` on squarefree `f ∣ m`). -/
theorem collarSiftedLiouville_eq_sum_collarSqfreeDivisors
    (P q : ℕ) {m : ℕ} (hm : m ≠ 0) :
    collarSiftedLiouville P q m =
      ∑ f ∈ collarSqfreeDivisors P q m, liouvilleSign (m / f) := by
  classical
  let S_bad := (oddPrimesIoo P q).filter (fun r => r ∣ m)
  let R := ∏ r ∈ S_bad, r
  have hS_primes : ∀ r ∈ S_bad, Nat.Prime r := fun r hr => by
    have hr_ioo := (Finset.mem_filter.mp hr).1
    unfold oddPrimesIoo at hr_ioo
    exact (Finset.mem_filter.mp hr_ioo).2.1
  have hR_pos_sq_dvd :
      ∀ T : Finset ℕ, (∀ r ∈ T, Nat.Prime r ∧ r ∣ m) →
        1 ≤ (∏ r ∈ T, r) ∧ Squarefree (∏ r ∈ T, r) ∧ (∏ r ∈ T, r) ∣ m := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _; simp
    · intro a s has ih hall
      have ha : Nat.Prime a ∧ a ∣ m := hall a (Finset.mem_insert_self a s)
      rcases ih (fun r hr => hall r (Finset.mem_insert_of_mem hr)) with ⟨hs1, hsq_s, hdvd_s⟩
      rw [Finset.prod_insert has]
      have hcop : Nat.Coprime a (∏ r ∈ s, r) := by
        refine ha.1.coprime_iff_not_dvd.mpr fun hadvd => ?_
        have hex : ∀ U : Finset ℕ, a ∣ (∏ r ∈ U, r) → ∃ r ∈ U, a ∣ r := by
          intro U
          refine Finset.induction_on U ?_ ?_
          · intro hd; exact absurd hd ha.1.not_dvd_one
          · intro b u hbu ihu hd
            rw [Finset.prod_insert hbu] at hd
            rcases ha.1.dvd_mul.mp hd with hab | hau
            · exact ⟨b, Finset.mem_insert_self b u, hab⟩
            · rcases ihu hau with ⟨r, hru, har⟩
              exact ⟨r, Finset.mem_insert_of_mem hru, har⟩
        rcases hex s hadvd with ⟨r, hrs, har⟩
        have hr_pr := (hall r (Finset.mem_insert_of_mem hrs)).1
        have heq := ((Nat.dvd_prime hr_pr).mp har).resolve_left ha.1.ne_one
        exact has (heq ▸ hrs)
      exact ⟨Nat.mul_pos ha.1.pos hs1,
        (Nat.squarefree_mul hcop).mpr ⟨ha.1.squarefree, hsq_s⟩,
        hcop.mul_dvd_of_dvd_of_dvd ha.2 hdvd_s⟩
  rcases hR_pos_sq_dvd S_bad (fun r hr =>
    ⟨hS_primes r hr, (Finset.mem_filter.mp hr).2⟩) with ⟨hR1, hR_sq, hR_dvd_m⟩
  have hset_eq : collarSqfreeDivisors P q m = R.divisors := by
    ext f
    simp only [collarSqfreeDivisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hfm, _⟩, hf_sq, hf_ioo⟩
      refine ⟨?_, by omega⟩
      have hf_ne : f ≠ 0 := by
        intro hf0; rw [hf0] at hfm; exact hm (zero_dvd_iff.mp hfm)
      rw [← Nat.prod_primeFactors_of_squarefree hf_sq]
      have hsub : f.primeFactors ⊆ S_bad := by
        intro r hr
        rcases Nat.mem_primeFactors.mp hr with ⟨hr_pr, hrf, _⟩
        exact Finset.mem_filter.mpr ⟨hf_ioo r hr_pr hrf, dvd_trans hrf hfm⟩
      exact Finset.prod_dvd_prod_of_subset f.primeFactors S_bad id hsub
    · rintro ⟨hfR, _⟩
      have hfm : f ∣ m := dvd_trans hfR hR_dvd_m
      refine ⟨⟨hfm, hm⟩, hR_sq.squarefree_of_dvd hfR, fun r hr_pr hrf => ?_⟩
      have hrR : r ∣ R := dvd_trans hrf hfR
      have hex : ∀ U : Finset ℕ, r ∣ (∏ x ∈ U, x) → ∃ x ∈ U, r ∣ x := by
        intro U
        refine Finset.induction_on U ?_ ?_
        · intro hd; exact absurd hd hr_pr.not_dvd_one
        · intro b u hbu ihu hd
          rw [Finset.prod_insert hbu] at hd
          rcases hr_pr.dvd_mul.mp hd with hrb | hru
          · exact ⟨b, Finset.mem_insert_self b u, hrb⟩
          · rcases ihu hru with ⟨x, hxu, hrx⟩
            exact ⟨x, Finset.mem_insert_of_mem hxu, hrx⟩
      rcases hex S_bad hrR with ⟨x, hxS, hrx⟩
      have hx_pr := hS_primes x hxS
      have heq := ((Nat.dvd_prime hx_pr).mp hrx).resolve_left hr_pr.ne_one
      exact heq ▸ (Finset.mem_filter.mp hxS).1
  rw [hset_eq]
  -- Evaluate `∑_{f ∈ R.divisors} liouvilleSign (m / f) = liouvilleSign m * ∑_{f ∈ R.divisors} μ(f)`:
  have hterm : ∀ f ∈ R.divisors,
      liouvilleSign (m / f) = liouvilleSign m * ArithmeticFunction.moebius f := by
    intro f hf
    have hfR : f ∣ R := Nat.dvd_of_mem_divisors hf
    have hfm : f ∣ m := dvd_trans hfR hR_dvd_m
    have hf_sq : Squarefree f := hR_sq.squarefree_of_dvd hfR
    have hf1 : 1 ≤ f := Nat.pos_of_dvd_of_pos hfR hR1
    have hmul_fm : f * (m / f) = m := Nat.mul_div_cancel' hfm
    have hmf1 : 1 ≤ m / f := by
      rcases Nat.eq_zero_or_pos (m / f) with h0 | hp
      · rw [h0, mul_zero] at hmul_fm; exact absurd hmul_fm.symm hm
      · exact hp
    have hid := moebius_mul_liouvilleSign_mul_eq hf1 hmf1
    rw [hmul_fm, show (if Squarefree f then (1 : ℤ) else 0) = 1 by simp [hf_sq], one_mul] at hid
    linarith only [hid]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmoeb_sum : (∑ f ∈ R.divisors, ArithmeticFunction.moebius f) = if R = 1 then 1 else 0 := by
    have h1 := congrArg (fun F : ArithmeticFunction ℤ => F R)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
    simpa [ArithmeticFunction.one_apply] using h1
  rw [hmoeb_sum, collarSiftedLiouville_of_ne_zero hm]
  by_cases hcond : ∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ m)
  · have hS_emp : S_bad = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact hcond
    have hR_eq1 : R = 1 := by dsimp [R]; rw [hS_emp, Finset.prod_empty]
    split_ifs
    exact (mul_one (liouvilleSign m)).symm
  · push Not at hcond
    rcases hcond with ⟨r₀, hr₀_ioo, hr₀_dvd⟩
    have hr₀_mem : r₀ ∈ S_bad := Finset.mem_filter.mpr ⟨hr₀_ioo, hr₀_dvd⟩
    have hr₀_pr : Nat.Prime r₀ := hS_primes r₀ hr₀_mem
    have hr₀_le_R : r₀ ≤ R := Nat.le_of_dvd hR1 (Finset.dvd_prod_of_mem id hr₀_mem)
    have hR_ne1 : R ≠ 1 := by have := hr₀_pr.two_le; omega
    have hnot : ¬ (∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ m)) := fun hc => hc r₀ hr₀_ioo hr₀_dvd
    split_ifs
    exact (mul_zero (liouvilleSign m)).symm

/-- **Universal Fractional-Power Lower Bound on `regimeIIPrefixCutoff E₀ d`**:
For every squarefree prefix `d` (`Squarefree d`),
`d ≤ (regimeIIPrefixCutoff E₀ d) ^ d.primeFactors.card` and
`E₀ < (regimeIIPrefixCutoff E₀ d + 1) ^ (d.primeFactors.card + 1)`
(in particular, `regimeIIPrefixCutoff E₀ 1 = E₀`, and for prime `d`,
`E₀ < (regimeIIPrefixCutoff E₀ d + 1) ^ 2`). -/
theorem lt_regimeIIPrefixCutoff_succ_pow_of_squarefree
    (E₀ : ℕ) {d : ℕ} (hd_sq : Squarefree d) :
    d ≤ (regimeIIPrefixCutoff E₀ d) ^ d.primeFactors.card ∧
      E₀ < (regimeIIPrefixCutoff E₀ d + 1) ^ (d.primeFactors.card + 1) := by
  have hd_ne : d ≠ 0 := hd_sq.ne_zero
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd_ne
  set P := regimeIIPrefixCutoff E₀ d
  have hmp_le_P : maxPrimeFac d ≤ P := le_max_left _ _
  have hdiv_le_P : E₀ / d ≤ P := le_max_right _ _
  have hd_le : d ≤ P ^ d.primeFactors.card := by
    calc
      d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd_sq).symm
      _ ≤ ∏ _p ∈ d.primeFactors, P := by
            refine Finset.prod_le_prod fun p hp => ?_
            rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpd, _⟩
            exact (le_maxPrimeFac_of_prime_dvd hd1 hp_pr hpd).trans hmp_le_P
      _ = P ^ d.primeFactors.card := by simp
  refine ⟨hd_le, ?_⟩
  have hE_lt : E₀ < d * (P + 1) := by
    have hdiv_mod := Nat.div_add_mod E₀ d
    have hmod_lt : E₀ % d < d := Nat.mod_lt E₀ hd1
    have hmul : d * (E₀ / d + 1) ≤ d * (P + 1) :=
      Nat.mul_le_mul_left d (Nat.add_le_add_right hdiv_le_P 1)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hd_le_succ : d ≤ (P + 1) ^ d.primeFactors.card :=
    hd_le.trans (Nat.pow_le_pow_left (Nat.le_succ P) _)
  calc
    E₀ < d * (P + 1) := hE_lt
    _ ≤ (P + 1) ^ d.primeFactors.card * (P + 1) :=
          Nat.mul_le_mul_right (P + 1) hd_le_succ
    _ = (P + 1) ^ (d.primeFactors.card + 1) := (pow_succ (P + 1) _).symm


/-! ### Part 4: Outer-Variable `U₂ ≤ √N` Localization & Random-Walk $N^{61/100}$ Power-Saving Calibration -/

/-- Explicit polylogarithmic cardinality upper bound on `subBVFineBoxes N`:
`(subBVFineBoxes N).card ≤ (Nat.log 2 N + 1)^2 * (fineSubdivStep N)^2`. -/
theorem subBVFineBoxes_card_le (N : ℕ) :
    (subBVFineBoxes N).card ≤ (Nat.log 2 N + 1) ^ 2 * (fineSubdivStep N) ^ 2 := by
  unfold subBVFineBoxes
  set shells := Finset.Icc (subBVCutoffExp N) (Nat.log 2 N)
  set subs := Finset.range (fineSubdivStep N)
  have hshells : shells.card ≤ Nat.log 2 N + 1 := by
    have hsub : shells ⊆ Finset.Icc 0 (Nat.log 2 N) :=
      Finset.Icc_subset_Icc_left (Nat.zero_le _)
    exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
  have hsubs : subs.card = fineSubdivStep N := Finset.card_range _
  calc
    (((shells.sigma fun _ => subs.sigma fun _ => shells.sigma fun _ => subs).image
        (fun x => encodeBoxIdx x.1 x.2.1 x.2.2.1 x.2.2.2)).filter _).card
        ≤ ((shells.sigma fun _ => subs.sigma fun _ => shells.sigma fun _ => subs).image
            (fun x => encodeBoxIdx x.1 x.2.1 x.2.2.1 x.2.2.2)).card :=
          Finset.card_filter_le _ _
    _ ≤ (shells.sigma fun _ => subs.sigma fun _ => shells.sigma fun _ => subs).card :=
          Finset.card_image_le
    _ = shells.card * (subs.card * (shells.card * subs.card)) := by
          simp [Finset.card_sigma]
    _ = shells.card ^ 2 * subs.card ^ 2 := by ring
    _ ≤ (Nat.log 2 N + 1) ^ 2 * (fineSubdivStep N) ^ 2 := by
          rw [hsubs]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hshells 2)

/-- Explicit polylogarithmic cardinality upper bound on `subBVLongInnerFineBoxes N`. -/
theorem subBVLongInnerFineBoxes_card_le (N : ℕ) :
    (subBVLongInnerFineBoxes N).card ≤ (Nat.log 2 N + 1) ^ 2 * (fineSubdivStep N) ^ 2 :=
  (Finset.card_filter_le _ _).trans (subBVFineBoxes_card_le N)

/-- **Outer-Variable `U₂ ≤ √N` Localization on `subBVLongInnerFineBoxes N`**:
Because every box `b ∈ subBVLongInnerFineBoxes N` satisfies both `concreteU₂ N b ≤ concreteV₂ N b`
and `concreteU₂ N b * concreteV₂ N b ≤ N`, its outer endpoint satisfies
`(concreteU₂ N b) ^ 2 ≤ N` and `(concreteU₂ N b : ℝ) ≤ Real.sqrt (N : ℝ)`. -/
theorem concreteU₂_sq_le_of_mem_subBVLongInnerFineBoxes
    {N b : ℕ} (hb : b ∈ subBVLongInnerFineBoxes N) :
    (concreteU₂ N b) ^ 2 ≤ N ∧
      (concreteU₂ N b : ℝ) ≤ Real.sqrt (N : ℝ) := by
  rcases Finset.mem_filter.mp hb with ⟨hb_fine, hUV⟩
  rcases mem_subBVFineBoxes_unpack hb_fine with ⟨_, _, _, _, _, _, _, _, _, _, hprod⟩
  have hsq : (concreteU₂ N b) ^ 2 ≤ N := by
    calc
      (concreteU₂ N b) ^ 2 = concreteU₂ N b * concreteU₂ N b := sq _
      _ ≤ concreteU₂ N b * concreteV₂ N b := Nat.mul_le_mul_left _ hUV
      _ ≤ N := hprod
  exact ⟨hsq, Real.le_sqrt_of_sq_le (by exact_mod_cast hsq)⟩

/-- **Single-Box Random-Walk Transfer on `positiveShiftTwoPointSqSum`**:
If every 2-point constant-shift `+ 2 * h` progression sum has squared magnitude at most
`R_rw * ((Y₂ - Y₁) / e)` (`0 ≤ R_rw`), then
`positiveShiftTwoPointSqSum X₁ X₂ Y₁ Y₂ e ≤ 2 * R_rw * ((X₂ - X₁)^2 * (Y₂ - Y₁) / e^2)`. -/
theorem positiveShiftTwoPointSqSum_le_of_randomWalk
    {X₁ X₂ Y₁ Y₂ e : ℕ} (he : 1 ≤ e) {R_rw : ℝ} (hR_nn : 0 ≤ R_rw)
    (hrw : ∀ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
      ∀ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
        (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2 ≤
          R_rw * (((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))) :
    positiveShiftTwoPointSqSum X₁ X₂ Y₁ Y₂ e ≤
      2 * R_rw *
        ((((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ)) / (e : ℝ) ^ 2) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  unfold positiveShiftTwoPointSqSum
  let B := R_rw * (((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hinner : ∀ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
      (∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
        (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2) ≤
        ((X₂ - X₁ : ℕ) : ℝ) * B := by
    intro h hh
    calc
      _ ≤ ∑ _x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e), B :=
            Finset.sum_le_sum fun x hx => hrw h hh x hx
      _ = (((Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e)).card : ℝ) * B := by
            simp
      _ ≤ ((X₂ - X₁ : ℕ) : ℝ) * B := by
            refine mul_le_mul_of_nonneg_right ?_ hB_nn
            have hc1 : ((Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e)).card ≤
                (Finset.Ioc X₁ (X₂ - h * e)).card := Finset.card_filter_le _ _
            have hc2 : (Finset.Ioc X₁ (X₂ - h * e)).card ≤ X₂ - X₁ := by
              rw [Nat.card_Ioc]; omega
            exact Nat.cast_le.mpr (hc1.trans hc2)
  have hsum_h :
      (∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2) ≤
        (((X₂ - X₁) / e : ℕ) : ℝ) * (((X₂ - X₁ : ℕ) : ℝ) * B) := by
    calc
      _ ≤ ∑ _h ∈ Finset.Icc 1 ((X₂ - X₁) / e), (((X₂ - X₁ : ℕ) : ℝ) * B) :=
            Finset.sum_le_sum hinner
      _ = (((X₂ - X₁) / e : ℕ) : ℝ) * (((X₂ - X₁ : ℕ) : ℝ) * B) := by
            simp [Nat.card_Icc]
  have hdiv_r : (((X₂ - X₁) / e : ℕ) : ℝ) ≤ ((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ) := by
    rw [le_div_iff₀ he_pos]
    exact_mod_cast Nat.div_mul_le_self (X₂ - X₁) e
  calc
    2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          (∑ m ∈ dividedOutLinearizedProg e x h Y₁ Y₂,
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2
        ≤ 2 * ((((X₂ - X₁) / e : ℕ) : ℝ) * (((X₂ - X₁ : ℕ) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left hsum_h zero_le_two
    _ ≤ 2 * ((((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ)) * (((X₂ - X₁ : ℕ) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdiv_r (mul_nonneg (Nat.cast_nonneg _) hB_nn))
            zero_le_two
    _ = 2 * R_rw *
          ((((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ)) / (e : ℝ) ^ 2) := by
          dsimp [B]; field_simp [he_pos.ne']

/-- **Global Box-and-Modulus Random-Walk Transfer on `weightedLongInnerTwoPointSqSum`**:
Because the weight `e^2 / (ΔU_b * ΔV_b)` cancels `((ΔU_b)^2 * ΔV_b) / e^2` down to `ΔU_b` and every
box `b ∈ subBVLongInnerFineBoxes N` satisfies `ΔU_b ≤ U₂(b) ≤ √N`, any bound
`(∑_{m ∈ P} λ(m) * λ(m + 2 * h))^2 ≤ R_rw * (ΔV_b / e)` (`0 ≤ R_rw`) yields both
`weightedLongInnerTwoPointSqSum z E₀ N ≤ 2 * R_rw * E₀ * ∑_{b ∈ subBVLongInnerFineBoxes N} ΔU_b`
and `≤ 2 * R_rw * E₀ * ((subBVLongInnerFineBoxes N).card : ℝ) * √N`. -/
theorem weightedLongInnerTwoPointSqSum_le_of_randomWalk
    {z E₀ N : ℕ} {R_rw : ℝ} (hR_nn : 0 ≤ R_rw)
    (hrw : ∀ b ∈ subBVLongInnerFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
      ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
      ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
          (fun x => Nat.Coprime x e),
        (∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2 ≤
          R_rw * (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) :
    weightedLongInnerTwoPointSqSum z E₀ N ≤
        2 * R_rw * (E₀ : ℝ) *
          (∑ b ∈ subBVLongInnerFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) ∧
      weightedLongInnerTwoPointSqSum z E₀ N ≤
        2 * R_rw * (E₀ : ℝ) * ((subBVLongInnerFineBoxes N).card : ℝ) * Real.sqrt (N : ℝ) := by
  have hcard_e : ((smoothShortOddModuli z E₀).card : ℝ) ≤ (E₀ : ℝ) := by
    have hsub : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ := by
      intro e he
      have hs := smoothShortOddModuli_subset_shortOddModuli z E₀ he
      unfold shortOddModuli at hs
      exact (Finset.mem_filter.mp hs).1
    have hnat : (smoothShortOddModuli z E₀).card ≤ E₀ :=
      (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
    exact_mod_cast hnat
  have hbox : ∀ b ∈ subBVLongInnerFineBoxes N,
      (∑ e ∈ smoothShortOddModuli z E₀,
        ((e : ℝ) ^ 2 /
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))) *
          positiveShiftTwoPointSqSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) ≤
        2 * R_rw * (E₀ : ℝ) * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) := by
    intro b hb
    let dU := ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)
    let dV := ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
    have hdU_nn : 0 ≤ dU := Nat.cast_nonneg _
    by_cases hdUV : dU * dV = 0
    · have hzero : ∀ e ∈ smoothShortOddModuli z E₀,
          ((e : ℝ) ^ 2 / (dU * dV)) *
            positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e = 0 := by
        intro e _; rw [hdUV, div_zero, zero_mul]
      change (∑ e ∈ smoothShortOddModuli z E₀,
        ((e : ℝ) ^ 2 / (dU * dV)) *
          positiveShiftTwoPointSqSum
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e) ≤
        2 * R_rw * (E₀ : ℝ) * dU
      rw [Finset.sum_eq_zero hzero]
      positivity
    · have hdU_pos : 0 < dU := by
        rcases eq_or_lt_of_le hdU_nn with h0 | hp
        · exfalso; apply hdUV; rw [← h0, zero_mul]
        · exact hp
      have hdV_pos : 0 < dV := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ dV from Nat.cast_nonneg _) with h0 | hp
        · exfalso; apply hdUV; rw [← h0, mul_zero]
        · exact hp
      calc
        (∑ e ∈ smoothShortOddModuli z E₀,
            ((e : ℝ) ^ 2 / (dU * dV)) *
              positiveShiftTwoPointSqSum
                (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e)
            ≤ ∑ e ∈ smoothShortOddModuli z E₀,
                ((e : ℝ) ^ 2 / (dU * dV)) *
                  (2 * R_rw * ((dU ^ 2 * dV) / (e : ℝ) ^ 2)) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
              have he1 : 1 ≤ e := by omega
              exact mul_le_mul_of_nonneg_left
                (positiveShiftTwoPointSqSum_le_of_randomWalk he1 hR_nn (hrw b hb e he))
                (by positivity)
        _ = ∑ _e ∈ smoothShortOddModuli z E₀, (2 * R_rw * dU) := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
              have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
              field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        _ = ((smoothShortOddModuli z E₀).card : ℝ) * (2 * R_rw * dU) := by simp
        _ ≤ (E₀ : ℝ) * (2 * R_rw * dU) :=
              mul_le_mul_of_nonneg_right hcard_e (by positivity)
        _ = 2 * R_rw * (E₀ : ℝ) * dU := by ring
  have h1 : weightedLongInnerTwoPointSqSum z E₀ N ≤
      2 * R_rw * (E₀ : ℝ) *
        (∑ b ∈ subBVLongInnerFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) := by
    unfold weightedLongInnerTwoPointSqSum
    calc
      _ ≤ ∑ b ∈ subBVLongInnerFineBoxes N,
            2 * R_rw * (E₀ : ℝ) * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
          Finset.sum_le_sum hbox
      _ = 2 * R_rw * (E₀ : ℝ) *
            (∑ b ∈ subBVLongInnerFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
  refine ⟨h1, ?_⟩
  have hsum_dU :
      (∑ b ∈ subBVLongInnerFineBoxes N, ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) ≤
        ((subBVLongInnerFineBoxes N).card : ℝ) * Real.sqrt (N : ℝ) := by
    calc
      (∑ b ∈ subBVLongInnerFineBoxes N, ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ))
          ≤ ∑ _b ∈ subBVLongInnerFineBoxes N, Real.sqrt (N : ℝ) := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hle : concreteU₂ N b - concreteU₁ N b ≤ concreteU₂ N b := Nat.sub_le _ _
            exact (show ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ≤ (concreteU₂ N b : ℝ) from
              Nat.cast_le.mpr hle).trans (concreteU₂_sq_le_of_mem_subBVLongInnerFineBoxes hb).2
      _ = ((subBVLongInnerFineBoxes N).card : ℝ) * Real.sqrt (N : ℝ) := by simp
  calc
    weightedLongInnerTwoPointSqSum z E₀ N
        ≤ 2 * R_rw * (E₀ : ℝ) *
            (((subBVLongInnerFineBoxes N).card : ℝ) * Real.sqrt (N : ℝ)) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_dU (by positivity))
    _ = 2 * R_rw * (E₀ : ℝ) * ((subBVLongInnerFineBoxes N).card : ℝ) * Real.sqrt (N : ℝ) := by
          ring

/-- **Asymptotic $N^{61/100}$ Power-Saving Calibration of the Random-Walk Upper Bound**:
For every `0 ≤ C_rw` and arbitrary polylogarithmic exponent `B : ℕ`, eventually for all `N`:
1. `2 * (C_rw * (1 + log N)^B) * (R_scale 0.10 N) * #(subBVLongInnerFineBoxes N) * √N ≤
    C_rw * N^{61/100}` (absorbing `(1 + log N)^{38 + B}` into `N^{1/100}` above
   `N^{10/100} * √N = N^{60/100}`), and
2. `C_rw * N^{61/100} ≤ N / (1 + log N)^21` (a full **`N^{39/100}` polynomial power saving**
   below the `O(N / (1 + log N)^21)` Type-II dispersion budget). -/
theorem eventually_subBV_randomWalk_scale_le_rpow61
    {C_rw : ℝ} (hC : 0 ≤ C_rw) (B : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      2 * (C_rw * (1 + Real.log (N : ℝ)) ^ B) *
          ((R_scale (10 / 100) N : ℕ) : ℝ) *
          ((subBVLongInnerFineBoxes N).card : ℝ) *
          Real.sqrt (N : ℝ) ≤
        C_rw * (N : ℝ) ^ (61 / 100 : ℝ) ∧
      C_rw * (N : ℝ) ^ (61 / 100 : ℝ) ≤
        (1 : ℝ) * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by
  set K : ℕ := 38 + B
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let η₁ : ℝ := (1 / 100 : ℝ) / ((K : ℝ) + 1)
  have hη₁_pos : 0 < η₁ := div_pos (by norm_num) hK1_pos
  let η₂ : ℝ := (39 / 100 : ℝ) / 22
  have hη₂_pos : 0 < η₂ := by dsimp [η₂]; norm_num
  have hrpow₁ : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η₁) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη₁_pos).comp tendsto_natCast_atTop_atTop
  have hrpow₂ : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η₂) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη₂_pos).comp tendsto_natCast_atTop_atTop
  have hev_log1 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hev_log1,
    hrpow₁.eventually_ge_atTop ((2 : ℝ) ^ 39 * (2 / η₁) ^ K),
    hrpow₂.eventually_ge_atTop (C_rw * (2 / η₂) ^ 21)]
    with N hN3 hlog1 hNη₁ hNη₂
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set L := 1 + Real.log (N : ℝ)
  have hL_pos : (0 : ℝ) < L := by dsimp [L]; linarith
  have hE_rpow : ((R_scale (10 / 100) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
    R_scale_cast_le_rpow (by norm_num) hN1
  have hE_sqrt :
      ((R_scale (10 / 100) N : ℕ) : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ (60 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc
      ((R_scale (10 / 100) N : ℕ) : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)
          ≤ (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hE_rpow (by positivity)
      _ = (N : ℝ) ^ (60 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hlog2_le : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * L := by
    set ℓ := Nat.log 2 N
    have h2ℓ : 2 ^ ℓ ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hℓ_log : (ℓ : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ))
        (by exact_mod_cast h2ℓ : ((2 ^ ℓ : ℕ) : ℝ) ≤ (N : ℝ))
      have hcast : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by exact_mod_cast rfl
      rwa [hcast, Real.log_pow] at h
    have hℓ_hi : (ℓ : ℝ) ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by
      nlinarith [hℓ_log, two_div_three_le_log_two]
    have hcast1 : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
    rw [hcast1]; dsimp [L]; linarith
  have hcard_hi : ((subBVLongInnerFineBoxes N).card : ℝ) ≤ (2 : ℝ) ^ 38 * L ^ 38 := by
    have hc_nat : ((subBVLongInnerFineBoxes N).card : ℝ) ≤
        ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 * (fineSubdivStep N : ℝ) ^ 2 := by
      exact_mod_cast subBVLongInnerFineBoxes_card_le N
    have hstep_hi := (fineSubdivStep_bounds hN2).1
    have hsq1 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlog2_le 2
    have hsq2 : (fineSubdivStep N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 18 * L ^ 18) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hstep_hi 2
    calc
      ((subBVLongInnerFineBoxes N).card : ℝ)
          ≤ (2 * L) ^ 2 * ((2 : ℝ) ^ 18 * L ^ 18) ^ 2 :=
            hc_nat.trans (mul_le_mul hsq1 hsq2 (by positivity) (by positivity))
      _ = (2 : ℝ) ^ 38 * L ^ 38 := by ring
  have hL_rpow : ∀ {η : ℝ}, 0 < η → L ≤ (2 / η) * (N : ℝ) ^ η := by
    intro η hη
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    have hr : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hr] at hexp
    have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη]; linarith
    dsimp [L]
    have h2log : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    calc
      1 + Real.log (N : ℝ) ≤ 2 * ((1 / η) * (N : ℝ) ^ η) :=
        h2log.trans (mul_le_mul_of_nonneg_left hlog_le zero_le_two)
      _ = (2 / η) * (N : ℝ) ^ η := by ring
  have hpoly₁ : (2 : ℝ) ^ 39 * L ^ K ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
    have hLK : L ^ K ≤ ((2 / η₁) * (N : ℝ) ^ η₁) ^ K :=
      pow_le_pow_left₀ hL_pos.le (hL_rpow hη₁_pos) K
    calc
      (2 : ℝ) ^ 39 * L ^ K
          ≤ (2 : ℝ) ^ 39 * ((2 / η₁) * (N : ℝ) ^ η₁) ^ K :=
            mul_le_mul_of_nonneg_left hLK (by positivity)
      _ = ((2 : ℝ) ^ 39 * (2 / η₁) ^ K) * ((N : ℝ) ^ η₁) ^ K := by
            rw [mul_pow]; ring
      _ = ((2 : ℝ) ^ 39 * (2 / η₁) ^ K) * (N : ℝ) ^ ((K : ℝ) * η₁) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η₁) K, ← Real.rpow_mul hN_pos.le]
            ring_nf
      _ ≤ (N : ℝ) ^ η₁ * (N : ℝ) ^ ((K : ℝ) * η₁) :=
            mul_le_mul_of_nonneg_right hNη₁ (by positivity)
      _ = (N : ℝ) ^ (1 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]
            congr 1
            dsimp [η₁]
            have hne : (K : ℝ) + 1 ≠ 0 := hK1_pos.ne'
            field_simp [hne]
            ring
  have hfirst :
      2 * (C_rw * L ^ B) * ((R_scale (10 / 100) N : ℕ) : ℝ) *
          ((subBVLongInnerFineBoxes N).card : ℝ) * Real.sqrt (N : ℝ) ≤
        C_rw * (N : ℝ) ^ (61 / 100 : ℝ) := by
    have hLB_card : 2 * L ^ B * ((subBVLongInnerFineBoxes N).card : ℝ) ≤
        (N : ℝ) ^ (1 / 100 : ℝ) := by
      have h1 : 2 * L ^ B * ((subBVLongInnerFineBoxes N).card : ℝ) ≤
          (2 : ℝ) ^ 39 * L ^ K := by
        calc
          2 * L ^ B * ((subBVLongInnerFineBoxes N).card : ℝ)
              ≤ 2 * L ^ B * ((2 : ℝ) ^ 38 * L ^ 38) :=
                mul_le_mul_of_nonneg_left hcard_hi (by positivity)
          _ = (2 : ℝ) ^ 39 * (L ^ 38 * L ^ B) := by ring
          _ = (2 : ℝ) ^ 39 * L ^ K := by rw [← pow_add]
      exact h1.trans hpoly₁
    calc
      2 * (C_rw * L ^ B) * ((R_scale (10 / 100) N : ℕ) : ℝ) *
          ((subBVLongInnerFineBoxes N).card : ℝ) * Real.sqrt (N : ℝ)
          = C_rw * ((2 * L ^ B * ((subBVLongInnerFineBoxes N).card : ℝ)) *
              (((R_scale (10 / 100) N : ℕ) : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ ≤ C_rw * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (60 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hLB_card hE_sqrt (by positivity) (by positivity)) hC
      _ = C_rw * (N : ℝ) ^ (61 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
  refine ⟨hfirst, ?_⟩
  rw [le_div_iff₀ (pow_pos hL_pos 21)]
  have hpoly₂ : C_rw * L ^ 21 ≤ (N : ℝ) ^ (39 / 100 : ℝ) := by
    have hL21 : L ^ 21 ≤ ((2 / η₂) * (N : ℝ) ^ η₂) ^ 21 :=
      pow_le_pow_left₀ hL_pos.le (hL_rpow hη₂_pos) 21
    calc
      C_rw * L ^ 21
          ≤ C_rw * ((2 / η₂) * (N : ℝ) ^ η₂) ^ 21 :=
            mul_le_mul_of_nonneg_left hL21 hC
      _ = (C_rw * (2 / η₂) ^ 21) * ((N : ℝ) ^ η₂) ^ 21 := by
            rw [mul_pow]; ring
      _ = (C_rw * (2 / η₂) ^ 21) * (N : ℝ) ^ ((21 : ℝ) * η₂) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η₂) 21, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num
      _ ≤ (N : ℝ) ^ η₂ * (N : ℝ) ^ ((21 : ℝ) * η₂) :=
            mul_le_mul_of_nonneg_right hNη₂ (by positivity)
      _ = (N : ℝ) ^ (39 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; dsimp [η₂]; norm_num
  calc
    C_rw * (N : ℝ) ^ (61 / 100 : ℝ) * L ^ 21
        = (N : ℝ) ^ (61 / 100 : ℝ) * (C_rw * L ^ 21) := by ring
    _ ≤ (N : ℝ) ^ (61 / 100 : ℝ) * (N : ℝ) ^ (39 / 100 : ℝ) :=
          mul_le_mul_of_nonneg_left hpoly₂ (by positivity)
    _ = (1 : ℝ) * (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]
          have h1 : (61 / 100 : ℝ) + (39 / 100 : ℝ) = 1 := by norm_num
          rw [h1, Real.rpow_one, one_mul]

/-- **Random-Walk Power-Saving Theorem on `weightedLongInnerTwoPointSqSum`**:
Under any polylogarithmically-relaxed square-root cancellation bound
`(∑_{m ∈ P} λ(m) * λ(m + 2 * h))^2 ≤ C_rw * (1 + log N)^B * (ΔV_b / e)` (`0 ≤ C_rw`, `B : ℕ`),
eventually for all `N`:
`weightedLongInnerTwoPointSqSum ⌊N^{27/100}⌋₊ (R_scale 0.10 N) N ≤ C_rw * N^{61/100} ≤
  N / (1 + log N)^21`. -/
theorem eventually_subBV_randomWalk_weightedTwoPointSqSum_le_rpow61
    {C_rw : ℝ} (hC : 0 ≤ C_rw) (B : ℕ)
    (hrw : ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      ∀ b ∈ subBVLongInnerFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
      ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
      ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
          (fun x => Nat.Coprime x e),
        (∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2 ≤
          (C_rw * (1 + Real.log (N : ℝ)) ^ B) *
            (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      weightedLongInnerTwoPointSqSum z E₀ N ≤ C_rw * (N : ℝ) ^ (61 / 100 : ℝ) ∧
        C_rw * (N : ℝ) ^ (61 / 100 : ℝ) ≤
          (1 : ℝ) * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by
  filter_upwards [Filter.eventually_ge_atTop 1, hrw,
    eventually_subBV_randomWalk_scale_le_rpow61 hC B] with N hN1 hrwN ⟨hsc1, hsc2⟩
  dsimp only at hrwN ⊢
  have hL_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
  have hR_nn : 0 ≤ C_rw * (1 + Real.log (N : ℝ)) ^ B := mul_nonneg hC (pow_nonneg hL_nn B)
  have hle := (weightedLongInnerTwoPointSqSum_le_of_randomWalk hR_nn hrwN).2
  exact ⟨hle.trans hsc1, hsc2⟩

/-- **Master `TwinPrimeConjecture` Corollary Under Polylogarithmically-Relaxed Random-Walk
Two-Point Cancellation (`N^{39/100}` Saving on `weightedLongInnerTwoPointSqSum`, `O(N / (1 + log N)^{9/4})`
Fourth-Root Type-II Bound)**:
Because `(concreteU₂ N b)^2 ≤ N` on 100% of `subBVLongInnerFineBoxes N`, any square-root-scale
bound `(∑_{m ∈ P} λ(m) * λ(m + 2 * h))^2 ≤ C_rw * (1 + log N)^B * (ΔV_b / e)` (`0 ≤ C_rw`,
arbitrary `B : ℕ`) forces `weightedLongInnerTwoPointSqSum ≤ C_rw * N^{61/100} ≤ N / (1 + log N)^21`
(which via `eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq` bounds the Type-II off-diagonal
at `O(N / (1 + log N)^{9/4}) = o(W)`; see
`twinPrimeConjecture_of_splitWellFactorable_randomWalk_twoPoint_and_roughPartSlices` and
`eventually_subBV_typeIIBoxSum_le_rpow199_div_200_of_randomWalk` in
`BilinearR1R2CollapseAndLiteratureSieveBridge.lean` for the `IsOddSplitWellFactorable J` upgrade and
polynomial `N^{199/200}` Type-II bound). -/
theorem twinPrimeConjecture_of_randomWalk_twoPoint_topBandMaynardII_and_roughPartSlices
    {C₂ C_BV C_rw θ_switch ε : ℝ} (J B : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCrw : 0 ≤ C_rw)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hrem_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ E_switch_rem N)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorableSum J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
        ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
        ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
            (fun x => Nat.Coprime x e),
          (∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2 ≤
            (C_rw * (1 + Real.log (N : ℝ)) ^ B) *
              (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_switch_rem N)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hev_sc := (Filter.eventually_ge_atTop 1).and
    (eventually_subBV_randomWalk_scale_le_rpow61 hCrw B)
  refine twinPrimeConjecture_of_twoPointMeanSquare_topBandMaynardII_and_roughPartSlices
    (C_ms := 1) J hC₂ hCBV zero_le_one hθ hε_hi
    M_BV hM_nn hM_ap hbv_liouville D_switch lamPlus E_disc E_switch_main E_switch_rem hrem_nn ?_
  refine (hfreq.and_eventually hev_sc).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hrwN, h10⟩, hN1, hsc1, hsc2⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  have hL_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
  have hR_nn : 0 ≤ C_rw * (1 + Real.log (N : ℝ)) ^ B := mul_nonneg hCrw (pow_nonneg hL_nn B)
  exact ((weightedLongInnerTwoPointSqSum_le_of_randomWalk hR_nn hrwN).2.trans hsc1).trans hsc2

end TruthMines.TwinPrimeParityBarrier
