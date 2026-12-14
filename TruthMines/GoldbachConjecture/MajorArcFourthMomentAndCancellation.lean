module

public import TruthMines.GoldbachConjecture.HalfSpectrumVarianceAndSieveCoupling

/-!
# Enlarged Major-Arc Fourth-Moment Subtraction ($Q_0 \ge 6$), Singular-Series $L^2$-Cancellation & Sublinear ($o(X)$) Exceptional-Set Reduction

This tenth module of the `GoldbachConjecture` flagship campaign advances the half-spectrum
dispersion inequality of `HalfSpectrumVarianceAndSieveCoupling.lean`:
$$\sum_{m \in \operatorname{range} K}
    \bigl(\mathcal{D}_{\mathfrak{m}}(2K, X, \Lambda_{\mathrm{odd}}, m)\bigr)^2
  + \frac{1}{K} \sum_{r \in \operatorname{range} K \cap \mathfrak{M}}
      \|S_{2K, X, \Lambda_{\mathrm{odd}}}(r)\|^4
  \le \sum_{m \in \operatorname{Icc} 1 (X - 1)}
      \bigl(\operatorname{truncatedGoldbachConv}_X(\Lambda_{\mathrm{odd}}, 2m)\bigr)^2$$
by evaluating and lower-bounding the subtracted major-arc fourth moment across enlarged moduli
$Q_0 \ge 6$ ($2 \mid Q_0 \mid K$), proving exact algebraic matching between the major-arc
fourth-moment Euler product and the physical-space mean square of the truncated singular series
$\mathfrak{S}_{Q_0}(2m)^2$, and establishing the unconditional dyadic-to-cumulative $o(X)$
exceptional-set stitching mechanism.

## Main unconditional results
1. **Exact $Q_0 = 6$ Arithmetic Reduction (`q ∈ {1, 2, 3, 6}`)**:
   - `oddPrimeCountAP_six_one_eq_three_one`, `oddPrimeCountAP_six_five_eq_three_two`,
     `oddPrimeCountAP_three_zero_eq`, `oddPrimeCountAP_three_one_add_two_eq`, &
     `abs_oddPrimeCountAP_mod_six_le_of_chi3`:
     reduces all four squarefree divisors $q \in \{1, 2, 3, 6\}$ of $Q_0 = 6$ simultaneously to
     Chebyshev $\psi(t)$ plus the single real quadratic character sum
     $\psi_{\mathrm{odd}}(t, \chi_3) = \psi_{\mathrm{odd}}(t; 3, 1) - \psi_{\mathrm{odd}}(t; 3, 2)$.
2. **Major-Arc Fourth-Moment Series $\mathfrak{S}_4(Q_0)$, Euler Product, $Q_0 \ge 6$ Growth &
   Exact Physical-Space Singular-Series Mean-Square Identity**:
   - `majorArcFourthMomentSeries_eq_euler_prod`:
     $\mathfrak{S}_4(Q_0) = \sum_{q \mid Q_0,\, \mu^2(q)=1} \varphi(q)^{-3}
       = \prod_{p \mid Q_0} \bigl(1 + (p - 1)^{-3}\bigr)$.
   - `nine_fourths_le_majorArcFourthMomentSeries_of_six_dvd`:
     $\mathfrak{S}_4(Q_0) \ge 9/4$ whenever $6 \mid Q_0$ ($Q_0 \ne 0$).
   - `sum_range_sq_truncatedSingularSeries_two_mul`:
     for every squarefree even $Q_0$,
     $$\frac{1}{Q_0} \sum_{m \in \operatorname{range} Q_0}
         \bigl(\mathfrak{S}_{Q_0}(2m)\bigr)^2
       = 2 \cdot \mathfrak{S}_4(Q_0),$$
     proving exact term-by-term Euler-product matching between physical-space convolution squares
     and the major-arc fourth moment across all primorial levels $Q_0 \ge 6$.
3. **Exact Archimedean Fourth-Moment Parseval Identity, Tail Bound & Matched Cancellation**:
   - `fullSpectrum_flatExpSum_l4_eq` & `sum_Icc_flatExpSum_l4_ge`:
     $\frac{1}{M} \sum_{|h| \le H} \|U_{M, X}(h)\|^4 \ge
       \frac{(X - 1)(2(X - 1)^2 + 1)}{3} - \frac{M^3}{24 H^3}$.
   - `halfSpectrum_majorArc_l4_ge_model_sub_harmonic` &
     `sum_range_sq_signedMinorArcExcess_le_cancelled_fourthMoment`:
     subtracts the $Q_0 \ge 6$ major-arc fourth moment directly from the physical-space even
     convolution squares with $(q, h)$-harmonically resolved AP perturbation control.
4. **Unconditional Sublinear ($o(X)$) Exceptional-Set Mechanism & Dyadic-to-Cumulative Stitching**:
   - `sum_Icc_oddVonMangoldt_sq_le` & `card_dyadicGoldbachFailures_le_of_minorArc_sup`:
     couples Parseval $L^2 \le \frac{15}{8} X \log X$ with minor-arc sup-norm decay.
   - `goldbachFailuresUpTo_card_eq_sum_dyadic`, `goldbachFailuresUpTo_eq_empty_of_le_1024`, &
     `tendsto_goldbachFailuresUpTo_div_self_zero_of_dyadic`:
     exact disjoint dyadic decomposition proving unconditionally that sublinear dyadic decay
     $|\operatorname{dyadicGoldbachFailures}(X)| = o(X)$ implies natural-density zero
     $|\operatorname{goldbachFailuresUpTo}(X)| = o(X)$ across all even integers $4 \le n \le X$.
-/

@[expose] public section

namespace TruthMines.GoldbachConjecture

open Finset

/-! ## 1. Exact $Q_0 = 6$ Arithmetic Reduction (`q ∈ {1, 2, 3, 6}`) -/

/-- Because `oddVonMangoldt n` vanishes for even `n`, the residue class `n ≡ 1 (mod 6)` has the
exact same `oddVonMangoldt` sum as `n ≡ 1 (mod 3)`. -/
theorem oddPrimeCountAP_six_one_eq_three_one (t : ℕ) :
    oddPrimeCountAP t 6 1 = oddPrimeCountAP t 3 1 := by
  unfold oddPrimeCountAP
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases he : Even n
  · rw [oddVonMangoldt_eq_ite_even]
    simp [he]
  · have hodd : n % 2 = 1 := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exfalso; exact he ⟨k, by ring⟩
      · omega
    have hiff : (n % 6 = 1) ↔ (n % 3 = 1) := by omega
    by_cases h3 : n % 3 = 1
    · simp [hiff.mpr h3, h3]
    · simp [mt hiff.mp h3, h3]

/-- Because `oddVonMangoldt n` vanishes for even `n`, the residue class `n ≡ 5 (mod 6)` has the
exact same `oddVonMangoldt` sum as `n ≡ 2 (mod 3)`. -/
theorem oddPrimeCountAP_six_five_eq_three_two (t : ℕ) :
    oddPrimeCountAP t 6 5 = oddPrimeCountAP t 3 2 := by
  unfold oddPrimeCountAP
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases he : Even n
  · rw [oddVonMangoldt_eq_ite_even]
    simp [he]
  · have hodd : n % 2 = 1 := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exfalso; exact he ⟨k, by ring⟩
      · omega
    have hiff : (n % 6 = 5) ↔ (n % 3 = 2) := by omega
    by_cases h3 : n % 3 = 2
    · simp [hiff.mpr h3, h3]
    · simp [mt hiff.mp h3, h3]

/-- Exact evaluation of `oddPrimeCountAP t 3 0`: the only prime powers divisible by `3` are powers
`3^k` (`1 ≤ k ≤ ⌊log₃ t⌋`), all of which are odd, so `oddPrimeCountAP t 3 0 = ⌊log₃ t⌋ * log 3`. -/
theorem oddPrimeCountAP_three_zero_eq (t : ℕ) :
    oddPrimeCountAP t 3 0 = (Nat.log 3 t : ℝ) * Real.log 3 := by
  unfold oddPrimeCountAP
  let S := (Icc 1 t).filter (fun n => n % 3 = 0 ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_eq :
      ∑ n ∈ (Icc 1 t).filter (fun n => n % 3 = 0), oddVonMangoldt n =
        ∑ _n ∈ S, Real.log 3 := by
    rw [sum_filter]
    have h1 :
        ∑ n ∈ Icc 1 t, (if n % 3 = 0 then oddVonMangoldt n else 0) =
          ∑ n ∈ Icc 1 t,
            (if n % 3 = 0 ∧ ArithmeticFunction.vonMangoldt n ≠ 0 then Real.log 3 else 0) := by
      refine sum_congr rfl fun n _ => ?_
      by_cases hm3 : n % 3 = 0
      · by_cases hv0 : ArithmeticFunction.vonMangoldt n = 0
        · unfold oddVonMangoldt coprimeVonMangoldt
          simp [hm3, hv0]
        · simp only [hm3, hv0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv0
          rcases hpp with ⟨p, k, hp, hk, rfl⟩
          have hp_nat : Nat.Prime p := hp.nat_prime
          have hdvd3 : 3 ∣ p ^ k := Nat.dvd_of_mod_eq_zero hm3
          have h3_dvd_p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hdvd3
          have hp3 : p = 3 := (hp_nat.dvd_iff_eq (by decide)).mp h3_dvd_p
          subst hp3
          have hcop2 : Nat.Coprime (3 ^ k) 2 := Nat.Coprime.pow_left k (by decide)
          unfold oddVonMangoldt
          rw [coprimeVonMangoldt_of_coprime hcop2,
            ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
          norm_num
      · simp [hm3]
    rw [h1, ← sum_filter]
  rw [hS_eq]
  have hS_img : S = (Icc 1 (Nat.log 3 t)).image (fun k => 3 ^ k) := by
    ext n
    simp only [S, mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn1, hnt⟩, hm3, hv0⟩
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv0
      rcases hpp with ⟨p, k, hp, hk, rfl⟩
      have hp_nat : Nat.Prime p := hp.nat_prime
      have h3_dvd_p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hm3)
      have hp3 : p = 3 := (hp_nat.dvd_iff_eq (by decide)).mp h3_dvd_p
      subst hp3
      have hk_le : k ≤ Nat.log 3 t := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hnt
      exact ⟨k, ⟨hk, hk_le⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkt⟩, rfl⟩
      have hpow_le : 3 ^ k ≤ t := by
        have ht_ne0 : t ≠ 0 := by
          intro ht0; subst ht0; simp at hkt; omega
        exact (Nat.le_log_iff_pow_le (by decide) ht_ne0).mp hkt
      have hpow_ge1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      have hm3 : 3 ^ k % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega : k ≠ 0))
      have hv_ne : ArithmeticFunction.vonMangoldt (3 ^ k) ≠ 0 := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
          ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
        exact (Real.log_pos (by norm_num)).ne'
      exact ⟨⟨hpow_ge1, hpow_le⟩, hm3, hv_ne⟩
  rw [hS_img, sum_const, card_image_of_injective _ (Nat.pow_right_injective (by decide : 2 ≤ 3)),
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- **Exact Conservation Law for `oddPrimeCountAP` Modulo `3`**:
`oddPrimeCountAP t 3 1 + oddPrimeCountAP t 3 2 = ψ(t) - ⌊log₂ t⌋ * log 2 - ⌊log₃ t⌋ * log 3`. -/
theorem oddPrimeCountAP_three_one_add_two_eq (t : ℕ) :
    oddPrimeCountAP t 3 1 + oddPrimeCountAP t 3 2 =
      Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 -
        (Nat.log 3 t : ℝ) * Real.log 3 := by
  have hpart :
      oddPrimeCountAP t 3 0 + oddPrimeCountAP t 3 1 + oddPrimeCountAP t 3 2 =
        ∑ n ∈ Icc 1 t, oddVonMangoldt n := by
    unfold oddPrimeCountAP
    rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · simp [h0]
    · simp [h1]
    · simp [h2]
  rw [sum_Icc_oddVonMangoldt_eq_psi_sub, oddPrimeCountAP_three_zero_eq] at hpart
  linarith

/-- Odd prime-power sum twisted by the primitive quadratic Dirichlet character `χ₃` modulo `3`:
`ψ_odd(t, χ₃) = ψ_odd(t; 3, 1) - ψ_odd(t; 3, 2)`. -/
noncomputable def oddChi3Sum (t : ℕ) : ℝ :=
  oddPrimeCountAP t 3 1 - oddPrimeCountAP t 3 2

private lemma abs_half_linear_le {A B C : ℝ} (hB : 0 ≤ B) :
    |(1 / 2 : ℝ) * A - (1 / 2 : ℝ) * B + (1 / 2 : ℝ) * C| ≤
      |A| + (1 / 2 : ℝ) * (B + |C|) ∧
    |(1 / 2 : ℝ) * A - (1 / 2 : ℝ) * B - (1 / 2 : ℝ) * C| ≤
      |A| + (1 / 2 : ℝ) * (B + |C|) := by
  have hA1 := le_abs_self A
  have hA2 := neg_le_abs A
  have hA_nn := abs_nonneg A
  have hC1 := le_abs_self C
  have hC2 := neg_le_abs C
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **Simultaneous Mod-`6` AP Error Reduction (`q ∈ {1, 2, 3, 6}`)**:
for every `t : ℕ`, every squarefree divisor `q ∣ 6`, and every coprime residue `b ∈ [0, q)`,
`|oddPrimeCountAP t q b - t / φ(q)|` is bounded purely in terms of the unconditional Chebyshev
discrepancy `|(ψ(t) - ⌊log₂ t⌋ log 2) - t|`, `⌊log₃ t⌋ log 3`, and `(1 / 2) |oddChi3Sum t|`. -/
theorem abs_oddPrimeCountAP_mod_six_le_of_chi3 (t : ℕ) {q b : ℕ}
    (hq : q ∈ (6 : ℕ).divisors.filter Squarefree)
    (hb : b ∈ (range q).filter q.Coprime) :
    |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤
      |Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 - (t : ℝ)| +
        (1 / 2 : ℝ) * ((Nat.log 3 t : ℝ) * Real.log 3 + |oddChi3Sum t|) := by
  have hlog3_nn : 0 ≤ (Nat.log 3 t : ℝ) * Real.log 3 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hextra_nn : 0 ≤ (1 / 2 : ℝ) * ((Nat.log 3 t : ℝ) * Real.log 3 + |oddChi3Sum t|) :=
    mul_nonneg (by norm_num) (add_nonneg hlog3_nn (abs_nonneg _))
  have hdiv6 : q ∈ ({1, 2, 3, 6} : Finset ℕ) := by
    have hd : q ∈ (6 : ℕ).divisors := (mem_filter.mp hq).1
    have h6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
    rwa [h6] at hd
  rcases mem_filter.mp hb with ⟨hb_lt, hb_cop⟩
  rw [mem_range] at hb_lt
  have hsum3 := oddPrimeCountAP_three_one_add_two_eq t
  have hdiff3 : oddPrimeCountAP t 3 1 - oddPrimeCountAP t 3 2 = oddChi3Sum t := rfl
  have hhalf := abs_half_linear_le (A := Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 - (t : ℝ))
    (C := oddChi3Sum t) hlog3_nn
  simp only [mem_insert, mem_singleton] at hdiv6
  rcases hdiv6 with rfl | rfl | rfl | rfl
  · have hb0 : b = 0 := by omega
    subst hb0
    have htot1 : ((1 : ℕ).totient : ℝ) = 1 := by
      have : (1 : ℕ).totient = 1 := by decide
      exact_mod_cast this
    rw [oddPrimeCountAP_one_zero_eq_psi_sub, htot1, div_one]
    linarith
  · have hb1 : b = 1 := by
      by_cases h0 : b = 0
      · subst h0; norm_num at hb_cop
      · omega
    subst hb1
    have htot2 : ((2 : ℕ).totient : ℝ) = 1 := by
      have : (2 : ℕ).totient = 1 := by decide
      exact_mod_cast this
    rw [oddPrimeCountAP_two_one_eq_psi_sub, htot2, div_one]
    linarith
  · have htot3 : ((3 : ℕ).totient : ℝ) = 2 := by
      have : (3 : ℕ).totient = 2 := by decide
      exact_mod_cast this
    rw [htot3]
    have hb12 : b = 1 ∨ b = 2 := by
      by_cases h0 : b = 0
      · subst h0; norm_num at hb_cop
      · omega
    rcases hb12 with rfl | rfl
    · have h1 : oddPrimeCountAP t 3 1 - (t : ℝ) / 2 =
          (1 / 2 : ℝ) * (Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 - (t : ℝ)) -
            (1 / 2 : ℝ) * ((Nat.log 3 t : ℝ) * Real.log 3) +
            (1 / 2 : ℝ) * oddChi3Sum t := by linarith
      rw [h1]; exact hhalf.1
    · have h2 : oddPrimeCountAP t 3 2 - (t : ℝ) / 2 =
          (1 / 2 : ℝ) * (Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 - (t : ℝ)) -
            (1 / 2 : ℝ) * ((Nat.log 3 t : ℝ) * Real.log 3) -
            (1 / 2 : ℝ) * oddChi3Sum t := by linarith
      rw [h2]; exact hhalf.2
  · have htot6 : ((6 : ℕ).totient : ℝ) = 2 := by
      have : (6 : ℕ).totient = 2 := by decide
      exact_mod_cast this
    rw [htot6]
    have hb15 : b = 1 ∨ b = 5 := by
      have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hb_cop; decide
      · exact Or.inl rfl
      · exfalso; revert hb_cop; decide
      · exfalso; revert hb_cop; decide
      · exfalso; revert hb_cop; decide
      · exact Or.inr rfl
    rcases hb15 with rfl | rfl
    · rw [oddPrimeCountAP_six_one_eq_three_one]
      have h1 : oddPrimeCountAP t 3 1 - (t : ℝ) / 2 =
          (1 / 2 : ℝ) * (Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 - (t : ℝ)) -
            (1 / 2 : ℝ) * ((Nat.log 3 t : ℝ) * Real.log 3) +
            (1 / 2 : ℝ) * oddChi3Sum t := by linarith
      rw [h1]; exact hhalf.1
    · rw [oddPrimeCountAP_six_five_eq_three_two]
      have h2 : oddPrimeCountAP t 3 2 - (t : ℝ) / 2 =
          (1 / 2 : ℝ) * (Chebyshev.psi (t : ℝ) - (Nat.log 2 t : ℝ) * Real.log 2 - (t : ℝ)) -
            (1 / 2 : ℝ) * ((Nat.log 3 t : ℝ) * Real.log 3) -
            (1 / 2 : ℝ) * oddChi3Sum t := by linarith
      rw [h2]; exact hhalf.2

/-! ## 2. Major-Arc Fourth-Moment Series $\mathfrak{S}_4(Q_0)$ & Singular-Series $L^2$ Identity -/

/-- Major-arc fourth-moment arithmetic factor at level `Q₀`:
`𝔖_4(Q₀) = ∑_{q ∣ Q₀, Squarefree q} 1 / φ(q)^3`. -/
noncomputable def majorArcFourthMomentSeries (Q₀ : ℕ) : ℝ :=
  ∑ q ∈ Q₀.divisors.filter Squarefree, 1 / (q.totient : ℝ) ^ 3

theorem majorArcFourthMomentSeries_nonneg (Q₀ : ℕ) :
    0 ≤ majorArcFourthMomentSeries Q₀ := by
  unfold majorArcFourthMomentSeries
  exact sum_nonneg fun _ _ => by positivity

/-- Monotonicity of `majorArcFourthMomentSeries` under divisibility (`Q₁ ∣ Q₂`, `Q₂ ≠ 0`). -/
theorem majorArcFourthMomentSeries_le_of_dvd {Q₁ Q₂ : ℕ}
    (hQ₂ : Q₂ ≠ 0) (hdvd : Q₁ ∣ Q₂) :
    majorArcFourthMomentSeries Q₁ ≤ majorArcFourthMomentSeries Q₂ := by
  unfold majorArcFourthMomentSeries
  refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun _ _ _ => by positivity)
  rcases mem_filter.mp hq with ⟨hq_div, hsq⟩
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hq_div).1.trans hdvd, hQ₂⟩, hsq⟩

private lemma prod_one_add_Local_eq_sum_powerset {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    ∏ x ∈ s, (1 + f x) = ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has, ih, powerset_insert, sum_union]
    · have himg :
          ∑ t ∈ s.powerset.image (insert a), ∏ x ∈ t, f x =
            f a * ∑ t ∈ s.powerset, ∏ x ∈ t, f x := by
        rw [sum_image, mul_sum]
        · refine sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun hmem => has ((mem_powerset.mp ht) hmem)
          rw [prod_insert hat]
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha₁ : a ∉ t₁ := fun h => has ((mem_powerset.mp ht₁) h)
          have ha₂ : a ∉ t₂ := fun h => has ((mem_powerset.mp ht₂) h)
          have h1 : (insert a t₁).erase a = (insert a t₂).erase a :=
            congrArg (fun u => u.erase a) heq
          rwa [erase_insert ha₁, erase_insert ha₂] at h1
      rw [himg]
      ring
    · rw [disjoint_left]
      intro t ht1 ht2
      have hat : a ∉ t := fun h => has ((mem_powerset.mp ht1) h)
      rcases mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact hat (mem_insert_self a u)

private lemma totient_prod_primes_cube {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    1 / ((∏ p ∈ S, p).totient : ℝ) ^ 3 =
      ∏ p ∈ S, (1 / ((p - 1 : ℕ) : ℝ) ^ 3) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    have hp : Nat.Prime p := hS p (mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hT q hq)).mpr fun heq => hpT (heq ▸ hq)
    rw [prod_insert hpT, prod_insert hpT, Nat.totient_mul hcop, Nat.totient_prime hp,
      Nat.cast_mul, mul_pow, ← ih hT]
    ring

/-- **Exact Euler Product for `majorArcFourthMomentSeries Q₀`**:
for every `Q₀ ≠ 0`,
`majorArcFourthMomentSeries Q₀ = ∏_{p ∈ Q₀.primeFactors} (1 + 1 / (p - 1)^3)`. -/
theorem majorArcFourthMomentSeries_eq_euler_prod {Q₀ : ℕ} (hQ : Q₀ ≠ 0) :
    majorArcFourthMomentSeries Q₀ =
      ∏ p ∈ Q₀.primeFactors, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3) := by
  classical
  rw [prod_one_add_Local_eq_sum_powerset]
  unfold majorArcFourthMomentSeries
  -- Biject `Q₀.primeFactors.powerset` onto `Q₀.divisors.filter Squarefree` via `S ↦ ∏ p ∈ S, p`.
  symm
  refine sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ Q₀.primeFactors := mem_powerset.mp hS
    have hpr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have hdvd : (∏ p ∈ S, p) ∣ Q₀ :=
      (prod_dvd_prod_of_subset S Q₀.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd Q₀)
    have hsq : Squarefree (∏ p ∈ S, p) := by
      clear hS hsub hdvd
      induction S using Finset.induction_on with
      | empty => exact squarefree_one
      | @insert p T hpT ih =>
        have hp : Nat.Prime p := hpr p (mem_insert_self p T)
        have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hpr q (mem_insert_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp (hT q hq)).mpr fun heq => hpT (heq ▸ hq)
        rw [prod_insert hpT]
        exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hT⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hQ⟩, hsq⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hsub₁ := mem_powerset.mp hS₁
    have hsub₂ := mem_powerset.mp hS₂
    have hpf : ∀ S : Finset ℕ, S ⊆ Q₀.primeFactors → (∏ p ∈ S, p).primeFactors = S := by
      intro S hsub
      ext q
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq_pr, hdvd, _⟩
        rcases (hq_pr.prime.dvd_finsetProd_iff id).mp hdvd with ⟨p, hpS, hqp⟩
        have hp_pr := Nat.prime_of_mem_primeFactors (hsub hpS)
        have hqp_eq : q = p := ((hp_pr.dvd_iff_eq hq_pr.ne_one).mp hqp).symm
        rwa [hqp_eq]
      · intro hqS
        have hq_pr := Nat.prime_of_mem_primeFactors (hsub hqS)
        have hprod_pos : 0 < ∏ p ∈ S, p :=
          prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        exact ⟨hq_pr, dvd_prod_of_mem id hqS, hprod_pos.ne'⟩
    calc
      S₁ = (∏ p ∈ S₁, p).primeFactors := (hpf S₁ hsub₁).symm
      _ = (∏ p ∈ S₂, p).primeFactors := by rw [heq]
      _ = S₂ := hpf S₂ hsub₂
  · intro q hq
    rcases mem_filter.mp hq with ⟨hq_div, hsq⟩
    have hdvd : q ∣ Q₀ := (Nat.mem_divisors.mp hq_div).1
    refine ⟨q.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_q, _⟩
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_q.trans hdvd, hQ⟩
  · intro S hS
    have hsub := mem_powerset.mp hS
    exact (totient_prod_primes_cube fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)).symm

/-- Exact evaluation `majorArcFourthMomentSeries 2 = 2`. -/
theorem majorArcFourthMomentSeries_two :
    majorArcFourthMomentSeries 2 = 2 := by
  rw [majorArcFourthMomentSeries_eq_euler_prod (by decide)]
  have hpf : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
  rw [hpf, prod_singleton]
  norm_num

/-- Exact evaluation `majorArcFourthMomentSeries 6 = 9 / 4`. -/
theorem majorArcFourthMomentSeries_six :
    majorArcFourthMomentSeries 6 = (9 / 4 : ℝ) := by
  rw [majorArcFourthMomentSeries_eq_euler_prod (by decide)]
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    have h6 : (6 : ℕ) = 2 * 3 := rfl
    rw [h6, Nat.Coprime.primeFactors_mul (by decide : Nat.Coprime 2 3),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  rw [hpf, prod_insert (by decide), prod_singleton]
  norm_num

/-- **Enlarged-Modulus Fourth-Moment Factor Lower Bound (`Q₀ ≥ 6`, `6 ∣ Q₀`)**:
whenever `Q₀ ≠ 0` and `6 ∣ Q₀`, `9 / 4 ≤ majorArcFourthMomentSeries Q₀`. -/
theorem nine_fourths_le_majorArcFourthMomentSeries_of_six_dvd {Q₀ : ℕ}
    (hQ : Q₀ ≠ 0) (h6 : 6 ∣ Q₀) :
    (9 / 4 : ℝ) ≤ majorArcFourthMomentSeries Q₀ := by
  rw [← majorArcFourthMomentSeries_six]
  exact majorArcFourthMomentSeries_le_of_dvd hQ h6

private lemma sum_range_mul_coprime_mod {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (hcop : Nat.Coprime p M) (F G : ℕ → ℝ) :
    ∑ m ∈ range (p * M), F (m % p) * G (m % M) =
      (∑ u ∈ range p, F u) * (∑ v ∈ range M, G v) := by
  let φ : ℕ → ℕ × ℕ := fun m => (m % p, m % M)
  have hmaps : (range (p * M)).image φ ⊆ range p ×ˢ range M := by
    intro uv huv
    rcases mem_image.mp huv with ⟨m, _, rfl⟩
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt m hp), mem_range.mpr (Nat.mod_lt m hM)⟩
  have hinj : Set.InjOn φ (range (p * M) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hlt₁ : m₁ < p * M := mem_range.mp hm₁
    have hlt₂ : m₂ < p * M := mem_range.mp hm₂
    rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨hmod_p, hmod_M⟩
    by_cases hle : m₁ ≤ m₂
    · have hdp : p ∣ m₂ - m₁ := by
        have h1 := Nat.div_add_mod m₁ p
        have h2 := Nat.div_add_mod m₂ p
        refine ⟨m₂ / p - m₁ / p, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdM : M ∣ m₂ - m₁ := by
        have h1 := Nat.div_add_mod m₁ M
        have h2 := Nat.div_add_mod m₂ M
        refine ⟨m₂ / M - m₁ / M, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hd_prod : p * M ∣ m₂ - m₁ := hcop.mul_dvd_of_dvd_of_dvd hdp hdM
      by_cases hdiff0 : m₂ - m₁ = 0
      · omega
      · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiff0) hd_prod
        omega
    · have hdp : p ∣ m₁ - m₂ := by
        have h1 := Nat.div_add_mod m₁ p
        have h2 := Nat.div_add_mod m₂ p
        refine ⟨m₁ / p - m₂ / p, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdM : M ∣ m₁ - m₂ := by
        have h1 := Nat.div_add_mod m₁ M
        have h2 := Nat.div_add_mod m₂ M
        refine ⟨m₁ / M - m₂ / M, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
      have hd_prod : p * M ∣ m₁ - m₂ := hcop.mul_dvd_of_dvd_of_dvd hdp hdM
      have hdiff_pos : 0 < m₁ - m₂ := by omega
      have := Nat.le_of_dvd hdiff_pos hd_prod
      omega
  have hcard : ((range (p * M)).image φ).card = (range p ×ˢ range M).card := by
    rw [card_image_of_injOn hinj, card_range, card_product, card_range, card_range]
  have himg_eq : (range (p * M)).image φ = range p ×ˢ range M :=
    eq_of_subset_of_card_le hmaps hcard.ge
  calc
    ∑ m ∈ range (p * M), F (m % p) * G (m % M)
        = ∑ uv ∈ (range (p * M)).image φ, F uv.1 * G uv.2 := by
          rw [sum_image hinj]
    _ = ∑ uv ∈ range p ×ˢ range M, F uv.1 * G uv.2 := by rw [himg_eq]
    _ = (∑ u ∈ range p, F u) * (∑ v ∈ range M, G v) := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun u _ => by dsimp only; exact (mul_sum _ _ _).symm

/-- **Exact Physical-Space Mean-Square Identity for `truncatedSingularSeries Q₀ (2 * m)`**:
for every squarefree even modulus `Q₀` (`Squarefree Q₀`, `2 ∣ Q₀`),
`(1 / Q₀) ∑_{m ∈ range Q₀} (truncatedSingularSeries Q₀ (2 * m))^2 =
  2 * majorArcFourthMomentSeries Q₀`.
This establishes exact term-for-term agreement between the physical-space singular-series mean
square and the major-arc fourth-moment Euler product across all primorial moduli `Q₀ ≥ 2`. -/
theorem sum_range_sq_truncatedSingularSeries_two_mul {Q₀ : ℕ}
    (hsq : Squarefree Q₀) (h2 : 2 ∣ Q₀) :
    (1 / (Q₀ : ℝ)) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2 =
      2 * majorArcFourthMomentSeries Q₀ := by
  classical
  have hQ : Q₀ ≠ 0 := hsq.ne_zero
  have hQR_ne : (Q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  rw [majorArcFourthMomentSeries_eq_euler_prod hQ]
  let loc : ℕ → ℕ → ℝ := fun p m =>
    (1 + ramanujanSum p (2 * m) / ((p - 1 : ℕ) : ℝ) ^ 2) ^ 2
  have hpt_sq : ∀ m : ℕ,
      (truncatedSingularSeries Q₀ (2 * m)) ^ 2 = ∏ p ∈ Q₀.primeFactors, loc p m := by
    intro m
    rw [truncatedSingularSeries_eq_euler_prod hQ (2 * m)]
    have hpow2 : ∀ S : Finset ℕ,
        (∏ p ∈ S, (1 + ramanujanSum p (2 * m) / ((p - 1 : ℕ) : ℝ) ^ 2)) ^ 2 =
          ∏ p ∈ S, loc p m := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert q T hqT ih => rw [prod_insert hqT, mul_pow, ih, prod_insert hqT]
    exact hpow2 Q₀.primeFactors
  have hloc_mod : ∀ p : ℕ, Nat.Prime p → ∀ m : ℕ, loc p m = loc p (m % p) := by
    intro p hp m
    dsimp [loc]
    rw [ramanujanSum_prime hp (2 * m), ramanujanSum_prime hp (2 * (m % p))]
    have hdvd_iff : (p ∣ 2 * m) ↔ (p ∣ 2 * (m % p)) := by
      have hdecomp : 2 * m = 2 * (m % p) + p * (2 * (m / p)) := by
        calc
          2 * m = 2 * (p * (m / p) + m % p) := by rw [Nat.div_add_mod]
          _ = 2 * (m % p) + p * (2 * (m / p)) := by ring
      rw [hdecomp, Nat.dvd_add_left (dvd_mul_right p (2 * (m / p)))]
    by_cases hd : p ∣ 2 * m
    · simp [hd, hdvd_iff.mp hd]
    · simp [hd, mt hdvd_iff.mpr hd]
  -- Evaluate the per-prime sum `∑ u ∈ range p, loc p u` for `p = 2` vs odd prime `p ≥ 3`.
  have hloc_sum : ∀ p : ℕ, Nat.Prime p →
      ∑ u ∈ range p, loc p u =
        if p = 2 then 8 else (p : ℝ) * (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3) := by
    intro p hp
    by_cases hp2 : p = 2
    · subst hp2
      have hr2 : range 2 = {0, 1} := by decide
      rw [hr2, sum_insert (by decide), sum_singleton]
      simp only [↓reduceIte]
      dsimp [loc]
      rw [ramanujanSum_prime Nat.prime_two (2 * 0), ramanujanSum_prime Nat.prime_two (2 * 1)]
      norm_num
    · simp only [hp2, ↓reduceIte]
      have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
      have h0_mem : (0 : ℕ) ∈ range p := mem_range.mpr hp.pos
      rw [← insert_erase h0_mem, sum_insert (notMem_erase 0 (range p))]
      have h0_val : loc p 0 = (1 + 1 / ((p - 1 : ℕ) : ℝ)) ^ 2 := by
        dsimp [loc]
        rw [ramanujanSum_prime hp (2 * 0)]
        simp only [mul_zero, dvd_zero, ↓reduceIte]
        have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
          have : 1 ≤ p - 1 := by omega
          exact_mod_cast (by omega : p - 1 ≠ 0)
        congr 1; field_simp [hp1_ne]
      have herase_val : ∀ u ∈ (range p).erase 0,
          loc p u = (1 - 1 / ((p - 1 : ℕ) : ℝ) ^ 2) ^ 2 := by
        intro u hu
        rcases mem_erase.mp hu with ⟨hu_ne0, hu_lt⟩
        rw [mem_range] at hu_lt
        have hndvd : ¬ (p ∣ 2 * u) := by
          intro hdvd
          rcases hp.dvd_mul.mp hdvd with h2p | hup
          · exact hp2 (((Nat.dvd_prime Nat.prime_two).mp h2p).resolve_left hp.ne_one)
          · exact not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hu_ne0) hup) hu_lt
        dsimp [loc]
        rw [ramanujanSum_prime hp (2 * u)]
        simp only [hndvd, ↓reduceIte]
        ring
      rw [h0_val, sum_congr rfl herase_val, sum_const, card_erase_of_mem h0_mem, card_range,
        nsmul_eq_mul]
      have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
        have h3p : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge3
        rw [hp1_cast]
        linarith
      rw [hp1_cast] at hp1_ne ⊢
      field_simp [hp1_ne]
      ring
  -- Factor `∑ m ∈ range (∏ p ∈ S, p), ∏ p ∈ S, loc p m` over any `S` of primes by CRT induction.
  have hcrt_prod : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∑ m ∈ range (∏ p ∈ S, p), ∏ p ∈ S, loc p m =
        ∏ p ∈ S, (∑ u ∈ range p, loc p u) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p T hpT ih =>
      intro hST
      have hp : Nat.Prime p := hST p (mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hST q (mem_insert_of_mem hq)
      set M : ℕ := ∏ q ∈ T, q
      have hM_pos : 0 < M := prod_pos fun q hq => (hT q hq).pos
      have hcop : Nat.Coprime p M :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp (hT q hq)).mpr fun heq => hpT (heq ▸ hq)
      rw [prod_insert hpT, prod_insert hpT]
      have hrew : ∀ m ∈ range (p * M),
          ∏ q ∈ insert p T, loc q m = loc p (m % p) * (∏ q ∈ T, loc q (m % M)) := by
        intro m _
        rw [prod_insert hpT, ← hloc_mod p hp m]
        congr 1
        refine prod_congr rfl fun q hq => ?_
        have hq_pr := hT q hq
        have hqM : q ∣ M := dvd_prod_of_mem id hq
        rw [hloc_mod q hq_pr m, hloc_mod q hq_pr (m % M), Nat.mod_mod_of_dvd m hqM]
      rw [sum_congr rfl hrew, sum_range_mul_coprime_mod hp.pos hM_pos hcop (loc p)
        (fun v => ∏ q ∈ T, loc q v), ih hT]
  -- Evaluate at `S = Q₀.primeFactors`, where `∏ p ∈ S, p = Q₀` and `2 ∈ S`.
  have hprod_Q : ∏ p ∈ Q₀.primeFactors, p = Q₀ := Nat.prod_primeFactors_of_squarefree hsq
  simp_rw [hpt_sq]
  have hrng : range Q₀ = range (∏ p ∈ Q₀.primeFactors, p) := by rw [hprod_Q]
  rw [hrng, hcrt_prod Q₀.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have h2_mem : 2 ∈ Q₀.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hQ⟩
  have hQ_eq_two_mul : (Q₀ : ℝ) = 2 * ((∏ p ∈ Q₀.primeFactors.erase 2, p : ℕ) : ℝ) := by
    have h1 : ∏ p ∈ Q₀.primeFactors, p = 2 * ∏ p ∈ Q₀.primeFactors.erase 2, p := by
      conv_lhs => rw [← insert_erase h2_mem]
      rw [prod_insert (notMem_erase 2 Q₀.primeFactors)]
    have h2' : Q₀ = 2 * ∏ p ∈ Q₀.primeFactors.erase 2, p := hprod_Q.symm.trans h1
    exact (congrArg (Nat.cast : ℕ → ℝ) h2').trans (by push_cast; rfl)
  conv_lhs =>
    rw [← insert_erase h2_mem, prod_insert (notMem_erase 2 Q₀.primeFactors)]
  conv_rhs =>
    rw [← insert_erase h2_mem, prod_insert (notMem_erase 2 Q₀.primeFactors)]
  rw [hloc_sum 2 Nat.prime_two]
  simp only [↓reduceIte]
  have hodd_prod :
      ∏ p ∈ Q₀.primeFactors.erase 2, (∑ u ∈ range p, loc p u) =
        ((∏ p ∈ Q₀.primeFactors.erase 2, p : ℕ) : ℝ) *
          ∏ p ∈ Q₀.primeFactors.erase 2, (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3) := by
    have hcongr :
        ∏ p ∈ Q₀.primeFactors.erase 2, (∑ u ∈ range p, loc p u) =
          ∏ p ∈ Q₀.primeFactors.erase 2, ((p : ℝ) * (1 + 1 / ((p - 1 : ℕ) : ℝ) ^ 3)) := by
      refine prod_congr rfl fun p hp => ?_
      rcases mem_erase.mp hp with ⟨hp_ne2, hpf⟩
      rw [hloc_sum p (Nat.prime_of_mem_primeFactors hpf)]
      simp only [hp_ne2, ↓reduceIte]
    rw [hcongr, prod_mul_distrib, Nat.cast_prod]
  rw [hodd_prod, hQ_eq_two_mul]
  set P_odd : ℝ := ((∏ p ∈ Q₀.primeFactors.erase 2, p : ℕ) : ℝ)
  have hP_ne : P_odd ≠ 0 := by
    have hpos : 0 < ∏ p ∈ Q₀.primeFactors.erase 2, p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have h2_factor : (1 + 1 / ((2 - 1 : ℕ) : ℝ) ^ 3) = 2 := by norm_num
  rw [h2_factor]
  field_simp [hP_ne]
  ring

/-! ## 3. Exact Archimedean Fourth-Moment Parseval Identity & High-Frequency Tail Bound -/

private lemma sum_tent_squares_eq (L : ℕ) :
    (∑ j ∈ Icc 1 L, (j : ℝ) ^ 2) + (∑ j ∈ Icc 1 (L - 1), (j : ℝ) ^ 2) =
      (L : ℝ) * (2 * (L : ℝ) ^ 2 + 1) / 3 := by
  induction L with
  | zero => simp
  | succ k ih =>
    have hsplit1 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : k + 1 ∉ Icc 1 k := by simp [mem_Icc]
    rw [hsplit1, sum_insert hnot1, Nat.add_sub_cancel]
    by_cases hk0 : k = 0
    · subst hk0; simp; norm_num
    · have hsplit2 : Icc 1 k = insert k (Icc 1 (k - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot2 : k ∉ Icc 1 (k - 1) := by simp [mem_Icc]; omega
      have h2_eq : ∑ j ∈ Icc 1 k, (j : ℝ) ^ 2 =
          (k : ℝ) ^ 2 + ∑ j ∈ Icc 1 (k - 1), (j : ℝ) ^ 2 := by
        conv_lhs => rw [hsplit2]
        rw [sum_insert hnot2]
      have hsum_prev :
          (∑ j ∈ Icc 1 k, (j : ℝ) ^ 2) + (∑ j ∈ Icc 1 k, (j : ℝ) ^ 2) =
            (k : ℝ) * (2 * (k : ℝ) ^ 2 + 1) / 3 + (k : ℝ) ^ 2 := by
        linarith
      push_cast
      linarith [show ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1) ^ 2 + 1) / 3 =
        (k : ℝ) * (2 * (k : ℝ) ^ 2 + 1) / 3 + (k : ℝ) ^ 2 + ((k : ℝ) + 1) ^ 2 by ring]

/-- **Exact Full-Spectrum Archimedean Fourth-Moment Parseval Identity**:
for every `1 ≤ X` and `2 * X ≤ M`,
`(1 / M) ∑_{r ∈ range M} ‖flatExpSum M X r‖^4 = (X - 1) * (2 * (X - 1)^2 + 1) / 3`. -/
theorem fullSpectrum_flatExpSum_l4_eq {M X : ℕ} (hX : 1 ≤ X) (hMX : 2 * X ≤ M) :
    (1 / (M : ℝ)) * ∑ r ∈ range M, ‖flatExpSum M X (r : ℤ)‖ ^ 4 =
      ((X - 1 : ℕ) : ℝ) * (2 * ((X - 1 : ℕ) : ℝ) ^ 2 + 1) / 3 := by
  have hM_pos : 0 < M := by omega
  let c : ℕ → ℂ := fun r => (flatExpSum M X (r : ℤ)) ^ 2
  have hpars := parseval_sub_spectrum_l2 hM_pos (Subset.refl (range M)) c
  have hrhs : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖c r‖ ^ 2 =
      (1 / (M : ℝ)) * ∑ r ∈ range M, ‖flatExpSum M X (r : ℤ)‖ ^ 4 := by
    congr 1
    refine sum_congr rfl fun r _ => by dsimp [c]; rw [norm_pow]; ring
  rw [← hrhs, ← hpars]
  set L : ℕ := X - 1
  -- Evaluate the modulus-`M` Fourier transform of `U_{M, X}(r)^2` at each `N ∈ range M`.
  have hfour : ∀ N ∈ range M,
      (1 / (M : ℂ)) * ∑ r ∈ range M, c r * eChar M (-((r : ℤ) * (N : ℤ))) =
        ((((Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L)).card : ℕ) : ℂ) := by
    intro N hN
    have hN_lt : N < M := mem_range.mp hN
    dsimp [c]
    unfold flatExpSum
    have hexp :
        ∑ r ∈ range M,
          (∑ a ∈ Icc 1 L, eChar M ((r : ℤ) * (a : ℤ))) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ))) =
        ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L,
          (∑ r ∈ range M, eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) := by
      have hpt : ∀ r : ℕ,
          (∑ a ∈ Icc 1 L, eChar M ((r : ℤ) * (a : ℤ))) ^ 2 * eChar M (-((r : ℤ) * (N : ℤ))) =
          ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L,
            eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ))) := by
        intro r
        rw [sq, sum_mul_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun b _ => ?_
        rw [← eChar_add, ← eChar_add]
        congr 1; ring
      simp_rw [hpt]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_comm
    rw [hexp]
    have hinner : ∀ a ∈ Icc 1 L,
        ∑ b ∈ Icc 1 L, (∑ r ∈ range M, eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) =
          if a < N ∧ N - a ≤ L then (M : ℂ) else 0 := by
      intro a ha
      rcases mem_Icc.mp ha with ⟨ha1, haL⟩
      have hstep :
          ∑ b ∈ Icc 1 L, (∑ r ∈ range M, eChar M ((r : ℤ) * ((a : ℤ) + (b : ℤ) - (N : ℤ)))) =
            ∑ b ∈ Icc 1 L, if a + b = N then (M : ℂ) else 0 := by
        refine sum_congr rfl fun b hb => ?_
        rcases mem_Icc.mp hb with ⟨hb1, hbL⟩
        have habs : |(a : ℤ) + (b : ℤ) - (N : ℤ)| < (M : ℤ) := by
          rw [abs_lt]; omega
        rw [sum_range_eChar hM_pos habs]
        have hiff : (a : ℤ) + (b : ℤ) - (N : ℤ) = 0 ↔ a + b = N := by omega
        by_cases hab : a + b = N
        · simp only [hiff.mpr hab, hab, ↓reduceIte]
        · simp only [mt hiff.mp hab, hab, ↓reduceIte]
      rw [hstep]
      by_cases hcond : a < N ∧ N - a ≤ L
      · simp only [hcond, and_self, ↓reduceIte]
        have hmem_b : N - a ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, hcond.2⟩
        have heq_b :
            (∑ b ∈ Icc 1 L, if a + b = N then (M : ℂ) else 0) =
              ∑ b ∈ Icc 1 L, if b = N - a then (M : ℂ) else 0 := by
          refine sum_congr rfl fun b _ => ?_
          have hb_iff : (a + b = N) ↔ (b = N - a) := by omega
          by_cases h : b = N - a
          · rw [h]
            have hadd : a + (N - a) = N := by omega
            simp [hadd]
          · simp only [mt hb_iff.mp h, h, ↓reduceIte]
        rw [heq_b, sum_ite_eq' (Icc 1 L) (N - a)]
        simp only [hmem_b, ↓reduceIte]
      · simp only [hcond, ↓reduceIte]
        refine sum_eq_zero fun b hb => ?_
        rcases mem_Icc.mp hb with ⟨hb1, hbL⟩
        have hne : a + b ≠ N := by omega
        simp only [hne, ↓reduceIte]
    rw [sum_congr rfl hinner, ← sum_filter, sum_const, nsmul_eq_mul]
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    field_simp [hMC]
  have hnorm_pt : ∀ N ∈ range M,
      ‖(1 / (M : ℂ)) * ∑ r ∈ range M, c r * eChar M (-((r : ℤ) * (N : ℤ)))‖ ^ 2 =
        ((((Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L)).card : ℕ) : ℝ) ^ 2 := by
    intro N hN
    rw [hfour N hN, Complex.norm_natCast]
  rw [sum_congr rfl hnorm_pt]
  -- Split `N ∈ range M` into `Icc 2 (L + 1)`, `Icc (L + 2) (2 * L)`, and outside (where card = 0).
  by_cases hL0 : L = 0
  · rw [hL0]
    simp
  · have h2L_lt_M : 2 * L < M := by omega
    let A_set := Icc 2 (L + 1)
    let B_set := Icc (L + 2) (2 * L)
    have hsub_AB : A_set ∪ B_set ⊆ range M := by
      intro N hN
      simp only [A_set, B_set, mem_union, mem_Icc, mem_range] at hN ⊢
      omega
    have hzero_outside : ∀ N ∈ range M, N ∉ A_set ∪ B_set →
        ((((Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L)).card : ℕ) : ℝ) ^ 2 = 0 := by
      intro N hN hnot
      simp only [A_set, B_set, mem_union, mem_Icc] at hnot
      have hemp : (Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L) = ∅ := by
        ext a
        simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
        omega
      rw [hemp, card_empty]
      norm_num
    rw [← sum_subset hsub_AB hzero_outside]
    have hdisj_AB : Disjoint A_set B_set := by
      rw [disjoint_left]
      intro N hA hB
      simp only [A_set, B_set, mem_Icc] at hA hB
      omega
    rw [sum_union hdisj_AB]
    have hA_eval : ∑ N ∈ A_set,
        ((((Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L)).card : ℕ) : ℝ) ^ 2 =
        ∑ j ∈ Icc 1 L, (j : ℝ) ^ 2 := by
      refine sum_bij (fun N _ => N - 1) ?_ ?_ ?_ ?_
      · intro N hN; rcases mem_Icc.mp hN with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro N₁ h₁ N₂ h₂ heq
        rcases mem_Icc.mp h₁ with ⟨_, _⟩; rcases mem_Icc.mp h₂ with ⟨_, _⟩; omega
      · intro j hj
        rcases mem_Icc.mp hj with ⟨hj1, hjL⟩
        exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro N hN
        rcases mem_Icc.mp hN with ⟨hN2, hNL1⟩
        have hfilt : (Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L) = Icc 1 (N - 1) := by
          ext a; simp only [mem_filter, mem_Icc]; omega
        rw [hfilt, Nat.card_Icc]
        have hc : N - 1 + 1 - 1 = N - 1 := by omega
        rw [hc]
    have hB_eval : ∑ N ∈ B_set,
        ((((Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L)).card : ℕ) : ℝ) ^ 2 =
        ∑ j ∈ Icc 1 (L - 1), (j : ℝ) ^ 2 := by
      refine sum_bij (fun N _ => 2 * L + 1 - N) ?_ ?_ ?_ ?_
      · intro N hN; rcases mem_Icc.mp hN with ⟨h1, h2⟩; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro N₁ h₁ N₂ h₂ heq
        rcases mem_Icc.mp h₁ with ⟨_, _⟩; rcases mem_Icc.mp h₂ with ⟨_, _⟩; omega
      · intro j hj
        rcases mem_Icc.mp hj with ⟨hj1, hjL⟩
        exact ⟨2 * L + 1 - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro N hN
        rcases mem_Icc.mp hN with ⟨hN_lo, hN_hi⟩
        have hfilt : (Icc 1 L).filter (fun a => a < N ∧ N - a ≤ L) = Icc (N - L) L := by
          ext a; simp only [mem_filter, mem_Icc]; omega
        rw [hfilt, Nat.card_Icc]
        have hc : L + 1 - (N - L) = 2 * L + 1 - N := by omega
        rw [hc]
    rw [hA_eval, hB_eval, sum_tent_squares_eq L]

private lemma inv_pow_four_le_telescoping {u : ℕ} (hu : 2 ≤ u) :
    1 / (u : ℝ) ^ 4 ≤
      (1 / 3 : ℝ) * (1 / ((u - 1 : ℕ) : ℝ) ^ 3 - 1 / (u : ℝ) ^ 3) := by
  have hu1_cast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  rw [hu1_cast]
  have huR : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hu1_pos : (0 : ℝ) < (u : ℝ) - 1 := by linarith
  have hrhs : (1 / 3 : ℝ) * (1 / ((u : ℝ) - 1) ^ 3 - 1 / (u : ℝ) ^ 3) =
      ((u : ℝ) ^ 3 - ((u : ℝ) - 1) ^ 3) / (3 * ((u : ℝ) - 1) ^ 3 * (u : ℝ) ^ 3) := by
    field_simp [hu_pos.ne', hu1_pos.ne']
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      ((u : ℝ) ^ 3 - ((u : ℝ) - 1) ^ 3) * (u : ℝ) ^ 4 -
        1 * (3 * ((u : ℝ) - 1) ^ 3 * (u : ℝ) ^ 3) =
      (u : ℝ) ^ 3 * (6 * ((u : ℝ) - 2) ^ 2 + 16 * ((u : ℝ) - 2) + 11) := by
    ring
  have hpoly_nn : 0 ≤ 6 * ((u : ℝ) - 2) ^ 2 + 16 * ((u : ℝ) - 2) + 11 := by
    nlinarith [sq_nonneg ((u : ℝ) - 2)]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) ^ 3) hpoly_nn]

private lemma sum_Icc_inv_pow_four_le {H L : ℕ} (hH : 1 ≤ H) :
    ∑ u ∈ Icc (H + 1) L, 1 / (u : ℝ) ^ 4 ≤ 1 / (3 * (H : ℝ) ^ 3) := by
  by_cases hHL : H + 1 ≤ L
  · have htele : ∀ m : ℕ, H + 1 ≤ m →
        ∑ u ∈ Icc (H + 1) m,
          (1 / 3 : ℝ) * (1 / ((u - 1 : ℕ) : ℝ) ^ 3 - 1 / (u : ℝ) ^ 3) =
        (1 / 3 : ℝ) * (1 / (H : ℝ) ^ 3 - 1 / (m : ℝ) ^ 3) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have hsing : Icc (H + 1) (H + 1) = {H + 1} := by
          ext x; simp only [mem_Icc, mem_singleton]; omega
        rw [hsing, sum_singleton, Nat.add_sub_cancel]
      | succ k hk ih =>
        have hsplit : Icc (H + 1) (k + 1) = insert (k + 1) (Icc (H + 1) k) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : k + 1 ∉ Icc (H + 1) k := by simp [mem_Icc]
        rw [hsplit, sum_insert hnot, ih, Nat.add_sub_cancel]
        ring
    calc
      ∑ u ∈ Icc (H + 1) L, 1 / (u : ℝ) ^ 4
          ≤ ∑ u ∈ Icc (H + 1) L,
              (1 / 3 : ℝ) * (1 / ((u - 1 : ℕ) : ℝ) ^ 3 - 1 / (u : ℝ) ^ 3) := by
            refine sum_le_sum fun u hu => ?_
            have hu2 : 2 ≤ u := by have := (mem_Icc.mp hu).1; omega
            exact inv_pow_four_le_telescoping hu2
      _ = (1 / 3 : ℝ) * (1 / (H : ℝ) ^ 3 - 1 / (L : ℝ) ^ 3) := htele L hHL
      _ ≤ 1 / (3 * (H : ℝ) ^ 3) := by
            have hL_nn : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 3 := by positivity
            have hr : (1 / 3 : ℝ) * (1 / (H : ℝ) ^ 3) = 1 / (3 * (H : ℝ) ^ 3) := by ring
            linarith
  · have hemp : Icc (H + 1) L = ∅ := Icc_eq_empty hHL
    rw [hemp, sum_empty]
    positivity

/-- **Truncated Archimedean Fourth-Moment Lower Bound**:
for every `1 ≤ X`, `2 * X ≤ M`, `1 ≤ H`, and `2 * H + 1 ≤ M`,
`(1 / M) ∑_{h ∈ Icc (-H) H} ‖flatExpSum M X h‖^4 ≥
  (X - 1) * (2 * (X - 1)^2 + 1) / 3 - M^3 / (24 * H^3)`. -/
theorem sum_Icc_flatExpSum_l4_ge {M X H : ℕ}
    (hX : 1 ≤ X) (hMX : 2 * X ≤ M) (hH : 1 ≤ H) (hHM : 2 * H + 1 ≤ M) :
    ((X - 1 : ℕ) : ℝ) * (2 * ((X - 1 : ℕ) : ℝ) ^ 2 + 1) / 3 -
        (M : ℝ) ^ 3 / (24 * (H : ℝ) ^ 3) ≤
      (1 / (M : ℝ)) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ ^ 4 := by
  have hM_pos : 0 < M := by omega
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  -- Embed `Icc (-H) H` into `range M` via `modNat M`.
  let W : Finset ℕ := (Icc (-(H : ℤ)) (H : ℤ)).image (modNat M)
  have hW_sub : W ⊆ range M := by
    intro r hr
    rcases mem_image.mp hr with ⟨h, _, rfl⟩
    exact modNat_mem_range hM_pos h
  have hinj : Set.InjOn (modNat M) (Icc (-(H : ℤ)) (H : ℤ) : Set ℤ) := by
    intro h₁ hh₁ h₂ hh₂ heq
    rcases mem_Icc.mp hh₁ with ⟨h1_lo, h1_hi⟩
    rcases mem_Icc.mp hh₂ with ⟨h2_lo, h2_hi⟩
    have hc1 := cast_modNat hM_pos h₁
    have hc2 := cast_modNat hM_pos h₂
    have hmod_eq : h₁ % (M : ℤ) = h₂ % (M : ℤ) := by
      rw [← hc1, ← hc2]; exact_mod_cast heq
    have hdvd : (M : ℤ) ∣ (h₁ - h₂) := Int.ModEq.dvd hmod_eq.symm
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have habs_k : 1 ≤ |k| := Int.one_le_abs hkne
      have habs_M : (M : ℤ) ≤ |(M : ℤ) * k| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hM_pos)]
        exact le_mul_of_one_le_right (by omega) habs_k
      rw [← hk] at habs_M
      have hlt : |h₁ - h₂| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      omega
    rw [hk0, mul_zero] at hk
    omega
  have hW_sum :
      ∑ r ∈ W, ‖flatExpSum M X (r : ℤ)‖ ^ 4 =
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ ^ 4 := by
    dsimp [W]
    rw [sum_image hinj]
    refine sum_congr rfl fun h _ => ?_
    have heq_U : flatExpSum M X ((modNat M h : ℕ) : ℤ) = flatExpSum M X h := by
      unfold flatExpSum
      refine sum_congr rfl fun n _ => eChar_modNat_mul hM_pos h (n : ℤ)
    rw [heq_U]
  -- Split `range M` into `W` and `range M \ W`.
  have hpart_full :
      ∑ r ∈ range M, ‖flatExpSum M X (r : ℤ)‖ ^ 4 =
        ∑ r ∈ W, ‖flatExpSum M X (r : ℤ)‖ ^ 4 +
          ∑ r ∈ range M \ W, ‖flatExpSum M X (r : ℤ)‖ ^ 4 := by
    rw [add_comm, sum_sdiff hW_sub]
  -- Every `r ∈ range M \ W` satisfies `H + 1 ≤ r` and `r ≤ M - H - 1`.
  have htail_range : ∀ r ∈ range M \ W, H + 1 ≤ r ∧ r ≤ M - H - 1 := by
    intro r hr
    rcases mem_sdiff.mp hr with ⟨hr_rng, hr_not⟩
    have hrM : r < M := mem_range.mp hr_rng
    constructor
    · by_contra hlt
      have hrH : r ≤ H := by omega
      apply hr_not
      refine mem_image.mpr ⟨(r : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      unfold modNat
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hrM)]
      exact Int.toNat_natCast r
    · by_contra hgt
      have hr_hi : M - H ≤ r := by omega
      apply hr_not
      refine mem_image.mpr ⟨(r : ℤ) - (M : ℤ), mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      unfold modNat
      have hmod : ((r : ℤ) - (M : ℤ)) % (M : ℤ) = (r : ℤ) := by
        have h1 : (r : ℤ) - (M : ℤ) = (r : ℤ) + (-1 : ℤ) * (M : ℤ) := by ring
        rw [h1, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hrM)]
      rw [hmod, Int.toNat_natCast]
  -- Partition `range M \ W` into `L_tail ⊆ Icc (H + 1) (M / 2)` and `R_tail` mapped injectively via `M - r` into `Icc (H + 1) (M / 2)`.
  let L_tail := (range M \ W).filter (fun r => r ≤ M / 2)
  let R_tail := (range M \ W).filter (fun r => ¬ (r ≤ M / 2))
  have hsplit_tail :
      ∑ r ∈ range M \ W, ‖flatExpSum M X (r : ℤ)‖ ^ 4 =
        ∑ r ∈ L_tail, ‖flatExpSum M X (r : ℤ)‖ ^ 4 +
          ∑ r ∈ R_tail, ‖flatExpSum M X (r : ℤ)‖ ^ 4 :=
    (sum_filter_add_sum_filter_not (range M \ W) (fun r => r ≤ M / 2) _).symm
  have hL_bound :
      ∑ r ∈ L_tail, ‖flatExpSum M X (r : ℤ)‖ ^ 4 ≤
        ((M : ℝ) ^ 4 / 16) * ∑ u ∈ Icc (H + 1) (M / 2), 1 / (u : ℝ) ^ 4 := by
    have hL_sub : L_tail ⊆ Icc (H + 1) (M / 2) := by
      intro r hr
      rcases mem_filter.mp hr with ⟨hr_s, hr_half⟩
      exact mem_Icc.mpr ⟨(htail_range r hr_s).1, hr_half⟩
    calc
      ∑ r ∈ L_tail, ‖flatExpSum M X (r : ℤ)‖ ^ 4
          ≤ ∑ u ∈ L_tail, ((M : ℝ) ^ 4 / 16) * (1 / (u : ℝ) ^ 4) := by
            refine sum_le_sum fun r hr => ?_
            rcases mem_Icc.mp (hL_sub hr) with ⟨hr_lo, hr_hi⟩
            have h1 : (1 : ℤ) ≤ |(r : ℤ)| := by rw [abs_of_nonneg (Nat.cast_nonneg r)]; omega
            have h2 : 2 * |(r : ℤ)| ≤ (M : ℤ) := by rw [abs_of_nonneg (Nat.cast_nonneg r)]; omega
            have hnorm := norm_flatExpSum_le hM_pos X h1 h2
            rw [abs_of_nonneg (Nat.cast_nonneg r), Int.cast_natCast] at hnorm
            have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
            calc
              ‖flatExpSum M X (r : ℤ)‖ ^ 4 ≤ ((M : ℝ) / (2 * (r : ℝ))) ^ 4 := hpow
              _ = ((M : ℝ) ^ 4 / 16) * (1 / (r : ℝ) ^ 4) := by ring
      _ ≤ ∑ u ∈ Icc (H + 1) (M / 2), ((M : ℝ) ^ 4 / 16) * (1 / (u : ℝ) ^ 4) :=
            sum_le_sum_of_subset_of_nonneg hL_sub fun _ _ _ => by positivity
      _ = ((M : ℝ) ^ 4 / 16) * ∑ u ∈ Icc (H + 1) (M / 2), 1 / (u : ℝ) ^ 4 :=
            (mul_sum _ _ _).symm
  have hR_bound :
      ∑ r ∈ R_tail, ‖flatExpSum M X (r : ℤ)‖ ^ 4 ≤
        ((M : ℝ) ^ 4 / 16) * ∑ u ∈ Icc (H + 1) (M / 2), 1 / (u : ℝ) ^ 4 := by
    have hR_maps : R_tail.image (fun r => M - r) ⊆ Icc (H + 1) (M / 2) := by
      intro u hu
      rcases mem_image.mp hu with ⟨r, hr, rfl⟩
      rcases mem_filter.mp hr with ⟨hr_s, hr_gt⟩
      have hr_hi := (htail_range r hr_s).2
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hR_inj : Set.InjOn (fun r => M - r) (R_tail : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < M := mem_range.mp (mem_sdiff.mp (mem_filter.mp hr₁).1).1
      have h2 : r₂ < M := mem_range.mp (mem_sdiff.mp (mem_filter.mp hr₂).1).1
      dsimp only at heq
      omega
    calc
      ∑ r ∈ R_tail, ‖flatExpSum M X (r : ℤ)‖ ^ 4
          ≤ ∑ r ∈ R_tail, ((M : ℝ) ^ 4 / 16) * (1 / ((M - r : ℕ) : ℝ) ^ 4) := by
            refine sum_le_sum fun r hr => ?_
            rcases mem_filter.mp hr with ⟨hr_s, hr_gt⟩
            have hrM : r < M := mem_range.mp (mem_sdiff.mp hr_s).1
            have hr_hi := (htail_range r hr_s).2
            set u : ℕ := M - r
            have hu_lo : H + 1 ≤ u := by dsimp [u]; omega
            have hu_hi : u ≤ M / 2 := by dsimp [u]; omega
            have heq_U : flatExpSum M X (r : ℤ) = flatExpSum M X (-(u : ℤ)) := by
              unfold flatExpSum
              refine sum_congr rfl fun n _ => ?_
              have harg : (r : ℤ) * (n : ℤ) = (-(u : ℤ)) * (n : ℤ) + (n : ℤ) * (M : ℤ) := by
                have hu_cast : (u : ℤ) = (M : ℤ) - (r : ℤ) := Nat.cast_sub hrM.le
                rw [hu_cast]; ring
              rw [harg, eChar_add_int_mul M hM_pos]
            rw [heq_U]
            have h1 : (1 : ℤ) ≤ |-(u : ℤ)| := by
              rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg u)]; omega
            have h2 : 2 * |-(u : ℤ)| ≤ (M : ℤ) := by
              rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg u)]; omega
            have hnorm := norm_flatExpSum_le hM_pos X h1 h2
            rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg u), Int.cast_natCast] at hnorm
            have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
            calc
              ‖flatExpSum M X (-(u : ℤ))‖ ^ 4 ≤ ((M : ℝ) / (2 * (u : ℝ))) ^ 4 := hpow
              _ = ((M : ℝ) ^ 4 / 16) * (1 / (u : ℝ) ^ 4) := by ring
      _ = ∑ u ∈ R_tail.image (fun r => M - r), ((M : ℝ) ^ 4 / 16) * (1 / (u : ℝ) ^ 4) := by
            rw [sum_image hR_inj]
      _ ≤ ∑ u ∈ Icc (H + 1) (M / 2), ((M : ℝ) ^ 4 / 16) * (1 / (u : ℝ) ^ 4) :=
            sum_le_sum_of_subset_of_nonneg hR_maps fun _ _ _ => by positivity
      _ = ((M : ℝ) ^ 4 / 16) * ∑ u ∈ Icc (H + 1) (M / 2), 1 / (u : ℝ) ^ 4 :=
            (mul_sum _ _ _).symm
  have htail_total :
      (1 / (M : ℝ)) * ∑ r ∈ range M \ W, ‖flatExpSum M X (r : ℤ)‖ ^ 4 ≤
        (M : ℝ) ^ 3 / (24 * (H : ℝ) ^ 3) := by
    have hsum_u := sum_Icc_inv_pow_four_le (L := M / 2) hH
    have hraw : ∑ r ∈ range M \ W, ‖flatExpSum M X (r : ℤ)‖ ^ 4 ≤
        ((M : ℝ) ^ 4 / 8) * (1 / (3 * (H : ℝ) ^ 3)) := by
      have h1 : ∑ r ∈ range M \ W, ‖flatExpSum M X (r : ℤ)‖ ^ 4 ≤
          ((M : ℝ) ^ 4 / 8) * ∑ u ∈ Icc (H + 1) (M / 2), 1 / (u : ℝ) ^ 4 := by
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hsum_u (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hraw (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have hHR_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsimp : (1 / (M : ℝ)) * (((M : ℝ) ^ 4 / 8) * (1 / (3 * (H : ℝ) ^ 3))) =
        (M : ℝ) ^ 3 / (24 * (H : ℝ) ^ 3) := by
      field_simp [hMR_pos.ne', hHR_ne]; ring
    linarith
  have hfull := fullSpectrum_flatExpSum_l4_eq hX hMX
  rw [hpart_full, mul_add, hW_sum] at hfull
  linarith

/-- **Exact Factorization of the Model Major-Arc Fourth Moment**:
for every `Q₀ ≠ 0`, `M > 0`, `X`, and `H`,
`(1 / M) ∑_{(q, a, h) ∈ majorArcTriples Q₀ H} ‖majorArcLocalModel M X q h‖^4 =
  majorArcFourthMomentSeries Q₀ * ((1 / M) * ∑_{h ∈ Icc (-H) H} ‖flatExpSum M X h‖^4)`. -/
theorem majorArcModelFourthMoment_eq {M X Q₀ H : ℕ} (hQ : Q₀ ≠ 0) :
    (1 / (M : ℝ)) *
        ∑ t ∈ majorArcTriples Q₀ H, ‖majorArcLocalModel M X t.1 t.2.2‖ ^ 4 =
      majorArcFourthMomentSeries Q₀ *
        ((1 / (M : ℝ)) * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ ^ 4) := by
  unfold majorArcTriples
  have hdisj_q :
      (Q₀.divisors.filter Squarefree : Set ℕ).PairwiseDisjoint fun q =>
        ((range q).filter q.Coprime).biUnion fun a =>
          (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h) := by
    intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro t ht₁ ht₂
    rcases mem_biUnion.mp ht₁ with ⟨a₁, _, hh₁⟩
    rcases mem_image.mp hh₁ with ⟨h₁, _, rfl⟩
    rcases mem_biUnion.mp ht₂ with ⟨a₂, _, hh₂⟩
    rcases mem_image.mp hh₂ with ⟨h₂, _, heq⟩
    exact hne (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
  rw [sum_biUnion hdisj_q]
  have hinner_q : ∀ q ∈ Q₀.divisors.filter Squarefree,
      ∑ t ∈ (((range q).filter q.Coprime).biUnion fun a =>
          (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)),
        ‖majorArcLocalModel M X t.1 t.2.2‖ ^ 4 =
      (1 / (q.totient : ℝ) ^ 3) *
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ ^ 4 := by
    intro q hq
    rcases mem_filter.mp hq with ⟨hq_div, hsq⟩
    have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hq_div).1 (Nat.pos_of_ne_zero hQ)
    have hdisj_a :
        ((range q).filter q.Coprime : Set ℕ).PairwiseDisjoint fun a =>
          (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h) := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro t ht₁ ht₂
      rcases mem_image.mp ht₁ with ⟨h₁, _, rfl⟩
      rcases mem_image.mp ht₂ with ⟨h₂, _, heq⟩
      exact hne (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp heq).2).1.symm
    rw [sum_biUnion hdisj_a]
    have hpt_a : ∀ a ∈ (range q).filter q.Coprime,
        ∑ t ∈ ((Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)),
          ‖majorArcLocalModel M X t.1 t.2.2‖ ^ 4 =
        (1 / (q.totient : ℝ) ^ 4) *
          ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum M X h‖ ^ 4 := by
      intro a _
      have hinj_h : Set.InjOn (fun h : ℤ => (q, a, h)) (Icc (-(H : ℤ)) (H : ℤ) : Set ℤ) :=
        fun h₁ _ h₂ _ heq => (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp heq).2).2
      rw [sum_image hinj_h, mul_sum]
      refine sum_congr rfl fun h _ => ?_
      dsimp only
      rw [norm_majorArcLocalModel_eq hq_pos hsq h]
      ring
    rw [sum_congr rfl hpt_a, sum_const, ← Nat.totient_eq_card_coprime q, nsmul_eq_mul]
    have htot_ne : (q.totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
    field_simp [htot_ne]
  rw [sum_congr rfl hinner_q, ← sum_mul]
  unfold majorArcFourthMomentSeries
  ring

/-! ## 4. True Half-Spectrum Major-Arc Fourth-Moment Lower Bound & $Q_0 \ge 6$ Cancellation -/

/-- Half-spectrum folding of the major-arc fourth moment: for any `K > 0` and half-period-invariant
`𝓜 ⊆ range (2 * K)`,
`(1 / K) ∑_{r ∈ range K ∩ 𝓜} ‖S_{2K}(r)‖^4 = (1 / (2 K)) ∑_{r ∈ 𝓜} ‖S_{2K}(r)‖^4`. -/
theorem halfSpectrum_majorArc_l4_eq_fullSpectrum_majorArc_l4 {K : ℕ} (hK : 0 < K)
    (X : ℕ) {𝓜 : Finset ℕ} (hsub : 𝓜 ⊆ range (2 * K))
    (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜)) :
    (1 / (K : ℝ)) * ∑ r ∈ range K ∩ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 =
      (1 / ((2 * K : ℕ) : ℝ)) * ∑ r ∈ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  let L_set := range K ∩ 𝓜
  let U_set := L_set.image (fun r => r + K)
  have hpart : 𝓜 = L_set ∪ U_set := by
    ext x
    simp only [L_set, U_set, mem_union, mem_inter, mem_range, mem_image]
    constructor
    · intro hx
      have hx2K : x < 2 * K := mem_range.mp (hsub hx)
      by_cases hlt : x < K
      · exact Or.inl ⟨hlt, hx⟩
      · refine Or.inr ⟨x - K, ⟨by omega, ?_⟩, by omega⟩
        have hadd : x - K + K = x := by omega
        exact (hper (x - K) (by omega)).mpr (by rwa [hadd])
    · rintro (⟨_, hx⟩ | ⟨r, ⟨hrK, hr⟩, rfl⟩)
      · exact hx
      · exact (hper r hrK).mp hr
  have hdisj : Disjoint L_set U_set := by
    rw [disjoint_left]
    intro x hxL hxU
    have hxK : x < K := mem_range.mp (mem_inter.mp hxL).1
    rcases mem_image.mp hxU with ⟨r, _, rfl⟩
    omega
  have hinj : Set.InjOn (fun r => r + K) (L_set : Set ℕ) :=
    fun r₁ _ r₂ _ heq => by dsimp only at heq; omega
  conv_rhs => rw [hpart]
  rw [sum_union hdisj]
  have hU : ∑ x ∈ U_set, ‖expSum (2 * K) X oddVonMangoldt x‖ ^ 4 =
      ∑ r ∈ L_set, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
    dsimp [U_set]
    rw [sum_image hinj]
    refine sum_congr rfl fun r _ => ?_
    rw [expSum_oddVonMangoldt_add_half hK X r, norm_neg]
  rw [hU]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  field_simp [hKR]
  ring

/-- **Universal Quartic Norm Perturbation Inequality**:
for any complex numbers `z, w : ℂ`, `‖w‖^4 - 4 * ‖w‖^3 * ‖z - w‖ ≤ ‖z‖^4`. -/
theorem norm_pow_four_ge_sub_four_mul_cube (z w : ℂ) :
    ‖w‖ ^ 4 - 4 * ‖w‖ ^ 3 * ‖z - w‖ ≤ ‖z‖ ^ 4 := by
  set u : ℝ := ‖w‖
  set v : ℝ := ‖z‖
  set δ : ℝ := ‖z - w‖
  have hu : 0 ≤ u := norm_nonneg w
  have hv : 0 ≤ v := norm_nonneg z
  have htri : u ≤ v + δ := by
    dsimp [u, v, δ]
    have h1 : w = z - (z - w) := by ring
    calc
      ‖w‖ = ‖z - (z - w)‖ := congrArg norm h1
      _ ≤ ‖z‖ + ‖z - w‖ := norm_sub_le z (z - w)
  by_cases hle : u - δ ≤ 0
  · have hneg : u ^ 4 - 4 * u ^ 3 * δ ≤ 0 := by
      have h1 : u ≤ δ := by linarith
      have h2 : u ^ 3 * u ≤ u ^ 3 * δ := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 0 ≤ u ^ 4 := by positivity
      nlinarith [show u ^ 3 * u = u ^ 4 by ring]
    exact hneg.trans (by positivity : 0 ≤ v ^ 4)
  · push Not at hle
    have huv : u - δ ≤ v := by linarith
    have hpow : (u - δ) ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ hle.le huv 4
    have hconv : u ^ 4 - 4 * u ^ 3 * δ ≤ (u - δ) ^ 4 := by
      have hdiff : (u - δ) ^ 4 - (u ^ 4 - 4 * u ^ 3 * δ) =
          δ ^ 2 * ((2 * u - δ) ^ 2 + 2 * u ^ 2) := by ring
      nlinarith [sq_nonneg δ, sq_nonneg (2 * u - δ), sq_nonneg u]
    exact hconv.trans hpow

/-- Per-modulus $(q, h)$-harmonically summed fourth-moment perturbation envelope:
bounds `(1 / M) ∑_{a coprime q, |h| ≤ H} 4 * ‖V_{M, X}(q, h)‖^3 * ‖E(q, a, h)‖`. -/
noncomputable def majorArcFourthMomentModulusError (M X H : ℕ) (E : ℕ → ℝ) (q : ℕ) : ℝ :=
  let A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
    (q.totient : ℝ) * E q
  let B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E q * ((X - 1 : ℕ) : ℝ) / (M : ℝ)
  (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
    (A_q * (((X - 1 : ℕ) : ℝ) / (M : ℝ) + 1 + Real.log (H : ℝ)) + B_q * (H : ℝ))

private lemma norm_flatExpSum_le_sub_one (M X : ℕ) (h : ℤ) :
    ‖flatExpSum M X h‖ ≤ ((X - 1 : ℕ) : ℝ) := by
  unfold flatExpSum
  calc
    ‖∑ n ∈ Icc 1 (X - 1), eChar M (h * (n : ℤ))‖
        ≤ ∑ n ∈ Icc 1 (X - 1), ‖eChar M (h * (n : ℤ))‖ := norm_sum_le _ _
    _ = ∑ _n ∈ Icc 1 (X - 1), (1 : ℝ) := by
          refine sum_congr rfl fun n _ => norm_eChar M (h * (n : ℤ))
    _ = ((X - 1 : ℕ) : ℝ) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          by_cases hX0 : X = 0
          · subst hX0; simp
          · have hc : X - 1 + 1 - 1 = X - 1 := by omega
            rw [hc]

/-- **True Half-Spectrum Major-Arc Fourth-Moment Lower Bound via $(q, h)$-Harmonic Summation**:
when `1 ≤ X ≤ K`, `Q₀ ≠ 0`, `2 ∣ Q₀`, `Q₀ ∣ K`, `1 ≤ H`, `Q₀ * (2 * H + 1) ≤ 2 * K`, and each
squarefree `q ∣ Q₀` satisfies `|oddPrimeCountAP t q b - t / φ(q)| ≤ E q` (`0 ≤ E q`),
`(1 / K) ∑_{r ∈ range K ∩ concreteMajorArcs (2 * K) Q₀ H} ‖S_{2K, X, Λ_odd}(r)‖^4 ≥
  majorArcFourthMomentSeries Q₀ * ((X - 1)(2(X - 1)^2 + 1) / 3 - K^3 / (3 * H^3)) -
  ∑_{q ∣ Q₀, Squarefree q} majorArcFourthMomentModulusError (2 * K) X H E q`. -/
theorem halfSpectrum_majorArc_l4_ge_model_sub_harmonic {K X Q₀ H : ℕ}
    (hX : 1 ≤ X) (hXK : X ≤ K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K)
    (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ 2 * K)
    {E : ℕ → ℝ} (hE_nn : ∀ q ∈ Q₀.divisors.filter Squarefree, 0 ≤ E q)
    (hAP : ∀ q ∈ Q₀.divisors.filter Squarefree,
      ∀ b ∈ (range q).filter q.Coprime,
        ∀ t ∈ Icc 1 (X - 1),
          |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E q) :
    majorArcFourthMomentSeries Q₀ *
        (((X - 1 : ℕ) : ℝ) * (2 * ((X - 1 : ℕ) : ℝ) ^ 2 + 1) / 3 -
          (K : ℝ) ^ 3 / (3 * (H : ℝ) ^ 3)) -
      ∑ q ∈ Q₀.divisors.filter Squarefree,
        majorArcFourthMomentModulusError (2 * K) X H E q ≤
      (1 / (K : ℝ)) *
        ∑ r ∈ range K ∩ concreteMajorArcs (2 * K) Q₀ H,
          ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  have h2K_pos : 0 < 2 * K := by omega
  have h2KR_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by exact_mod_cast h2K_pos
  have hdvd2K : Q₀ ∣ 2 * K := dvd_mul_of_dvd_right hQK 2
  have hsub := concreteMajorArcs_subset_range (Q₀ := Q₀) (H := H) h2K_pos
  have hper := concreteMajorArcs_half_periodic (H := H) hK_pos hQ hQ_even hQK
  rw [halfSpectrum_majorArc_l4_eq_fullSpectrum_majorArc_l4 hK_pos X hsub hper]
  unfold concreteMajorArcs
  rw [sum_image (majorArcFreq_injOn hQ hdvd2K hsep)]
  -- Apply `norm_pow_four_ge_sub_four_mul_cube` at every triple `t ∈ majorArcTriples Q₀ H`.
  have hpt_quartic : ∀ t ∈ majorArcTriples Q₀ H,
      ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 4 -
        4 * ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 3 *
          ‖oddMajorArcPointError (2 * K) X t.1 t.2.1 t.2.2‖ ≤
      ‖expSum (2 * K) X oddVonMangoldt (majorArcFreq (2 * K) t)‖ ^ 4 := by
    intro t _
    simpa [oddMajorArcPointError] using
      norm_pow_four_ge_sub_four_mul_cube
        (expSum (2 * K) X oddVonMangoldt (majorArcFreq (2 * K) t))
        (majorArcLocalModel (2 * K) X t.1 t.2.2)
  have hsum_quartic :
      (1 / ((2 * K : ℕ) : ℝ)) *
          ∑ t ∈ majorArcTriples Q₀ H, ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 4 -
        (1 / ((2 * K : ℕ) : ℝ)) *
          ∑ t ∈ majorArcTriples Q₀ H,
            4 * ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 3 *
              ‖oddMajorArcPointError (2 * K) X t.1 t.2.1 t.2.2‖ ≤
      (1 / ((2 * K : ℕ) : ℝ)) *
        ∑ t ∈ majorArcTriples Q₀ H,
          ‖expSum (2 * K) X oddVonMangoldt (majorArcFreq (2 * K) t)‖ ^ 4 := by
    rw [← mul_sub, ← sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum hpt_quartic) (by positivity)
  -- Lower bound the model main term.
  have h2H1_le : 2 * H + 1 ≤ 2 * K := by
    have hQ_pos : 1 ≤ Q₀ := Nat.pos_of_ne_zero hQ
    exact (Nat.le_mul_of_pos_left _ hQ_pos).trans hsep
  have harch_ge := sum_Icc_flatExpSum_l4_ge hX (by omega : 2 * X ≤ 2 * K) hH h2H1_le
  have hK3_eq : (((2 * K : ℕ) : ℝ) ^ 3) / (24 * (H : ℝ) ^ 3) =
      (K : ℝ) ^ 3 / (3 * (H : ℝ) ^ 3) := by
    push_cast; ring
  rw [hK3_eq] at harch_ge
  have hmodel_ge :
      majorArcFourthMomentSeries Q₀ *
          (((X - 1 : ℕ) : ℝ) * (2 * ((X - 1 : ℕ) : ℝ) ^ 2 + 1) / 3 -
            (K : ℝ) ^ 3 / (3 * (H : ℝ) ^ 3)) ≤
        (1 / ((2 * K : ℕ) : ℝ)) *
          ∑ t ∈ majorArcTriples Q₀ H, ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 4 := by
    rw [majorArcModelFourthMoment_eq hQ]
    exact mul_le_mul_of_nonneg_left harch_ge (majorArcFourthMomentSeries_nonneg Q₀)
  -- Upper bound the fourth-moment perturbation sum via $(q, h)$-harmonic summation.
  have herr_le :
      (1 / ((2 * K : ℕ) : ℝ)) *
          ∑ t ∈ majorArcTriples Q₀ H,
            4 * ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 3 *
              ‖oddMajorArcPointError (2 * K) X t.1 t.2.1 t.2.2‖ ≤
        ∑ q ∈ Q₀.divisors.filter Squarefree,
          majorArcFourthMomentModulusError (2 * K) X H E q := by
    unfold majorArcTriples
    have hdisj_q :
        (Q₀.divisors.filter Squarefree : Set ℕ).PairwiseDisjoint fun q =>
          ((range q).filter q.Coprime).biUnion fun a =>
            (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h) := by
      intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro t ht₁ ht₂
      rcases mem_biUnion.mp ht₁ with ⟨a₁, _, hh₁⟩
      rcases mem_image.mp hh₁ with ⟨h₁, _, rfl⟩
      rcases mem_biUnion.mp ht₂ with ⟨a₂, _, hh₂⟩
      rcases mem_image.mp hh₂ with ⟨h₂, _, heq⟩
      exact hne (Prod.mk.injEq _ _ _ _ |>.mp heq).1.symm
    rw [sum_biUnion hdisj_q, mul_sum]
    refine sum_le_sum fun q hq => ?_
    rcases mem_filter.mp hq with ⟨hq_div, hsq⟩
    have hq_Q : q ∣ Q₀ := (Nat.mem_divisors.mp hq_div).1
    have hq_2K : q ∣ 2 * K := hq_Q.trans hdvd2K
    have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_Q (Nat.pos_of_ne_zero hQ)
    have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq_pos
    have hdisj_a :
        ((range q).filter q.Coprime : Set ℕ).PairwiseDisjoint fun a =>
          (Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h) := by
      intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro t ht₁ ht₂
      rcases mem_image.mp ht₁ with ⟨h₁, _, rfl⟩
      rcases mem_image.mp ht₂ with ⟨h₂, _, heq⟩
      exact hne (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp heq).2).1.symm
    rw [sum_biUnion hdisj_a]
    set A_q : ℝ := ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
      (q.totient : ℝ) * E q
    set B_q : ℝ := 2 * Real.pi * (q.totient : ℝ) * E q * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)
    have hA_nn : 0 ≤ A_q := by
      dsimp [A_q]
      have hlog_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) := by
        by_cases hX1 : X - 1 = 0
        · rw [hX1]; simp
        · exact Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hX1))
      have hEq_nn := hE_nn q hq
      positivity
    have hB_nn : 0 ≤ B_q := by
      dsimp [B_q]; have hEq_nn := hE_nn q hq; positivity
    have hpt_a : ∀ a ∈ (range q).filter q.Coprime,
        ∑ t ∈ ((Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)),
          4 * ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 3 *
            ‖oddMajorArcPointError (2 * K) X t.1 t.2.1 t.2.2‖ ≤
        (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
          (A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum (2 * K) X h‖ +
            B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), (|h| : ℝ) * ‖flatExpSum (2 * K) X h‖) := by
      intro a ha
      have ha_cop : q.Coprime a := (mem_filter.mp ha).2
      have hinj_h : Set.InjOn (fun h : ℤ => (q, a, h)) (Icc (-(H : ℤ)) (H : ℤ) : Set ℤ) :=
        fun h₁ _ h₂ _ heq => (Prod.mk.injEq _ _ _ _ |>.mp (Prod.mk.injEq _ _ _ _ |>.mp heq).2).2
      rw [sum_image hinj_h]
      have hpt_h : ∀ h ∈ Icc (-(H : ℤ)) (H : ℤ),
          4 * ‖majorArcLocalModel (2 * K) X q h‖ ^ 3 *
            ‖oddMajorArcPointError (2 * K) X q a h‖ ≤
          (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
            (A_q * ‖flatExpSum (2 * K) X h‖ + B_q * ((|h| : ℝ) * ‖flatExpSum (2 * K) X h‖)) := by
        intro h _
        rw [norm_majorArcLocalModel_eq hq_pos hsq h]
        have hU_le := norm_flatExpSum_le_sub_one (2 * K) X h
        have hU_nn := norm_nonneg (flatExpSum (2 * K) X h)
        have hcube_le : (‖flatExpSum (2 * K) X h‖ / (q.totient : ℝ)) ^ 3 ≤
            (((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) * ‖flatExpSum (2 * K) X h‖ := by
          have hsq_le : ‖flatExpSum (2 * K) X h‖ ^ 2 ≤ ((X - 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ hU_nn hU_le 2
          have hmul := mul_le_mul_of_nonneg_right hsq_le hU_nn
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (q.totient : ℝ) ^ 3)
          linarith [show (‖flatExpSum (2 * K) X h‖ / (q.totient : ℝ)) ^ 3 =
              (‖flatExpSum (2 * K) X h‖ ^ 2 * ‖flatExpSum (2 * K) X h‖) / (q.totient : ℝ) ^ 3 by ring,
            show (((X - 1 : ℕ) : ℝ) ^ 2 * ‖flatExpSum (2 * K) X h‖) / (q.totient : ℝ) ^ 3 =
              (((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) * ‖flatExpSum (2 * K) X h‖ by ring]
        have herr_pt := norm_oddMajorArcPointError_le_oddPrimeCountAP h2K_pos hq_pos hq_2K ha_cop h
          (hE_nn q hq) (hAP q hq)
        have herr_eq :
            ((q.primeFactors.erase 2).card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
              (q.totient : ℝ) * E q *
                (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)) =
            A_q + B_q * (|h| : ℝ) := by
          dsimp [A_q, B_q]
          push_cast
          ring
        rw [herr_eq] at herr_pt
        have h4cube : 4 * (‖flatExpSum (2 * K) X h‖ / (q.totient : ℝ)) ^ 3 ≤
            (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) * ‖flatExpSum (2 * K) X h‖ := by
          linarith [show 4 * ((((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
              ‖flatExpSum (2 * K) X h‖) =
            (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) * ‖flatExpSum (2 * K) X h‖ by ring]
        have hprod := mul_le_mul h4cube herr_pt (norm_nonneg _) (by positivity)
        calc
          4 * (‖flatExpSum (2 * K) X h‖ / (q.totient : ℝ)) ^ 3 *
              ‖oddMajorArcPointError (2 * K) X q a h‖
              ≤ ((4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) * ‖flatExpSum (2 * K) X h‖) *
                  (A_q + B_q * (|h| : ℝ)) := hprod
          _ = (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
                (A_q * ‖flatExpSum (2 * K) X h‖ + B_q * ((|h| : ℝ) * ‖flatExpSum (2 * K) X h‖)) := by
                ring
      calc
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
            4 * ‖majorArcLocalModel (2 * K) X q h‖ ^ 3 *
              ‖oddMajorArcPointError (2 * K) X q a h‖
            ≤ ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
                  (A_q * ‖flatExpSum (2 * K) X h‖ +
                    B_q * ((|h| : ℝ) * ‖flatExpSum (2 * K) X h‖)) := sum_le_sum hpt_h
        _ = (4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
              (A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum (2 * K) X h‖ +
                B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), (|h| : ℝ) * ‖flatExpSum (2 * K) X h‖) := by
              rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hsum_a := (sum_le_sum hpt_a).trans_eq (by
      rw [sum_const, ← Nat.totient_eq_card_coprime q, nsmul_eq_mul])
    have hharm1 := sum_Icc_norm_flatExpSum_le_harmonic (X := X) h2K_pos hH (by omega : 2 * H ≤ 2 * K)
    have hharm2 : ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), (|h| : ℝ) * ‖flatExpSum (2 * K) X h‖ ≤
        ((2 * K : ℕ) : ℝ) * (H : ℝ) := by
      simpa using sum_Icc_abs_mul_norm_flatExpSum_le (X := X) h2K_pos (by omega : 2 * H ≤ 2 * K)
    have hcomb_h :
        A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum (2 * K) X h‖ +
          B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), (|h| : ℝ) * ‖flatExpSum (2 * K) X h‖ ≤
        A_q * (((X - 1 : ℕ) : ℝ) + ((2 * K : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) +
          B_q * (((2 * K : ℕ) : ℝ) * (H : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hharm1 hA_nn) (mul_le_mul_of_nonneg_left hharm2 hB_nn)
    have htot_step :
        (1 / ((2 * K : ℕ) : ℝ)) *
          ((q.totient : ℝ) *
            ((4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
              (A_q * (((X - 1 : ℕ) : ℝ) + ((2 * K : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) +
                B_q * (((2 * K : ℕ) : ℝ) * (H : ℝ))))) =
        majorArcFourthMomentModulusError (2 * K) X H E q := by
      unfold majorArcFourthMomentModulusError
      dsimp only [A_q, B_q]
      field_simp [h2KR_pos.ne', htot_pos.ne']
      ring
    calc
      (1 / ((2 * K : ℕ) : ℝ)) *
          ∑ a ∈ (range q).filter q.Coprime,
            ∑ t ∈ ((Icc (-(H : ℤ)) (H : ℤ)).image fun h => (q, a, h)),
              4 * ‖majorArcLocalModel (2 * K) X t.1 t.2.2‖ ^ 3 *
                ‖oddMajorArcPointError (2 * K) X t.1 t.2.1 t.2.2‖
          ≤ (1 / ((2 * K : ℕ) : ℝ)) *
              ((q.totient : ℝ) *
                ((4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
                  (A_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), ‖flatExpSum (2 * K) X h‖ +
                    B_q * ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ),
                      (|h| : ℝ) * ‖flatExpSum (2 * K) X h‖))) :=
            mul_le_mul_of_nonneg_left hsum_a (by positivity)
      _ ≤ (1 / ((2 * K : ℕ) : ℝ)) *
              ((q.totient : ℝ) *
                ((4 * ((X - 1 : ℕ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 3) *
                  (A_q * (((X - 1 : ℕ) : ℝ) + ((2 * K : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) +
                    B_q * (((2 * K : ℕ) : ℝ) * (H : ℝ))))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcomb_h (by positivity))
                htot_pos.le)
              (by positivity)
      _ = majorArcFourthMomentModulusError (2 * K) X H E q := htot_step
  linarith

/-- **Matched Physical-Space Convolution-Square Minus Enlarged Major-Arc Fourth-Moment
Cancellation Theorem (`Q₀ ≥ 6`, `Squarefree Q₀`, `6 ∣ Q₀`)**:
combining the exact half-spectrum variance identity, the physical-space 4th-order correlation
identity, the singular-series mean-square identity
`(1 / (2 Q₀)) ∑_{m < Q₀} 𝔖_{Q₀}(2m)^2 = majorArcFourthMomentSeries Q₀ ≥ 9 / 4`, and
`halfSpectrum_majorArc_l4_ge_model_sub_harmonic` subtracts the enlarged major-arc fourth moment
directly from `∑_{m = 1}^{X - 1} (truncatedGoldbachConv X oddVonMangoldt (2 * m))^2`. -/
theorem sum_range_sq_signedMinorArcExcess_le_cancelled_fourthMoment {K X Q₀ H : ℕ}
    (hX : 1 ≤ X) (hXK : X ≤ K) (hsq : Squarefree Q₀) (h6 : 6 ∣ Q₀) (hQK : Q₀ ∣ K)
    (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ 2 * K)
    {E : ℕ → ℝ} (hE_nn : ∀ q ∈ Q₀.divisors.filter Squarefree, 0 ≤ E q)
    (hAP : ∀ q ∈ Q₀.divisors.filter Squarefree,
      ∀ b ∈ (range q).filter q.Coprime,
        ∀ t ∈ Icc 1 (X - 1),
          |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E q) :
    ∑ m ∈ range K,
        (signedMinorArcExcess (2 * K) X oddVonMangoldt (concreteMajorArcs (2 * K) Q₀ H) m) ^ 2 ≤
      (∑ m ∈ Icc 1 (X - 1), (truncatedGoldbachConv X oddVonMangoldt (2 * m)) ^ 2 -
        ((1 / (2 * (Q₀ : ℝ))) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2) *
          (((X - 1 : ℕ) : ℝ) * (2 * ((X - 1 : ℕ) : ℝ) ^ 2 + 1) / 3 -
            (K : ℝ) ^ 3 / (3 * (H : ℝ) ^ 3))) +
      ∑ q ∈ Q₀.divisors.filter Squarefree,
        majorArcFourthMomentModulusError (2 * K) X H E q ∧
      (9 / 4 : ℝ) ≤ (1 / (2 * (Q₀ : ℝ))) *
        ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2 := by
  have hQ : Q₀ ≠ 0 := hsq.ne_zero
  have h2 : 2 ∣ Q₀ := dvd_trans (by decide : 2 ∣ 6) h6
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  have hvar_eq := sum_range_sq_signedMinorArcExcess_concreteMajorArcs_eq_halfSpectrum_l4
    (H := H) hK_pos hQ h2 hQK X
  have hsplit :
      (1 / (K : ℝ)) *
          ∑ r ∈ range K \ concreteMajorArcs (2 * K) Q₀ H,
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 +
        (1 / (K : ℝ)) *
          ∑ r ∈ range K ∩ concreteMajorArcs (2 * K) Q₀ H,
            ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 =
      (1 / (K : ℝ)) * ∑ r ∈ range K, ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 4 := by
    rw [← mul_add, ← sum_union (disjoint_sdiff_inter (range K) _), sdiff_union_inter]
  have hfull := halfSpectrum_l4_eq_sum_even_truncatedConv_sq hX hXK
  have hmaj := halfSpectrum_majorArc_l4_ge_model_sub_harmonic hX hXK hQ h2 hQK hH hsep hE_nn hAP
  have hmean := sum_range_sq_truncatedSingularSeries_two_mul hsq h2
  have hmean_half :
      (1 / (2 * (Q₀ : ℝ))) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2 =
        majorArcFourthMomentSeries Q₀ := by
    have h1 : (1 / (2 * (Q₀ : ℝ))) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2 =
        (1 / 2 : ℝ) * ((1 / (Q₀ : ℝ)) * ∑ m ∈ range Q₀, (truncatedSingularSeries Q₀ (2 * m)) ^ 2) := by
      ring
    rw [h1, hmean]
    ring
  refine ⟨?_, ?_⟩
  · rw [hmean_half]
    linarith
  · rw [hmean_half]
    exact nine_fourths_le_majorArcFourthMomentSeries_of_six_dvd hQ h6

/-! ## 5. Unconditional Sublinear ($o(X)$) Exceptional-Set Mechanism & Dyadic-to-Cumulative Stitching -/

/-- **Unconditional Chebyshev $L^2$ Upper Bound on `oddVonMangoldt`**:
for every `X : ℕ`,
`∑_{a ∈ Icc 1 (X - 1)} (oddVonMangoldt a)^2 ≤ (15 / 8) * X * Real.log X`. -/
theorem sum_Icc_oddVonMangoldt_sq_le (X : ℕ) :
    ∑ a ∈ Icc 1 (X - 1), (oddVonMangoldt a) ^ 2 ≤
      (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ) := by
  by_cases hX1 : X ≤ 1
  · have hemp : Icc 1 (X - 1) = ∅ := Icc_eq_empty (by omega)
    rw [hemp, sum_empty]
    have hcases : X = 0 ∨ X = 1 := by omega
    rcases hcases with rfl | rfl <;> simp
  · have hX2 : 2 ≤ X := by omega
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hpt : ∀ a ∈ Icc 1 (X - 1),
        (oddVonMangoldt a) ^ 2 ≤ ArithmeticFunction.vonMangoldt a * Real.log (X : ℝ) := by
      intro a ha
      rcases mem_Icc.mp ha with ⟨ha1, haX1⟩
      unfold oddVonMangoldt coprimeVonMangoldt
      split_ifs with hca
      · have hle_log : ArithmeticFunction.vonMangoldt a ≤ Real.log (X : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast ha1) (by exact_mod_cast (by omega : a ≤ X)))
        rw [sq]
        exact mul_le_mul_of_nonneg_left hle_log ArithmeticFunction.vonMangoldt_nonneg
      · rw [zero_pow (by decide)]
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hlogX_nn
    calc
      ∑ a ∈ Icc 1 (X - 1), (oddVonMangoldt a) ^ 2
          ≤ ∑ a ∈ Icc 1 (X - 1), ArithmeticFunction.vonMangoldt a * Real.log (X : ℝ) :=
            sum_le_sum hpt
      _ = (∑ a ∈ Icc 1 (X - 1), ArithmeticFunction.vonMangoldt a) * Real.log (X : ℝ) :=
            (sum_mul _ _ _).symm
      _ = Chebyshev.psi ((X - 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
            rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
            have h0_ins : Icc 0 (X - 1) = insert 0 (Icc 1 (X - 1)) := by
              ext a; simp only [mem_Icc, mem_insert]; omega
            rw [h0_ins, sum_insert (by simp [mem_Icc]), ArithmeticFunction.map_zero, zero_add]
      _ ≤ ((15 / 8 : ℝ) * ((X - 1 : ℕ) : ℝ)) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (chebyshev_psi_nat_le_fifteen_eighths (X - 1)) hlogX_nn
      _ ≤ (15 / 8 : ℝ) * (X : ℝ) * Real.log (X : ℝ) := by
            have hle : ((X - 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : X - 1 ≤ X)
            nlinarith

/-- **Half-Spectrum Minor-Arc Sup-Norm to Dyadic Exceptional-Set Bound**:
whenever `1 ≤ X ≤ K`, `𝓜 ⊆ range (2 * K)` is half-period-invariant, every even `N ∈ (X / 2, X]`
(`N ≥ 6`) has major-arc margin `μ > 0`, and `‖expSum (2 * K) X oddVonMangoldt r‖ ≤ B` on
the half-folded minor arcs `range K \ 𝓜`,
`(dyadicGoldbachFailures X).card ≤ (15 / 8) * B^2 * X * log X / μ^2`. -/
theorem card_dyadicGoldbachFailures_le_of_minorArc_sup {K X : ℕ}
    (hX : 1 ≤ X) (hXK : X ≤ K) {𝓜 : Finset ℕ} (h𝓜 : 𝓜 ⊆ range (2 * K))
    (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜))
    {μ B : ℝ} (hμ : 0 < μ)
    (hmaj : ∀ N ∈ Ioc (X / 2) X, 6 ≤ N → Even N →
      μ + 2 * oddProperPrimePowSum N * Real.log ((N - 9 : ℕ) : ℝ) ≤
        arcMainTerm (2 * K) X oddVonMangoldt 𝓜 N)
    (hsup : ∀ r ∈ range K \ 𝓜, ‖expSum (2 * K) X oddVonMangoldt r‖ ≤ B) :
    ((dyadicGoldbachFailures X).card : ℝ) ≤
      ((15 / 8 : ℝ) * B ^ 2 * (X : ℝ) * Real.log (X : ℝ)) / μ ^ 2 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hX hXK
  have h2K_pos : 0 < 2 * K := by omega
  have hfail := card_dyadicGoldbachFailures_mul_sq_le_minorArc_l4 hX (by omega : 2 * X ≤ 2 * K)
    h𝓜 hμ.le hmaj
  -- Extend `‖S(r)‖^2 ≤ B^2` from `range K \ 𝓜` to `range (2 * K) \ 𝓜` by parity anti-periodicity.
  have hsup_full : ∀ r ∈ range (2 * K) \ 𝓜,
      ‖expSum (2 * K) X oddVonMangoldt r‖ ^ 2 ≤ B ^ 2 := by
    intro r hr
    rcases mem_sdiff.mp hr with ⟨hr2K, hr_not⟩
    have hr_lt : r < 2 * K := mem_range.mp hr2K
    by_cases hlt : r < K
    · exact pow_le_pow_left₀ (norm_nonneg _) (hsup r (mem_sdiff.mpr ⟨mem_range.mpr hlt, hr_not⟩)) 2
    · have hsub_mem : r - K ∈ range K \ 𝓜 := by
        refine mem_sdiff.mpr ⟨mem_range.mpr (by omega), fun hm => ?_⟩
        have hadd : r - K + K = r := by omega
        exact hr_not (hadd ▸ (hper (r - K) (by omega)).mp hm)
      have hbound := hsup (r - K) hsub_mem
      have hr_eq : r = (r - K) + K := by omega
      rw [hr_eq, expSum_oddVonMangoldt_add_half hK_pos X (r - K), norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hl4 := minorArc_l4_le_sup_mul_sum_sq h2K_pos (by omega : X ≤ 2 * K)
    oddVonMangoldt 𝓜 (sq_nonneg B) hsup_full
  have hl2 := sum_Icc_oddVonMangoldt_sq_le X
  have hcomb : ((dyadicGoldbachFailures X).card : ℝ) * μ ^ 2 ≤
      (15 / 8 : ℝ) * B ^ 2 * (X : ℝ) * Real.log (X : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hl2 (sq_nonneg B)
    linarith
  rwa [le_div_iff₀ (sq_pos_of_pos hμ)]

/-- Cumulative counterexample set on `[1, X]`: all even integers `2 < n ≤ X` lacking a binary
Goldbach prime partition. -/
noncomputable def goldbachFailuresUpTo (X : ℕ) : Finset ℕ :=
  open scoped Classical in
  (Icc 1 X).filter (fun n => 2 < n ∧ Even n ∧ ¬ GoldbachPartition n)

/-- **Zero Cumulative Failures up to `1024`**: `goldbachFailuresUpTo X = ∅` for all `X ≤ 1024`. -/
theorem goldbachFailuresUpTo_eq_empty_of_le_1024 {X : ℕ} (hX : X ≤ 1024) :
    goldbachFailuresUpTo X = ∅ := by
  ext n
  simp only [goldbachFailuresUpTo, mem_filter, mem_Icc, notMem_empty, iff_false]
  rintro ⟨⟨_, hnX⟩, hn2, hEven, hnot⟩
  exact hnot (goldbachPartition_of_even_le_1024 (hnX.trans hX) hn2 hEven)

private lemma dyadic_Ioc_partition (X : ℕ) :
    ∀ K : ℕ,
      Ioc (X / 2 ^ K) X =
        (range K).biUnion (fun j => Ioc (X / 2 ^ (j + 1)) (X / 2 ^ j)) ∧
      (range K : Set ℕ).PairwiseDisjoint (fun j => Ioc (X / 2 ^ (j + 1)) (X / 2 ^ j)) := by
  intro K
  induction K with
  | zero =>
    simp
  | succ k ih =>
    rcases ih with ⟨hcov, hdisj⟩
    have hle1 : X / 2 ^ (k + 1) ≤ X / 2 ^ k :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_pos (by decide))
    have hle2 : X / 2 ^ k ≤ X := Nat.div_le_self X (2 ^ k)
    have hsplit_Ioc :
        Ioc (X / 2 ^ (k + 1)) X =
          Ioc (X / 2 ^ (k + 1)) (X / 2 ^ k) ∪ Ioc (X / 2 ^ k) X := by
      ext n
      simp only [mem_union, mem_Ioc]
      omega
    refine ⟨?_, ?_⟩
    · rw [range_add_one, biUnion_insert, ← hcov, hsplit_Ioc]
    · intro i hi j hj hij
      change Disjoint _ _
      rw [mem_coe, mem_range] at hi hj
      by_cases hik : i = k
      · rw [hik]
        have hjk : j < k := by omega
        have hsub_j : Ioc (X / 2 ^ (j + 1)) (X / 2 ^ j) ⊆ Ioc (X / 2 ^ k) X := by
          intro n hn
          have hnI := mem_Ioc.mp hn
          have h1 : X / 2 ^ k ≤ X / 2 ^ (j + 1) :=
            Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega))
              (Nat.pow_pos (by decide))
          have h2 : X / 2 ^ j ≤ X := Nat.div_le_self X (2 ^ j)
          exact mem_Ioc.mpr ⟨by omega, by omega⟩
        rw [disjoint_left]
        intro n hn1 hn2
        have hn2' := mem_Ioc.mp (hsub_j hn2)
        have hn1' := mem_Ioc.mp hn1
        omega
      · by_cases hjk : j = k
        · rw [hjk]
          have hik' : i < k := by omega
          have hsub_i : Ioc (X / 2 ^ (i + 1)) (X / 2 ^ i) ⊆ Ioc (X / 2 ^ k) X := by
            intro n hn
            have hnI := mem_Ioc.mp hn
            have h1 : X / 2 ^ k ≤ X / 2 ^ (i + 1) :=
              Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega))
                (Nat.pow_pos (by decide))
            have h2 : X / 2 ^ i ≤ X := Nat.div_le_self X (2 ^ i)
            exact mem_Ioc.mpr ⟨by omega, by omega⟩
          rw [disjoint_left]
          intro n hn1 hn2
          have hn1' := mem_Ioc.mp (hsub_i hn1)
          have hn2' := mem_Ioc.mp hn2
          omega
        · exact hdisj (mem_coe.mpr (mem_range.mpr (by omega)))
            (mem_coe.mpr (mem_range.mpr (by omega))) hij

/-- **Exact Disjoint Dyadic Shell Partition of `goldbachFailuresUpTo X`**:
for every `X : ℕ`,
`(goldbachFailuresUpTo X).card = ∑_{j = 0}^{⌊log₂ X⌋} (dyadicGoldbachFailures (X / 2^j)).card`. -/
theorem goldbachFailuresUpTo_card_eq_sum_dyadic (X : ℕ) :
    (goldbachFailuresUpTo X).card =
      ∑ j ∈ range (Nat.log 2 X + 1), (dyadicGoldbachFailures (X / 2 ^ j)).card := by
  classical
  rcases dyadic_Ioc_partition X (Nat.log 2 X + 1) with ⟨hcov, hdisj⟩
  have htop_zero : X / 2 ^ (Nat.log 2 X + 1) = 0 :=
    Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X)
  rw [htop_zero] at hcov
  have hIoc0 : Ioc 0 X = Icc 1 X := by
    ext n; simp only [mem_Ioc, mem_Icc]; omega
  rw [hIoc0] at hcov
  have hdiv_shift : ∀ j : ℕ, (X / 2 ^ j) / 2 = X / 2 ^ (j + 1) := by
    intro j
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have hset_eq :
      goldbachFailuresUpTo X =
        (range (Nat.log 2 X + 1)).biUnion (fun j => dyadicGoldbachFailures (X / 2 ^ j)) := by
    ext n
    simp only [goldbachFailuresUpTo, dyadicGoldbachFailures, mem_filter, mem_biUnion]
    rw [hcov]
    simp only [mem_biUnion, hdiv_shift]
    constructor
    · rintro ⟨⟨j, hj, hnI⟩, hcond⟩
      exact ⟨j, hj, hnI, hcond⟩
    · rintro ⟨j, hj, hnI, hcond⟩
      exact ⟨⟨j, hj, hnI⟩, hcond⟩
  have hdisj_fail :
      (range (Nat.log 2 X + 1) : Set ℕ).PairwiseDisjoint
        (fun j => dyadicGoldbachFailures (X / 2 ^ j)) := by
    intro i hi j hj hij
    change Disjoint _ _
    have hd : Disjoint (Ioc (X / 2 ^ (i + 1)) (X / 2 ^ i)) (Ioc (X / 2 ^ (j + 1)) (X / 2 ^ j)) :=
      hdisj hi hj hij
    rw [disjoint_left] at hd ⊢
    intro n hn1 hn2
    dsimp only at hn1 hn2
    unfold dyadicGoldbachFailures at hn1 hn2
    rw [hdiv_shift i] at hn1
    rw [hdiv_shift j] at hn2
    exact hd (mem_filter.mp hn1).1 (mem_filter.mp hn2).1
  rw [hset_eq, card_biUnion hdisj_fail]

private lemma sum_range_half_pow_le_two (K : ℕ) :
    ∑ j ∈ range K, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have hident : ∀ m : ℕ, ∑ j ∈ range m, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      ring
  rw [hident K]
  have hnn : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- **Unconditional Dyadic-to-Cumulative Sublinear ($o(X)$) Exceptional-Set Theorem**:
whenever the dyadic counterexample count satisfies sublinear decay
`Tendsto (fun Y : ℕ => (dyadicGoldbachFailures Y).card / Y) atTop (nhds 0)`,
the cumulative counterexample count across **all** even integers `2 < n ≤ X` satisfies
natural-density zero:
`Tendsto (fun X : ℕ => (goldbachFailuresUpTo X).card / X) atTop (nhds 0)`. -/
theorem tendsto_goldbachFailuresUpTo_div_self_zero_of_dyadic
    (hdyadic : Filter.Tendsto
      (fun Y : ℕ => ((dyadicGoldbachFailures Y).card : ℝ) / (Y : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => ((goldbachFailuresUpTo X).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop] at hdyadic ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hdyadic (ε / 4) (by linarith)
  let N₁ : ℕ := max N₀ 1
  let X_thresh : ℕ := max N₁ (Nat.ceil (2 * (N₁ : ℝ) / ε) + 1)
  refine ⟨X_thresh, fun X hX => ?_⟩
  have hX_ge_N₁ : N₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : 0 < X := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)) hX_ge_N₁
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX_pos
  -- Split `goldbachFailuresUpTo X` into elements `≤ N₁` and elements `> N₁`.
  have hsplit_card :
      (goldbachFailuresUpTo X).card =
        ((goldbachFailuresUpTo X).filter (fun n => n ≤ N₁)).card +
          ((goldbachFailuresUpTo X).filter (fun n => ¬ (n ≤ N₁))).card :=
    (card_filter_add_card_filter_not (fun n => n ≤ N₁)).symm
  have hsmall_le : (((goldbachFailuresUpTo X).filter (fun n => n ≤ N₁)).card : ℝ) ≤ (N₁ : ℝ) := by
    have hsub : (goldbachFailuresUpTo X).filter (fun n => n ≤ N₁) ⊆ Icc 1 N₁ := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hn_up, hn_le⟩
      unfold goldbachFailuresUpTo at hn_up
      have hn1 := (mem_Icc.mp (mem_filter.mp hn_up).1).1
      exact mem_Icc.mpr ⟨hn1, hn_le⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1
  -- Every element `n > N₁` in `goldbachFailuresUpTo X` belongs to a dyadic shell `X / 2^j ≥ n > N₁`.
  let J_big := (range (Nat.log 2 X + 1)).filter (fun j => N₁ ≤ X / 2 ^ j)
  have hlarge_sub :
      (goldbachFailuresUpTo X).filter (fun n => ¬ (n ≤ N₁)) ⊆
        J_big.biUnion (fun j => dyadicGoldbachFailures (X / 2 ^ j)) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn_up, hn_gt⟩
    rcases dyadic_Ioc_partition X (Nat.log 2 X + 1) with ⟨hcov, _⟩
    have htop_zero : X / 2 ^ (Nat.log 2 X + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X)
    rw [htop_zero] at hcov
    unfold goldbachFailuresUpTo at hn_up
    rcases mem_filter.mp hn_up with ⟨hnI, hcond⟩
    rcases mem_Icc.mp hnI with ⟨hn1, hnX⟩
    have hn_Ioc : n ∈ Ioc 0 X := mem_Ioc.mpr ⟨by omega, hnX⟩
    rw [hcov] at hn_Ioc
    rcases mem_biUnion.mp hn_Ioc with ⟨j, hj, hnj⟩
    have hdiv_shift : (X / 2 ^ j) / 2 = X / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hnj_hi := (mem_Ioc.mp hnj).2
    refine mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, by omega⟩, ?_⟩
    unfold dyadicGoldbachFailures
    rw [hdiv_shift]
    exact mem_filter.mpr ⟨hnj, hcond⟩
  have hlarge_le :
      (((goldbachFailuresUpTo X).filter (fun n => ¬ (n ≤ N₁))).card : ℝ) ≤
        (ε / 2) * (X : ℝ) := by
    have hc1 : (((goldbachFailuresUpTo X).filter (fun n => ¬ (n ≤ N₁))).card : ℝ) ≤
        ∑ j ∈ J_big, ((dyadicGoldbachFailures (X / 2 ^ j)).card : ℝ) := by
      have hnat := (card_le_card hlarge_sub).trans card_biUnion_le
      exact_mod_cast hnat
    have hpt_J : ∀ j ∈ J_big,
        ((dyadicGoldbachFailures (X / 2 ^ j)).card : ℝ) ≤
          (ε / 4) * (X : ℝ) * ((1 / 2 : ℝ) ^ j) := by
      intro j hj
      have hY_ge : N₁ ≤ X / 2 ^ j := (mem_filter.mp hj).2
      have hY_N0 : N₀ ≤ X / 2 ^ j := le_trans (le_max_left N₀ 1) hY_ge
      have hY_pos : (0 : ℝ) < ((X / 2 ^ j : ℕ) : ℝ) := by
        have : 1 ≤ X / 2 ^ j := le_trans (le_max_right N₀ 1) hY_ge
        exact_mod_cast this
      have hdist := hN₀ (X / 2 ^ j) hY_N0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hY_pos.le)] at hdist
      have h1 : ((dyadicGoldbachFailures (X / 2 ^ j)).card : ℝ) ≤
          (ε / 4) * ((X / 2 ^ j : ℕ) : ℝ) := (div_lt_iff₀ hY_pos).mp hdist |>.le
      have h2 : ((X / 2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) * ((1 / 2 : ℝ) ^ j) := by
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have hnat_mul : (X / 2 ^ j) * 2 ^ j ≤ X := Nat.div_mul_le_self X (2 ^ j)
        have hR_mul : ((X / 2 ^ j : ℕ) : ℝ) * (2 : ℝ) ^ j ≤ (X : ℝ) := by
          have hc : (((X / 2 ^ j) * 2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hnat_mul
          simpa [Nat.cast_mul, Nat.cast_pow] using hc
        have hinv : (X : ℝ) * ((1 / 2 : ℝ) ^ j) * (2 : ℝ) ^ j = (X : ℝ) := by
          rw [mul_assoc, ← mul_pow]; norm_num
        nlinarith
      calc
        ((dyadicGoldbachFailures (X / 2 ^ j)).card : ℝ)
            ≤ (ε / 4) * ((X / 2 ^ j : ℕ) : ℝ) := h1
        _ ≤ (ε / 4) * ((X : ℝ) * ((1 / 2 : ℝ) ^ j)) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (ε / 4) * (X : ℝ) * ((1 / 2 : ℝ) ^ j) := by ring
    calc
      (((goldbachFailuresUpTo X).filter (fun n => ¬ (n ≤ N₁))).card : ℝ)
          ≤ ∑ j ∈ J_big, ((dyadicGoldbachFailures (X / 2 ^ j)).card : ℝ) := hc1
      _ ≤ ∑ j ∈ J_big, (ε / 4) * (X : ℝ) * ((1 / 2 : ℝ) ^ j) := sum_le_sum hpt_J
      _ ≤ ∑ j ∈ range (Nat.log 2 X + 1), (ε / 4) * (X : ℝ) * ((1 / 2 : ℝ) ^ j) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (ε / 4) * (X : ℝ) * ∑ j ∈ range (Nat.log 2 X + 1), ((1 / 2 : ℝ) ^ j) :=
            (mul_sum _ _ _).symm
      _ ≤ (ε / 4) * (X : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (sum_range_half_pow_le_two _) (by positivity)
      _ = (ε / 2) * (X : ℝ) := by ring
  -- Conclude `dist ((goldbachFailuresUpTo X).card / X) 0 < ε`.
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hXR_pos.le)]
  have htotal : ((goldbachFailuresUpTo X).card : ℝ) ≤ (N₁ : ℝ) + (ε / 2) * (X : ℝ) := by
    have hc : ((goldbachFailuresUpTo X).card : ℝ) =
        (((goldbachFailuresUpTo X).filter (fun n => n ≤ N₁)).card : ℝ) +
          (((goldbachFailuresUpTo X).filter (fun n => ¬ (n ≤ N₁))).card : ℝ) := by
      exact_mod_cast hsplit_card
    linarith
  have hX_gt_ceil : (Nat.ceil (2 * (N₁ : ℝ) / ε) : ℝ) < (X : ℝ) := by
    have hnat : Nat.ceil (2 * (N₁ : ℝ) / ε) + 1 ≤ X := le_trans (le_max_right _ _) hX
    exact_mod_cast hnat
  have hceil_ge : 2 * (N₁ : ℝ) / ε ≤ (Nat.ceil (2 * (N₁ : ℝ) / ε) : ℝ) := Nat.le_ceil _
  have hN₁_lt : (N₁ : ℝ) < (ε / 2) * (X : ℝ) := by
    have h1 : 2 * (N₁ : ℝ) / ε < (X : ℝ) := lt_of_le_of_lt hceil_ge hX_gt_ceil
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  rw [div_lt_iff₀ hXR_pos]
  linarith

end TruthMines.GoldbachConjecture
