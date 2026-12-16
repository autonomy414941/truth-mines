module

public import TruthMines.TwinPrimeParityBarrier.PintzLogWeightedPartialSummationAndSlabTripleConvolutions

/-!
# Pintz Endpoint-to-Prefix Reduction (`0.605`), Pre-Sieve Relative-Error Fundamental Lemma, and Untruncated Section 5.2 Triple Convolutions

This module advances the `TwinPrimeConjecture` ($H_1 = 2$) formalization and resolves all risks and
suggestions raised in Early Draft Feedback #26 (`#issuecomment-7760955631`):

1. **Part 1 — Verbatim Pintz (`arXiv:1004.1067`, Eqs. (1.2), (1.4), (1.5)) Endpoint-Only Hypotheses,
   Explicit `q = 1` PNT Main-Term Transfer (`N / φ(q) → θ(y) / φ(q)`), Polylogarithmic Grid
   Endpoint-to-Prefix Reduction, and Conditional `0.605` Twin Prime Theorem**:
   - Formalizes `PintzVerbatimFiveSequenceBV ϑ` and its two-sequence projection
     `PintzVerbatimTwoSequenceBV ϑ` (`PintzVerbatimFiveSequenceBV.toTwoSequence`,
     `PintzVerbatimTwoSequenceBV.anti`) evaluated **strictly at the endpoint `N`** with prime main
     term **`(N : ℝ) / (q.totient : ℝ)`** (`pintzEndpointPrimeAPDiscrepancy`), matching Eqs. (1.2),
     (1.4), and Theorems 1–2 of Pintz (`arXiv:1004.1067`, p. 2) verbatim without taking prefix
     maxima over `1 ≤ y ≤ N` or substituting `θ(y) / φ(q)` in the hypothesis.
   - Extracts the PNT Chebyshev error `|chebyshevTheta Y - (Y : ℝ)|` directly from `q = 1, a = 1` of
     Eq. (1.2) (`abs_chebyshevTheta_sub_natCast_le_of_endpoint`) and proves the explicit PNT
     main-term replacement inequality `abs_pintzPrimeLogAPDiscrepancy_le_of_endpoint_and_pntError`.
   - Proves the endpoint-to-prefix bridge `pintzVerbatimTwoSequenceBV_implies_logWeightedPrefixBV`
     (`0 < ϑ → ϑ ≤ 1 → PintzVerbatimTwoSequenceBV ϑ → PintzTwoSequenceLogWeightedBV ϑ`) using a
     polylogarithmic grid `K = ⌊(log x)^B⌋₊ + 1` (`y_k = (k * x) / K`) and the exponent margin
     `ε₀ = min ε (ϑ / 2)`, connecting directly to Module 49's finite Abel partial summation to
     establish
     `twinPrimePositiveDensity_and_conjecture_of_pintzVerbatimTwoSequence605_rosserMainTerm_and_motohashi116`
     (and its 5-sequence corollary) for every `ϑ ≥ 121 / 200 = 0.605`.
2. **Part 2 — Pre-Sieve Relative-Error Fundamental Lemma at `log D_pre / log G(0) ≈ 1 / (2 * ε_P)`
   and Certification Inside the `8 * ε_P` Allowance**:
   - Combines unconditional rational PNT (`tendsto_primeCounting_mul_log_div`) and discrete Abel
     summation (`sum_Ioc_filter_prime_inv_eq_abel`, `log_log_succ_sub_bounds`) with 1-step Buchstab
     induction and exact `oddEulerTotientProd` telescoping to prove the universal relative-error
     Fundamental Lemma `exists_rosserPreSieveTotientSum_relError_le_exp_neg_ratio`:
     there exists an absolute constant `C_rel > 0` such that for all `u ≥ 3` and `D_pre ≥ u^2`,
     `|rosserPreSieveTotientSum b u D_pre - oddEulerTotientProd u| ≤
       C_rel * exp(-(log D_pre / log u)) * oddEulerTotientProd u`.
   - Substitutes this relative-error Fundamental Lemma into Module 49's exact multiplicative defect
     identity `sum_iwaniecBaseLowerWeight_div_totient_eq_eulerProd_sub_defect` at
     `u = G(0) = ⌊N^{ε_P^2}⌋₊ + 1` and `D_pre = ⌊N^{ε_P / 2}⌋₊` via
     `iwaniecPureGeomParityTotientSum_add_le_eulerRatio`, proving an
     `O(ε_P^{-6} exp(-1 / (3 ε_P)) * W)` asymptotic main-term defect bound
     (`exists_iwaniecBasePreSieveDefect_mainTerm_exp_bound`) and certifying an explicit positive
     threshold `0 < ε_def ≤ 1 / 5000` below which the pre-sieve main-term defect is eventually
     `< (1 / 40000) * iwaniecFixedEpsAllowance ε_P * W`
     (`exists_epsP_threshold_iwaniecBasePreSieveDefect_lt_allowance`).
3. **Part 3 — Untruncated Support Identities (Eliminating Arbitrary `D_cap`), Exact Pascadi Eq. (4.6)
   `(1, 15, 40) * ε` Margins, and Transparent Section 5.2 Prime Triple-Convolution Interface**:
   - Proves that `iwaniecBaseSlabPiece` and `iwaniecSlabUniformCollarSlabPiece` vanish identically
     outside `[1, D₀]` and `[1, D_col j]` (`iwaniecBaseSlabPiece_eq_zero_of_gt`,
     `iwaniecSlabUniformCollarSlabPiece_eq_zero_of_gt`), replacing `pascadiFlatSignedDiscrepancy (D_cap N)`
     with the cutoff-free `pascadiUntruncatedSignedDiscrepancy`, upgrades the triple-factorization
     margins to `IsPascadiEq46TripleConvolution` matching Eq. (4.6) `(1, 15, 40) * ε` at
     `ε = ε_P / 960` (`IsOneBoundedPascadiTripleConvolution.toEq46`,
     `IsPascadiEq46TripleConvolution.eq_zero_of_gt`), and wires
     `PascadiSection52UntruncatedPrimeTripleEquidistribution (ε_P / 960)` (without any external
     `D_cap` parameter) directly into
     `twinPrimeConjecture_at_39_200_of_untruncatedSection52PrimeTripleEquidistribution_collisionRem_preSievedDensity_motohashi116_and_quotientVariance`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open Filter Topology ArithmeticFunction
open scoped BigOperators Classical

private lemma ite_true_p50 {α : Sort*} {P : Prop} {_ : Decidable P} (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

private lemma ite_false_p50 {α : Sort*} {P : Prop} {_ : Decidable P} (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun h' => absurd h' h


/-! ### Part 1: Verbatim Pintz (`arXiv:1004.1067`, Eqs. (1.2), (1.4), (1.5)) Endpoint-Only
Hypotheses, `q = 1` PNT Main-Term Replacement, Polylogarithmic Grid Endpoint-to-Prefix Reduction,
and `0.605` Conditional Twin Prime Theorem -/

/-- Verbatim Pintz (`arXiv:1004.1067`, Eq. (1.2), p. 2) endpoint prime arithmetic-progression
discrepancy `∑_{p ≤ N, p ≡ a (mod q)} log p - N / φ(q)` with main term `(N : ℝ) / φ(q)` evaluated
at the endpoint `N`. -/
noncomputable def pintzEndpointPrimeAPDiscrepancy (N q a : ℕ) : ℝ :=
  chebyshevThetaAP N q a - (N : ℝ) / (q.totient : ℝ)

/-- **Verbatim Pintz Five-Sequence Endpoint Bombieri–Vinogradov Hypothesis
(`arXiv:1004.1067`, Eqs. (1.2), (1.4), (1.5) & Theorems 1–2, p. 2, at `h = 2`)**:
Evaluated **only at the endpoint `N`** (without `∀ y ∈ Icc 1 N` prefix maximization) and using
Pintz's literal prime main term `(N : ℝ) / (q.totient : ℝ)` in Eq. (1.2). -/
def PintzVerbatimFiveSequenceBV (ϑ : ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (A : ℕ),
    ∃ (C : ℝ) (E₁ E₂ E₃ E₄ E₅ : ℕ → ℕ → ℝ),
      0 < C ∧
      (∀ N q : ℕ, 1 ≤ q → ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
        |pintzEndpointPrimeAPDiscrepancy N q a| ≤ E₁ N q ∧
        |∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q),
          (liouvilleSign n : ℝ)| ≤ E₂ N q ∧
        |∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q),
          (liouvilleSign n : ℝ) * (liouvilleSign (n + 2) : ℝ)| ≤ E₃ N q ∧
        |pintzShiftedPrimeLiouvilleAddLogAPSum N q a| ≤ E₄ N q ∧
        |pintzShiftedPrimeLiouvilleSubLogAPSum N q a| ≤ E₅ N q) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        let Q := ⌊(N : ℝ) ^ (ϑ - ε)⌋₊
        (∑ q ∈ Finset.Icc 1 Q, E₁ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A ∧
        (∑ q ∈ Finset.Icc 1 Q, E₂ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A ∧
        (∑ q ∈ Finset.Icc 1 Q, E₃ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A ∧
        (∑ q ∈ Finset.Icc 1 Q, E₄ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A ∧
        (∑ q ∈ Finset.Icc 1 Q, E₅ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A

/-- **Two-Sequence Projection of Pintz's Verbatim Endpoint Bombieri–Vinogradov Hypothesis**:
Retains **only** endpoint Eq. (1.2) `|∑_{p ≤ N, p ≡ a (mod q)} log p - N / φ(q)|` and endpoint
shifted-prime Liouville sum `|∑_{p ≤ N, p ≡ a (mod q)} λ(p + 2) log p|`, dropping `λ(n)`,
`λ(n) λ(n + 2)`, and `λ(p - 2) log p`. -/
def PintzVerbatimTwoSequenceBV (ϑ : ℝ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ (A : ℕ),
    ∃ (C : ℝ) (E₁ E₄ : ℕ → ℕ → ℝ),
      0 < C ∧
      (∀ N q : ℕ, 1 ≤ q → ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
        |pintzEndpointPrimeAPDiscrepancy N q a| ≤ E₁ N q ∧
        |pintzShiftedPrimeLiouvilleAddLogAPSum N q a| ≤ E₄ N q) ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        let Q := ⌊(N : ℝ) ^ (ϑ - ε)⌋₊
        (∑ q ∈ Finset.Icc 1 Q, E₁ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A ∧
        (∑ q ∈ Finset.Icc 1 Q, E₄ N q) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A

theorem PintzVerbatimFiveSequenceBV.toTwoSequence {ϑ : ℝ}
    (h : PintzVerbatimFiveSequenceBV ϑ) : PintzVerbatimTwoSequenceBV ϑ := by
  intro ε hε A
  rcases h ε hε A with ⟨C, E₁, _, _, E₄, _, hC, hpt, hev⟩
  refine ⟨C, E₁, E₄, hC, ?_, ?_⟩
  · intro N q hq a ha hcop
    rcases hpt N q hq a ha hcop with ⟨h1, _, _, h4, _⟩
    exact ⟨h1, h4⟩
  · exact hev.mono fun N hN => ⟨hN.1, hN.2.2.2.1⟩

theorem PintzVerbatimTwoSequenceBV.anti {ϑ₁ ϑ₂ : ℝ}
    (hle : ϑ₁ ≤ ϑ₂) (h : PintzVerbatimTwoSequenceBV ϑ₂) :
    PintzVerbatimTwoSequenceBV ϑ₁ := by
  intro ε hε A
  rcases h ε hε A with ⟨C, E₁, E₄, hC, hpt, hev⟩
  refine ⟨C, E₁, E₄, hC, hpt, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with N hN1 hN
  have hQ_le : ⌊(N : ℝ) ^ (ϑ₁ - ε)⌋₊ ≤ ⌊(N : ℝ) ^ (ϑ₂ - ε)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by linarith))
  have hE1_nn : ∀ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ₂ - ε)⌋₊, 0 ≤ E₁ N q := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact (abs_nonneg _).trans
      ((hpt N q hq1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq1⟩) (Nat.coprime_one_left q)).1)
  have hE4_nn : ∀ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ₂ - ε)⌋₊, 0 ≤ E₄ N q := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact (abs_nonneg _).trans
      ((hpt N q hq1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq1⟩) (Nat.coprime_one_left q)).2)
  have hsub : Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ₁ - ε)⌋₊ ⊆ Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ₂ - ε)⌋₊ :=
    Finset.Icc_subset_Icc_right hQ_le
  exact ⟨(Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hE1_nn q hq).trans hN.1,
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hE4_nn q hq).trans hN.2⟩

/-- At `q = 1, a = 1`, `chebyshevThetaAP Y 1 1` coincides identically with `chebyshevTheta Y`. -/
theorem chebyshevThetaAP_one_one (Y : ℕ) :
    chebyshevThetaAP Y 1 1 = chebyshevTheta Y := by
  unfold chebyshevThetaAP chebyshevTheta
  congr 1
  ext p
  simp [Nat.mod_one]

/-- **Explicit PNT Error Extraction from `q = 1, a = 1` of Pintz's Eq. (1.2)
(Addressing Early Draft Feedback #26, Risk 1 & Suggestion 1)**:
Because `q = 1` (`1 ≤ 1`, `Nat.Coprime 1 1`, `Nat.totient 1 = 1`) is included in `1 ≤ q ≤ Q`,
Pintz's endpoint prime discrepancy at `(q, a) = (1, 1)` equals `chebyshevTheta Y - (Y : ℝ)`. -/
theorem abs_chebyshevTheta_sub_natCast_le_of_endpoint
    {E₁ : ℕ → ℕ → ℝ} (Y : ℕ)
    (h1 : ∀ q : ℕ, 1 ≤ q → ∀ a ∈ Finset.Icc 1 q, Nat.Coprime a q →
      |pintzEndpointPrimeAPDiscrepancy Y q a| ≤ E₁ Y q) :
    |chebyshevTheta Y - (Y : ℝ)| ≤ E₁ Y 1 := by
  have h := h1 1 le_rfl 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) (Nat.coprime_one_left 1)
  unfold pintzEndpointPrimeAPDiscrepancy at h
  rwa [chebyshevThetaAP_one_one, Nat.totient_one, Nat.cast_one, div_one] at h

/-- **Explicit PNT Main-Term Replacement Inequality (`(Y : ℝ) / φ(q) ↦ chebyshevTheta Y / φ(q)`,
Addressing Early Draft Feedback #26, Suggestion 1)**:
Replaces Pintz's literal endpoint main term `(Y : ℝ) / φ(q)` by `chebyshevTheta Y / φ(q)` with
explicit PNT error `|chebyshevTheta Y - (Y : ℝ)| / φ(q)`. -/
theorem abs_pintzPrimeLogAPDiscrepancy_le_of_endpoint_and_pntError
    (Y q a : ℕ) :
    |pintzPrimeLogAPDiscrepancy Y q a| ≤
      |pintzEndpointPrimeAPDiscrepancy Y q a| +
        |chebyshevTheta Y - (Y : ℝ)| / (q.totient : ℝ) := by
  have hid : pintzPrimeLogAPDiscrepancy Y q a =
      pintzEndpointPrimeAPDiscrepancy Y q a -
        (chebyshevTheta Y - (Y : ℝ)) / (q.totient : ℝ) := by
    unfold pintzPrimeLogAPDiscrepancy pintzEndpointPrimeAPDiscrepancy
    ring
  rw [hid]
  have h1 := abs_sub (pintzEndpointPrimeAPDiscrepancy Y q a)
    ((chebyshevTheta Y - (Y : ℝ)) / (q.totient : ℝ))
  have htot_abs : |(q.totient : ℝ)| = (q.totient : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg q.totient)
  have h2 : |(chebyshevTheta Y - (Y : ℝ)) / (q.totient : ℝ)| =
      |chebyshevTheta Y - (Y : ℝ)| / (q.totient : ℝ) := by
    rw [abs_div, htot_abs]
  rwa [h2] at h1

private lemma log_pow_le_const_mul_rpow {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {x : ℝ} (hx1 : 1 ≤ x) :
    (Real.log x) ^ k ≤ (max 1 ((k : ℝ) / δ)) ^ k * x ^ δ := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simpa using Real.one_le_rpow hx1 hδ.le
  · have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    set c : ℝ := δ / (k : ℝ)
    have hc_pos : 0 < c := div_pos hδ hk_pos_r
    have hexp : c * Real.log x ≤ Real.exp (c * Real.log x) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (c * Real.log x))
    have hrw : Real.exp (c * Real.log x) = x ^ c := by
      rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    rw [hrw] at hexp
    have hpow : (c * Real.log x) ^ k ≤ (x ^ c) ^ k :=
      pow_le_pow_left₀ (mul_nonneg hc_pos.le hlog_nn) hexp k
    have hrpow_mul : (x ^ c) ^ k = x ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      congr 1
      dsimp [c]
      exact div_mul_cancel₀ δ hk_pos_r.ne'
    rw [mul_pow, hrpow_mul] at hpow
    have hcinv : ((k : ℝ) / δ) ^ k * c ^ k = 1 := by
      rw [← mul_pow]
      have h1 : ((k : ℝ) / δ) * c = 1 := by
        dsimp [c]; field_simp [hk_pos_r.ne', hδ.ne']
      rw [h1, one_pow]
    have h1 : (Real.log x) ^ k ≤ ((k : ℝ) / δ) ^ k * x ^ δ := by
      have hm := mul_le_mul_of_nonneg_left hpow (pow_nonneg (div_nonneg hk_pos_r.le hδ.le) k)
      calc (Real.log x) ^ k = (((k : ℝ) / δ) ^ k * c ^ k) * (Real.log x) ^ k := by
              rw [hcinv, one_mul]
        _ = ((k : ℝ) / δ) ^ k * (c ^ k * (Real.log x) ^ k) := by ring
        _ ≤ ((k : ℝ) / δ) ^ k * x ^ δ := hm
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hk_pos_r.le hδ.le) (le_max_right 1 _) k)
      (Real.rpow_nonneg hx_pos.le _))

private lemma card_Icc_filter_mod_eq_le (Y q a : ℕ) :
    ((Finset.Icc 1 Y).filter (fun n => n % q = a % q)).card ≤ Y / q + 1 := by
  have h1 := Finset.card_le_card_of_injOn (fun n => n / q)
    (s := (Finset.Icc 1 Y).filter (fun n => n % q = a % q))
    (t := Finset.range (Y / q + 1))
    (fun n hn => by
      have hnY : n ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnY)))
    (fun n₁ hn₁ n₂ hn₂ hdiv => by
      dsimp only at hdiv
      have hm1 : n₁ % q = a % q := (Finset.mem_filter.mp hn₁).2
      have hm2 : n₂ % q = a % q := (Finset.mem_filter.mp hn₂).2
      have hd1 := Nat.div_add_mod n₁ q
      have hd2 := Nat.div_add_mod n₂ q
      rw [← hd1, ← hd2, hdiv, hm1, hm2])
  simpa using h1

private lemma le_fold_max_zero {α : Type*} (s : Finset α) (g : α → ℝ) :
    ∀ z ∈ s, g z ≤ s.fold max 0 g := by
  induction s using Finset.induction_on with
  | empty => intro _ hz; exact False.elim (Finset.notMem_empty _ hz)
  | @insert a t ha ih =>
    intro z hz
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hz with rfl | hzt
    · exact le_max_left _ _
    · exact (ih z hzt).trans (le_max_right _ _)

private lemma fold_max_zero_eq_zero_or_exists_mem {α : Type*} (s : Finset α) (g : α → ℝ) :
    s.fold max 0 g = 0 ∨ ∃ z ∈ s, s.fold max 0 g = g z := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl rfl
  | @insert a t ha ih =>
    rw [Finset.fold_insert ha]
    by_cases hle : t.fold max 0 g ≤ g a
    · rw [max_eq_left hle]
      exact Or.inr ⟨a, Finset.mem_insert_self a t, rfl⟩
    · rw [max_eq_right (le_of_not_ge hle)]
      rcases ih with h0 | ⟨z, hz, heq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨z, Finset.mem_insert_of_mem hz, heq⟩

private lemma exists_grid_bracket_Ico {x K y : ℕ} (hK : 1 ≤ K)
    (hy_gt : x / K < y) (hy_le : y ≤ x) :
    ∃ k ∈ Finset.Ico 1 K, (k * x) / K ≤ y ∧ y ≤ ((k + 1) * x) / K := by
  have hclaim : ∀ m : ℕ, 1 ≤ m → m ≤ K → y ≤ (m * x) / K →
      ∃ k ∈ Finset.Ico 1 K, (k * x) / K ≤ y ∧ y ≤ ((k + 1) * x) / K := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro hm1 hmK hym
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simp only [Nat.zero_add, one_mul] at hym
        omega
      · by_cases hle : y ≤ (m * x) / K
        · rcases ih hm_pos (by omega) hle with ⟨k, hk, h1, h2⟩
          exact ⟨k, hk, h1, h2⟩
        · exact ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩, by omega, hym⟩
  have htop : (K * x) / K = x := Nat.mul_div_right x (by omega : 0 < K)
  exact hclaim K hK le_rfl (by rwa [htop])

private lemma icc_filter_split_ioc {u v : ℕ} (huv : u ≤ v) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.Icc 1 v).filter P =
      (Finset.Icc 1 u).filter P ∪ (Finset.Ioc u v).filter P ∧
    Disjoint ((Finset.Icc 1 u).filter P) ((Finset.Ioc u v).filter P) := by
  refine ⟨?_, ?_⟩
  · ext n
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, hv⟩, hp⟩
      by_cases hnu : n ≤ u
      · exact Or.inl ⟨⟨h1, hnu⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hv⟩, hp⟩
    · rintro (⟨⟨h1, hnu⟩, hp⟩ | ⟨⟨hgt, hv⟩, hp⟩)
      · exact ⟨⟨h1, hnu.trans huv⟩, hp⟩
      · exact ⟨⟨by omega, hv⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1).1
    omega

private lemma chebyshevThetaAP_sub_eq_sum_Ioc {u v : ℕ} (huv : u ≤ v) (q a : ℕ) :
    chebyshevThetaAP v q a - chebyshevThetaAP u q a =
      ∑ p ∈ (Finset.Ioc u v).filter (fun p => Nat.Prime p ∧ p % q = a % q),
        Real.log (p : ℝ) := by
  unfold chebyshevThetaAP
  rcases icc_filter_split_ioc huv (fun p => Nat.Prime p ∧ p % q = a % q) with ⟨hun, hdisj⟩
  rw [hun, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma chebyshevTheta_sub_eq_sum_Ioc {u v : ℕ} (huv : u ≤ v) :
    chebyshevTheta v - chebyshevTheta u =
      ∑ p ∈ (Finset.Ioc u v).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [← chebyshevThetaAP_one_one v, ← chebyshevThetaAP_one_one u,
    chebyshevThetaAP_sub_eq_sum_Ioc huv 1 1]
  congr 1
  ext p
  simp [Nat.mod_one]

private lemma abs_liouvilleSign_cast_eq_one (n : ℕ) :
    |(liouvilleSign n : ℝ)| = 1 := by
  have hsq : ((liouvilleSign n : ℤ) : ℝ) ^ 2 = 1 := by
    unfold liouvilleSign
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h1 : |(liouvilleSign n : ℝ)| ^ 2 = 1 ^ 2 := by
    rw [sq_abs, one_pow]
    exact hsq
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp h1

private lemma abs_pintzShiftedPrimeLiouvilleAddLogAPSum_sub_le_chebyshevThetaAP_sub
    {u v : ℕ} (huv : u ≤ v) (q a : ℕ) :
    |pintzShiftedPrimeLiouvilleAddLogAPSum v q a -
        pintzShiftedPrimeLiouvilleAddLogAPSum u q a| ≤
      chebyshevThetaAP v q a - chebyshevThetaAP u q a := by
  unfold pintzShiftedPrimeLiouvilleAddLogAPSum
  rcases icc_filter_split_ioc huv (fun p => Nat.Prime p ∧ p % q = a % q) with ⟨hun, hdisj⟩
  rw [hun, Finset.sum_union hdisj, add_sub_cancel_left, chebyshevThetaAP_sub_eq_sum_Ioc huv q a]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
    have hp_pr := (Finset.mem_filter.mp hp).2.1
    exact_mod_cast hp_pr.pos
  rw [abs_mul, abs_liouvilleSign_cast_eq_one, one_mul, abs_of_nonneg (Real.log_nonneg hp1)]

/-- **Endpoint-to-Prefix Reduction from Verbatim Pintz (`arXiv:1004.1067`, Eqs. (1.2) & (1.4))
to `PintzTwoSequenceLogWeightedBV` (Addressing Early Draft Feedback #26, Risk 1 & Suggestion 1)**:
For any `0 < ϑ ≤ 1`, Pintz's verbatim endpoint-only two-sequence hypothesis
`PintzVerbatimTwoSequenceBV ϑ` (with main term `N / φ(q)` and no prefix maximization) implies
`PintzTwoSequenceLogWeightedBV ϑ` (uniform over all `1 ≤ y ≤ x` with main term `θ(y) / φ(q)`). -/
theorem pintzVerbatimTwoSequenceBV_implies_logWeightedPrefixBV {ϑ : ℝ}
    (hϑ_pos : 0 < ϑ) (hϑ_le1 : ϑ ≤ 1)
    (hverb : PintzVerbatimTwoSequenceBV ϑ) :
    PintzTwoSequenceLogWeightedBV ϑ := by
  intro ε hε A
  set ε₀ : ℝ := min ε (ϑ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (half_pos hϑ_pos)
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le_half_ϑ : ε₀ ≤ ϑ / 2 := min_le_right _ _
  have hε₀_le_half : ε₀ ≤ 1 / 2 := hε₀_le_half_ϑ.trans (by linarith only [hϑ_le1])
  set B : ℕ := A + 8
  set A' : ℕ := B + A + 8
  rcases hverb (ε₀ / 2) (half_pos hε₀_pos) A' with ⟨C', E₁, E₄, hC'_pos, hpt_E, hev_E⟩
  rcases Filter.eventually_atTop.mp hev_E with ⟨Y₀, hY₀⟩
  -- Define exact prefix/residue maximum majorants `M₁, M₄`:
  let dom (x q : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 x) ×ˢ ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q))
  let M₁ : ℕ → ℕ → ℝ := fun x q =>
    (dom x q).fold max 0 (fun ya => |pintzPrimeLogAPDiscrepancy ya.1 q ya.2|)
  let M₄ : ℕ → ℕ → ℝ := fun x q =>
    (dom x q).fold max 0 (fun ya => |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2|)
  refine ⟨1, M₁, M₄, zero_lt_one, ?_, ?_⟩
  · intro x q _ y hy a ha hcop
    have hmem : (y, a) ∈ dom x q :=
      Finset.mem_product.mpr ⟨hy, Finset.mem_filter.mpr ⟨ha, hcop⟩⟩
    exact ⟨le_fold_max_zero (dom x q)
        (fun ya => |pintzPrimeLogAPDiscrepancy ya.1 q ya.2|) (y, a) hmem,
      le_fold_max_zero (dom x q)
        (fun ya => |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2|) (y, a) hmem⟩
  · -- Prove the `∀ᶠ x in atTop` bound with `C = 1`:
    have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hr_ε8 : Tendsto (fun x : ℕ => (x : ℝ) ^ (ε₀ / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < ε₀ / 8)).comp tendsto_natCast_atTop_atTop
    have hr_1m : Tendsto (fun x : ℕ => (x : ℝ) ^ (1 - ε₀ / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith only [hε₀_le_half] : 0 < 1 - ε₀ / 4)).comp
        tendsto_natCast_atTop_atTop
    set C_logB8 : ℝ := (max 1 ((B : ℝ) / (ε₀ / 8))) ^ B
    set C_logA1 : ℝ := (max 1 (((A + 1 : ℕ) : ℝ) / (ε₀ / 2))) ^ (A + 1)
    set C_end : ℝ := 24 * (2 : ℝ) ^ (A' + 1) * C'
    filter_upwards [Filter.eventually_ge_atTop 16,
      hlog_inf.eventually_ge_atTop (max 8 (8 * C_end)),
      hr_ε8.eventually_ge_atTop (max (4 * C_logB8 + 4) (8 * C_logA1 + 4)),
      hr_1m.eventually_ge_atTop ((Y₀ : ℝ) + 4)]
      with x hx16 hlog_big hr8_big hr1m_big
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx1_r : (1 : ℝ) ≤ (x : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_ge4 : (8 : ℝ) ≤ Real.log (x : ℝ) :=
      (le_max_left 8 _).trans hlog_big
    have hlog_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (by norm_num) hlog_ge4
    have hlog_ge_Cend : 8 * C_end ≤ Real.log (x : ℝ) :=
      (le_max_right 8 _).trans hlog_big
    set Q_orig := ⌊(x : ℝ) ^ (ϑ - ε)⌋₊
    set Q := ⌊(x : ℝ) ^ (ϑ - ε₀)⌋₊
    have hQ_sub : Finset.Icc 1 Q_orig ⊆ Finset.Icc 1 Q :=
      Finset.Icc_subset_Icc_right
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hε₀_le_ε])))
    have hQ_pos : 1 ≤ Q :=
      Nat.floor_pos.mpr (Real.one_le_rpow hx1_r (by linarith only [hε₀_le_half_ϑ, hϑ_pos]))
    have hQ_le_x1m : (Q : ℝ) ≤ (x : ℝ) ^ (1 - ε₀) :=
      (Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hϑ_le1]))
    have hQ_le_x : Q ≤ x := by
      have h1 : (Q : ℝ) ≤ (x : ℝ) :=
        hQ_le_x1m.trans ((Real.rpow_le_rpow_of_exponent_le hx1_r
          (by linarith only [hε₀_pos] : 1 - ε₀ ≤ 1)).trans_eq (Real.rpow_one (x : ℝ)))
      exact_mod_cast h1
    have hM1_nn : ∀ q : ℕ, 0 ≤ M₁ x q := by
      intro q
      rcases fold_max_zero_eq_zero_or_exists_mem (dom x q)
        (fun ya => |pintzPrimeLogAPDiscrepancy ya.1 q ya.2|) with h0 | ⟨_, _, heq⟩
      · change 0 ≤ (dom x q).fold max 0 _; rw [h0]
      · change 0 ≤ (dom x q).fold max 0 _; rw [heq]; exact abs_nonneg _
    have hM4_nn : ∀ q : ℕ, 0 ≤ M₄ x q := by
      intro q
      rcases fold_max_zero_eq_zero_or_exists_mem (dom x q)
        (fun ya => |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2|) with h0 | ⟨_, _, heq⟩
      · change 0 ≤ (dom x q).fold max 0 _; rw [h0]
      · change 0 ≤ (dom x q).fold max 0 _; rw [heq]; exact abs_nonneg _
    -- Set up the polylogarithmic grid `K = ⌊(log x)^B⌋₊ + 1` and `y_k = (k * x) / K`:
    set K : ℕ := ⌊(Real.log (x : ℝ)) ^ B⌋₊ + 1
    have hK_pos : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
    have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hK_gt_logB : (Real.log (x : ℝ)) ^ B < (K : ℝ) := by
      dsimp [K]; exact_mod_cast Nat.lt_floor_add_one ((Real.log (x : ℝ)) ^ B)
    have hlogB_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ B :=
      one_le_pow₀ (by linarith only [hlog_ge4])
    have hK_le_2logB : (K : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ B := by
      have hf : (⌊(Real.log (x : ℝ)) ^ B⌋₊ : ℝ) ≤ (Real.log (x : ℝ)) ^ B :=
        Nat.floor_le (by positivity)
      dsimp [K]; push_cast; linarith only [hf, hlogB_ge1]
    have hK_le_xε4 : (K : ℝ) ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 4) := by
      have h1 := log_pow_le_const_mul_rpow (by positivity : 0 < ε₀ / 8) B hx1_r
      have h2 : 4 * C_logB8 + 4 ≤ (x : ℝ) ^ (ε₀ / 8) := (le_max_left _ _).trans hr8_big
      have hmul : 2 * (Real.log (x : ℝ)) ^ B ≤ 2 * C_logB8 * (x : ℝ) ^ (ε₀ / 8) := by
        dsimp [C_logB8]; linarith only [h1]
      have hsp : (x : ℝ) ^ (ε₀ / 4) = (x : ℝ) ^ (ε₀ / 8) * (x : ℝ) ^ (ε₀ / 8) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      refine hK_le_2logB.trans (hmul.trans ?_)
      rw [hsp]
      have h3 : 2 * C_logB8 ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 8) := by
        have : 0 ≤ C_logB8 := by dsimp [C_logB8]; positivity
        linarith only [h2, this]
      calc 2 * C_logB8 * (x : ℝ) ^ (ε₀ / 8)
          ≤ ((1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 8)) * (x : ℝ) ^ (ε₀ / 8) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx_pos.le _)
        _ = (1 / 2 : ℝ) * ((x : ℝ) ^ (ε₀ / 8) * (x : ℝ) ^ (ε₀ / 8)) := by ring
    -- Properties of every positive grid point `y_m = (m * x) / K` (`1 ≤ m ≤ K`):
    let y_pt : ℕ → ℕ := fun m => (m * x) / K
    have hy1_lo_r : (x : ℝ) ^ (1 - ε₀ / 4) ≤ (y_pt 1 : ℝ) := by
      have hxK_ge : 2 * (x : ℝ) ^ (1 - ε₀ / 4) ≤ (x : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos_r]
        calc 2 * (x : ℝ) ^ (1 - ε₀ / 4) * (K : ℝ)
            ≤ 2 * (x : ℝ) ^ (1 - ε₀ / 4) * ((1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 4)) :=
              mul_le_mul_of_nonneg_left hK_le_xε4 (by positivity)
          _ = (x : ℝ) ^ (1 - ε₀ / 4) * (x : ℝ) ^ (ε₀ / 4) := by ring
          _ = (x : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
      have hdiv_mod := Nat.div_add_mod x K
      have hmod_lt : x % K < K := Nat.mod_lt x (by omega)
      have hcast : (K : ℝ) * ((x / K : ℕ) : ℝ) + ((x % K : ℕ) : ℝ) = (x : ℝ) := by
        exact_mod_cast hdiv_mod
      have hmod_r : ((x % K : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hmod_lt
      have hy1_gt : (x : ℝ) / (K : ℝ) - 1 < (y_pt 1 : ℝ) := by
        dsimp [y_pt]; rw [one_mul]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos_r]
        linarith only [hcast, hmod_r]
      have hge2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 - ε₀ / 4) := by
        have : (0 : ℝ) ≤ (Y₀ : ℝ) := Nat.cast_nonneg Y₀
        linarith only [hr1m_big, this]
      linarith only [hxK_ge, hy1_gt, hge2]
    have hgrid_props : ∀ m ∈ Finset.Icc 1 K,
        Y₀ ≤ y_pt m ∧ 1 ≤ y_pt m ∧ y_pt m ≤ x ∧
        (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (y_pt m : ℝ) ∧
        Q ≤ ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊ ∧
        1 ≤ ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊ := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmK⟩
      have hy1_le_ym : y_pt 1 ≤ y_pt m := by
        dsimp [y_pt]; rw [one_mul]
        exact Nat.div_le_div_right (Nat.le_mul_of_pos_left x hm1)
      have hym_le_x : y_pt m ≤ x := by
        dsimp [y_pt]
        calc (m * x) / K ≤ (K * x) / K := Nat.div_le_div_right (Nat.mul_le_mul_right x hmK)
          _ = x := Nat.mul_div_right x (by omega)
      have hym_lo_r : (x : ℝ) ^ (1 - ε₀ / 4) ≤ (y_pt m : ℝ) :=
        hy1_lo_r.trans (Nat.cast_le.mpr hy1_le_ym)
      have hY0_le : Y₀ ≤ y_pt m := by
        have h0 : (Y₀ : ℝ) ≤ (x : ℝ) ^ (1 - ε₀ / 4) := by linarith only [hr1m_big]
        have hr : (Y₀ : ℝ) ≤ (y_pt m : ℝ) := h0.trans hym_lo_r
        exact_mod_cast hr
      have hym1 : 1 ≤ y_pt m := by
        have h0 : (1 : ℝ) ≤ (x : ℝ) ^ (1 - ε₀ / 4) := by
          have : (0 : ℝ) ≤ (Y₀ : ℝ) := Nat.cast_nonneg Y₀
          linarith only [hr1m_big, this]
        have hr : (1 : ℝ) ≤ (y_pt m : ℝ) := h0.trans hym_lo_r
        exact_mod_cast hr
      have hlog_ym : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (y_pt m : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hym_lo_r
        rw [Real.log_rpow hx_pos] at h1
        have h2 : (1 / 2 : ℝ) ≤ 1 - ε₀ / 4 := by linarith only [hε₀_le_half]
        calc (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ (1 - ε₀ / 4) * Real.log (x : ℝ) :=
              mul_le_mul_of_nonneg_right h2 hlog_pos.le
          _ ≤ Real.log (y_pt m : ℝ) := h1
      have hQ_ym : Q ≤ ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊ := by
        dsimp [Q]
        refine Nat.floor_mono ?_
        have hexp_pos : 0 < ϑ - ε₀ / 2 := by linarith only [hε₀_le_half_ϑ, hϑ_pos]
        have hmul_exp : ϑ - ε₀ ≤ (1 - ε₀ / 4) * (ϑ - ε₀ / 2) := by
          have hid : (1 - ε₀ / 4) * (ϑ - ε₀ / 2) - (ϑ - ε₀) =
              (ε₀ / 8) * (4 - 2 * ϑ + ε₀) := by ring
          have hnn : 0 ≤ (ε₀ / 8) * (4 - 2 * ϑ + ε₀) :=
            mul_nonneg (by linarith only [hε₀_pos]) (by linarith only [hϑ_le1, hε₀_pos])
          linarith only [hid, hnn]
        calc (x : ℝ) ^ (ϑ - ε₀)
            ≤ (x : ℝ) ^ ((1 - ε₀ / 4) * (ϑ - ε₀ / 2)) :=
              Real.rpow_le_rpow_of_exponent_le hx1_r hmul_exp
          _ = ((x : ℝ) ^ (1 - ε₀ / 4)) ^ (ϑ - ε₀ / 2) :=
              Real.rpow_mul hx_pos.le _ _
          _ ≤ (y_pt m : ℝ) ^ (ϑ - ε₀ / 2) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hx_pos.le _) hym_lo_r hexp_pos.le
      have h1_Qym : 1 ≤ ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊ := hQ_pos.trans hQ_ym
      exact ⟨hY0_le, hym1, hym_le_x, hlog_ym, hQ_ym, h1_Qym⟩
    -- Nonnegativity of `E₁ Y q` and `E₄ Y q` for `1 ≤ q`:
    have hE1_nn : ∀ Y q : ℕ, 1 ≤ q → 0 ≤ E₁ Y q :=
      fun Y q hq => (abs_nonneg _).trans
        ((hpt_E Y q hq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩) (Nat.coprime_one_left q)).1)
    have hE4_nn : ∀ Y q : ℕ, 1 ≤ q → 0 ≤ E₄ Y q :=
      fun Y q hq => (abs_nonneg _).trans
        ((hpt_E Y q hq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩) (Nat.coprime_one_left q)).2)
    -- Pointwise per-modulus bound across all `(y, a) ∈ dom x q`:
    set Δ : ℝ := (x : ℝ) / (K : ℝ) + 1
    have hstep_le_Δ : ∀ k : ℕ, ((y_pt (k + 1) : ℝ) - (y_pt k : ℝ)) ≤ Δ := by
      intro k
      have hhi : (y_pt (k + 1) : ℝ) ≤ (((k + 1 : ℕ) : ℝ) * (x : ℝ)) / (K : ℝ) := by
        dsimp [y_pt]
        exact (Nat.cast_div_le).trans_eq (by push_cast; rfl)
      have hdiv_mod := Nat.div_add_mod (k * x) K
      have hmod_lt : (k * x) % K < K := Nat.mod_lt _ (by omega)
      have hcast : (K : ℝ) * ((y_pt k : ℝ)) + (((k * x) % K : ℕ) : ℝ) =
          (k : ℝ) * (x : ℝ) := by
        dsimp [y_pt]; exact_mod_cast hdiv_mod
      have hmod_r : (((k * x) % K : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hmod_lt
      have hlo : ((k : ℝ) * (x : ℝ)) / (K : ℝ) - 1 < (y_pt k : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos_r]
        linarith only [hcast, hmod_r]
      have hpush : (((k + 1 : ℕ) : ℝ) * (x : ℝ)) / (K : ℝ) =
          ((k : ℝ) * (x : ℝ)) / (K : ℝ) + (x : ℝ) / (K : ℝ) := by
        push_cast; ring
      dsimp [Δ]; linarith only [hhi, hlo, hpush]
    have hpt_bound : ∀ q ∈ Finset.Icc 1 Q,
        M₁ x q ≤
          ((2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ)) +
            3 * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) +
            (3 / (q.totient : ℝ)) * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) ∧
        M₄ x q ≤
          ((2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ)) +
            2 * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) +
            (∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
      have hphi_le_q : (q.totient : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
      have hsumE1_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q :=
        Finset.sum_nonneg fun m _ => hE1_nn (y_pt m) q hq1
      have hsumE1_1_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1 :=
        Finset.sum_nonneg fun m _ => hE1_nn (y_pt m) 1 le_rfl
      have hsumE4_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q :=
        Finset.sum_nonneg fun m _ => hE4_nn (y_pt m) q hq1
      have hΔ_nn : 0 ≤ Δ := by dsimp [Δ]; positivity
      -- Bound at any concrete `(y, a) ∈ dom x q`:
      have hpair : ∀ ya ∈ dom x q,
          |pintzPrimeLogAPDiscrepancy ya.1 q ya.2| ≤
            ((2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ)) +
              3 * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) +
              (3 / (q.totient : ℝ)) * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) ∧
          |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2| ≤
            ((2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ)) +
              2 * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) +
              (∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) := by
        rintro ⟨y, a⟩ hya
        rcases Finset.mem_product.mp hya with ⟨hy_icc, ha_filt⟩
        rcases Finset.mem_Icc.mp hy_icc with ⟨hy1, hyx⟩
        rcases Finset.mem_filter.mp ha_filt with ⟨ha_icc, hcop⟩
        by_cases hy_small : y ≤ x / K
        · -- Small prefix `1 ≤ y ≤ x / K`: direct AP count `≤ y / q + 1`:
          have hy_le_xK : (y : ℝ) ≤ (x : ℝ) / (K : ℝ) :=
            (Nat.cast_le.mpr hy_small).trans Nat.cast_div_le
          have hy_le_Δ : (y : ℝ) ≤ Δ := by dsimp [Δ]; linarith only [hy_le_xK]
          have hthetaAP_le :
              chebyshevThetaAP y q a ≤
                ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) * Real.log (x : ℝ) +
                  Real.log (x : ℝ) := by
            unfold chebyshevThetaAP
            have hterm : ∀ p ∈ (Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = a % q),
                Real.log (p : ℝ) ≤ Real.log (x : ℝ) := by
              intro p hp
              have hp_le_x : p ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans hyx
              have hp_pos : (0 : ℝ) < (p : ℝ) :=
                Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              exact Real.log_le_log hp_pos (Nat.cast_le.mpr hp_le_x)
            have hcard_le :
                (((Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
                  ((y / q + 1 : ℕ) : ℝ) := by
              have hsub_c :
                  ((Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card ≤
                    ((Finset.Icc 1 y).filter (fun p => p % q = a % q)).card :=
                Finset.card_le_card fun p hp => by
                  rcases Finset.mem_filter.mp hp with ⟨h1, _, h3⟩
                  exact Finset.mem_filter.mpr ⟨h1, h3⟩
              exact_mod_cast hsub_c.trans (card_Icc_filter_mod_eq_le y q a)
            have hyq_le : ((y / q : ℕ) : ℝ) ≤ ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) := by
              calc ((y / q : ℕ) : ℝ) ≤ (y : ℝ) / (q : ℝ) := Nat.cast_div_le
                _ ≤ ((x : ℝ) / (K : ℝ)) / (q : ℝ) :=
                    div_le_div_of_nonneg_right hy_le_xK (Nat.cast_nonneg q)
                _ ≤ ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) hphi_pos hphi_le_q
            calc (∑ p ∈ (Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = a % q),
                    Real.log (p : ℝ))
                ≤ ∑ _p ∈ (Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = a % q),
                    Real.log (x : ℝ) := Finset.sum_le_sum hterm
              _ = (((Finset.Icc 1 y).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) *
                    Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((y / q + 1 : ℕ) : ℝ) * Real.log (x : ℝ) :=
                    mul_le_mul_of_nonneg_right hcard_le hlog_pos.le
              _ = ((y / q : ℕ) : ℝ) * Real.log (x : ℝ) + Real.log (x : ℝ) := by
                    push_cast; ring
              _ ≤ ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) * Real.log (x : ℝ) +
                    Real.log (x : ℝ) :=
                    add_le_add (mul_le_mul_of_nonneg_right hyq_le hlog_pos.le) le_rfl
          have hthetaAP_nn : 0 ≤ chebyshevThetaAP y q a :=
            Finset.sum_nonneg fun p hp =>
              Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
          have htheta_le : chebyshevTheta y ≤ (y : ℝ) * Real.log (x : ℝ) := by
            unfold chebyshevTheta
            have h1 : (∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime, Real.log (p : ℝ)) ≤
                ∑ _p ∈ Finset.Icc 1 y, Real.log (x : ℝ) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun p hp _ => Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hp).1)).trans ?_
              refine Finset.sum_le_sum fun p hp => Real.log_le_log
                (Nat.cast_pos.mpr (Finset.mem_Icc.mp hp).1)
                (Nat.cast_le.mpr ((Finset.mem_Icc.mp hp).2.trans hyx))
            simpa [Nat.card_Icc] using h1
          have htheta_nn : 0 ≤ chebyshevTheta y :=
            Finset.sum_nonneg fun p hp =>
              Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
          have hdisc1 :
              |pintzPrimeLogAPDiscrepancy y q a| ≤
                (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ) := by
            unfold pintzPrimeLogAPDiscrepancy
            have h1 := abs_sub (chebyshevThetaAP y q a) (chebyshevTheta y / (q.totient : ℝ))
            rw [abs_of_nonneg hthetaAP_nn, abs_of_nonneg (div_nonneg htheta_nn hphi_pos.le)] at h1
            have h2 : chebyshevTheta y / (q.totient : ℝ) ≤
                (Δ * Real.log (x : ℝ)) / (q.totient : ℝ) :=
              div_le_div_of_nonneg_right
                (htheta_le.trans (mul_le_mul_of_nonneg_right hy_le_Δ hlog_pos.le)) hphi_pos.le
            have h3 : ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) * Real.log (x : ℝ) ≤
                (Δ * Real.log (x : ℝ)) / (q.totient : ℝ) := by
              have : (x : ℝ) / (K : ℝ) ≤ Δ := by dsimp [Δ]; linarith
              calc ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) * Real.log (x : ℝ)
                  = (((x : ℝ) / (K : ℝ)) * Real.log (x : ℝ)) / (q.totient : ℝ) := by ring
                _ ≤ (Δ * Real.log (x : ℝ)) / (q.totient : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right this hlog_pos.le) hphi_pos.le
            have h2eq : (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) =
                (Δ * Real.log (x : ℝ)) / (q.totient : ℝ) +
                  (Δ * Real.log (x : ℝ)) / (q.totient : ℝ) := by ring
            linarith only [h1, hthetaAP_le, h2, h3, h2eq]
          have hliouv_le : |pintzShiftedPrimeLiouvilleAddLogAPSum y q a| ≤
              chebyshevThetaAP y q a := by
            simpa [pintzShiftedPrimeLiouvilleAddLogAPSum, chebyshevThetaAP] using
              abs_pintzShiftedPrimeLiouvilleAddLogAPSum_sub_le_chebyshevThetaAP_sub
                (Nat.zero_le y) q a
          have hdisc4 :
              |pintzShiftedPrimeLiouvilleAddLogAPSum y q a| ≤
                (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ) := by
            have h3 : ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) * Real.log (x : ℝ) ≤
                (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) := by
              have : (x : ℝ) / (K : ℝ) ≤ 2 * Δ := by dsimp [Δ]; linarith only [hΔ_nn]
              calc ((x : ℝ) / (K : ℝ)) / (q.totient : ℝ) * Real.log (x : ℝ)
                  = (((x : ℝ) / (K : ℝ)) * Real.log (x : ℝ)) / (q.totient : ℝ) := by ring
                _ ≤ (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_right this hlog_pos.le) hphi_pos.le
            linarith only [hliouv_le, hthetaAP_le, h3]
          exact ⟨by linarith only [hdisc1, hsumE1_nn, hsumE1_1_nn,
              div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hphi_pos.le,
              mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hphi_pos.le) hsumE1_1_nn],
            by linarith only [hdisc4, hsumE1_nn, hsumE4_nn]⟩
        · -- Main range `x / K < y ≤ x`: bracket `y_pt k ≤ y ≤ y_pt (k + 1)` with `1 ≤ k < K`:
          rcases exists_grid_bracket_Ico hK_pos (not_le.mp hy_small) hyx with
            ⟨k, hk_ico, hy_lo, hy_hi⟩
          rcases Finset.mem_Ico.mp hk_ico with ⟨hk1, hk_lt_K⟩
          have hk_mem : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hk1, hk_lt_K.le⟩
          have hk1_mem : k + 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, hk_lt_K⟩
          have hk_ne_k1 : k ≠ k + 1 := by omega
          have hpair_sub_E1 :
              E₁ (y_pt k) q + E₁ (y_pt (k + 1)) q ≤
                ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q := by
            have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.Icc 1 K := by
              intro m hm
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact hk_mem
              · rw [Finset.mem_singleton.mp hm']; exact hk1_mem
            have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun m _ _ => hE1_nn (y_pt m) q hq1)
            rwa [Finset.sum_pair hk_ne_k1] at hs
          have hpair_sub_E1_1 :
              E₁ (y_pt k) 1 + E₁ (y_pt (k + 1)) 1 ≤
                ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1 := by
            have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.Icc 1 K := by
              intro m hm
              rcases Finset.mem_insert.mp hm with rfl | hm'
              · exact hk_mem
              · rw [Finset.mem_singleton.mp hm']; exact hk1_mem
            have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun m _ _ => hE1_nn (y_pt m) 1 le_rfl)
            rwa [Finset.sum_pair hk_ne_k1] at hs
          have hsing_E1 : E₁ (y_pt k) q ≤ ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q :=
            Finset.single_le_sum (fun m _ => hE1_nn (y_pt m) q hq1) hk_mem
          have hsing_E1_1 : E₁ (y_pt k) 1 ≤ ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1 :=
            Finset.single_le_sum (fun m _ => hE1_nn (y_pt m) 1 le_rfl) hk_mem
          have hsing_E4 : E₄ (y_pt k) q ≤ ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q :=
            Finset.single_le_sum (fun m _ => hE4_nn (y_pt m) q hq1) hk_mem
          -- Monotonicity of `chebyshevThetaAP` and `chebyshevTheta` across `y_pt k ≤ y ≤ y_pt (k + 1)`:
          have hthAP_diff_nn : 0 ≤ chebyshevThetaAP y q a - chebyshevThetaAP (y_pt k) q a := by
            rw [chebyshevThetaAP_sub_eq_sum_Ioc hy_lo q a]
            exact Finset.sum_nonneg fun p hp =>
              Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.1.pos)
          have hthAP_diff_le :
              chebyshevThetaAP y q a - chebyshevThetaAP (y_pt k) q a ≤
                chebyshevThetaAP (y_pt (k + 1)) q a - chebyshevThetaAP (y_pt k) q a := by
            have h2 : 0 ≤ chebyshevThetaAP (y_pt (k + 1)) q a - chebyshevThetaAP y q a := by
              rw [chebyshevThetaAP_sub_eq_sum_Ioc hy_hi q a]
              exact Finset.sum_nonneg fun p hp =>
                Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.1.pos)
            linarith only [h2]
          have hth_diff_nn : 0 ≤ chebyshevTheta y - chebyshevTheta (y_pt k) := by
            rw [chebyshevTheta_sub_eq_sum_Ioc hy_lo]
            exact Finset.sum_nonneg fun p hp =>
              Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.pos)
          have hth_diff_le :
              chebyshevTheta y - chebyshevTheta (y_pt k) ≤
                chebyshevTheta (y_pt (k + 1)) - chebyshevTheta (y_pt k) := by
            have h2 : 0 ≤ chebyshevTheta (y_pt (k + 1)) - chebyshevTheta y := by
              rw [chebyshevTheta_sub_eq_sum_Ioc hy_hi]
              exact Finset.sum_nonneg fun p hp =>
                Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.pos)
            linarith only [h2]
          -- Express grid step differences via `pintzEndpointPrimeAPDiscrepancy`:
          have hgrid_AP_step :
              chebyshevThetaAP (y_pt (k + 1)) q a - chebyshevThetaAP (y_pt k) q a ≤
                E₁ (y_pt (k + 1)) q + E₁ (y_pt k) q + Δ / (q.totient : ℝ) := by
            have hid :
                chebyshevThetaAP (y_pt (k + 1)) q a - chebyshevThetaAP (y_pt k) q a =
                  pintzEndpointPrimeAPDiscrepancy (y_pt (k + 1)) q a -
                    pintzEndpointPrimeAPDiscrepancy (y_pt k) q a +
                    ((y_pt (k + 1) : ℝ) - (y_pt k : ℝ)) / (q.totient : ℝ) := by
              unfold pintzEndpointPrimeAPDiscrepancy; ring
            have he1 := (hpt_E (y_pt (k + 1)) q hq1 a ha_icc hcop).1
            have he0 := (hpt_E (y_pt k) q hq1 a ha_icc hcop).1
            have h1 := le_abs_self (pintzEndpointPrimeAPDiscrepancy (y_pt (k + 1)) q a)
            have h0 := neg_le_abs (pintzEndpointPrimeAPDiscrepancy (y_pt k) q a)
            have hΔ_div : ((y_pt (k + 1) : ℝ) - (y_pt k : ℝ)) / (q.totient : ℝ) ≤
                Δ / (q.totient : ℝ) :=
              div_le_div_of_nonneg_right (hstep_le_Δ k) hphi_pos.le
            linarith only [hid, he1, he0, h1, h0, hΔ_div]
          have hgrid_th_step :
              chebyshevTheta (y_pt (k + 1)) - chebyshevTheta (y_pt k) ≤
                E₁ (y_pt (k + 1)) 1 + E₁ (y_pt k) 1 + Δ := by
            have he1 := abs_chebyshevTheta_sub_natCast_le_of_endpoint (y_pt (k + 1))
              (fun q' hq' a' ha' hc' => (hpt_E (y_pt (k + 1)) q' hq' a' ha' hc').1)
            have he0 := abs_chebyshevTheta_sub_natCast_le_of_endpoint (y_pt k)
              (fun q' hq' a' ha' hc' => (hpt_E (y_pt k) q' hq' a' ha' hc').1)
            have h1 := le_abs_self (chebyshevTheta (y_pt (k + 1)) - (y_pt (k + 1) : ℝ))
            have h0 := neg_le_abs (chebyshevTheta (y_pt k) - (y_pt k : ℝ))
            have hstep := hstep_le_Δ k
            linarith only [he1, he0, h1, h0, hstep]
          -- Assemble `|pintzPrimeLogAPDiscrepancy y q a|` and `|pintzShiftedPrimeLiouvilleAddLogAPSum y q a|`:
          have hlog_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by linarith only [hlog_ge4]
          have h2Δ_le : 2 * Δ / (q.totient : ℝ) ≤
              (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ) := by
            have hmul : 2 * Δ ≤ 2 * Δ * Real.log (x : ℝ) :=
              le_mul_of_one_le_right (mul_nonneg (by norm_num) hΔ_nn) hlog_ge1
            have hdiv : 2 * Δ / (q.totient : ℝ) ≤
                (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) :=
              div_le_div_of_nonneg_right hmul hphi_pos.le
            linarith only [hdiv, hlog_pos]
          refine ⟨?_, ?_⟩
          · have hsplit1 :
                pintzPrimeLogAPDiscrepancy y q a =
                  pintzPrimeLogAPDiscrepancy (y_pt k) q a +
                    (chebyshevThetaAP y q a - chebyshevThetaAP (y_pt k) q a) -
                    (chebyshevTheta y - chebyshevTheta (y_pt k)) / (q.totient : ℝ) := by
              unfold pintzPrimeLogAPDiscrepancy; ring
            have habs_yk :
                |pintzPrimeLogAPDiscrepancy (y_pt k) q a| ≤
                  E₁ (y_pt k) q + E₁ (y_pt k) 1 / (q.totient : ℝ) := by
              refine (abs_pintzPrimeLogAPDiscrepancy_le_of_endpoint_and_pntError
                (y_pt k) q a).trans (add_le_add (hpt_E (y_pt k) q hq1 a ha_icc hcop).1 ?_)
              exact div_le_div_of_nonneg_right
                (abs_chebyshevTheta_sub_natCast_le_of_endpoint (y_pt k)
                  (fun q' hq' a' ha' hc' => (hpt_E (y_pt k) q' hq' a' ha' hc').1))
                hphi_pos.le
            have habs_y :
                |pintzPrimeLogAPDiscrepancy y q a| ≤
                  |pintzPrimeLogAPDiscrepancy (y_pt k) q a| +
                    (chebyshevThetaAP (y_pt (k + 1)) q a - chebyshevThetaAP (y_pt k) q a) +
                    (chebyshevTheta (y_pt (k + 1)) - chebyshevTheta (y_pt k)) /
                      (q.totient : ℝ) := by
              rw [hsplit1]
              have ht1 := abs_sub
                (pintzPrimeLogAPDiscrepancy (y_pt k) q a +
                  (chebyshevThetaAP y q a - chebyshevThetaAP (y_pt k) q a))
                ((chebyshevTheta y - chebyshevTheta (y_pt k)) / (q.totient : ℝ))
              have ht2 := abs_add_le
                (pintzPrimeLogAPDiscrepancy (y_pt k) q a)
                (chebyshevThetaAP y q a - chebyshevThetaAP (y_pt k) q a)
              rw [abs_of_nonneg hthAP_diff_nn] at ht2
              rw [abs_of_nonneg (div_nonneg hth_diff_nn hphi_pos.le)] at ht1
              have hdiv_th :
                  (chebyshevTheta y - chebyshevTheta (y_pt k)) / (q.totient : ℝ) ≤
                    (chebyshevTheta (y_pt (k + 1)) - chebyshevTheta (y_pt k)) /
                      (q.totient : ℝ) :=
                div_le_div_of_nonneg_right hth_diff_le hphi_pos.le
              linarith only [ht1, ht2, hthAP_diff_le, hdiv_th]
            have hth_div_step :
                (chebyshevTheta (y_pt (k + 1)) - chebyshevTheta (y_pt k)) / (q.totient : ℝ) ≤
                  (E₁ (y_pt (k + 1)) 1 + E₁ (y_pt k) 1) / (q.totient : ℝ) +
                    Δ / (q.totient : ℝ) := by
              have hd := div_le_div_of_nonneg_right hgrid_th_step hphi_pos.le
              have hrw : (E₁ (y_pt (k + 1)) 1 + E₁ (y_pt k) 1 + Δ) / (q.totient : ℝ) =
                  (E₁ (y_pt (k + 1)) 1 + E₁ (y_pt k) 1) / (q.totient : ℝ) +
                    Δ / (q.totient : ℝ) := by ring
              rwa [hrw] at hd
            have hE1_1_comb :
                E₁ (y_pt k) 1 / (q.totient : ℝ) +
                  (E₁ (y_pt (k + 1)) 1 + E₁ (y_pt k) 1) / (q.totient : ℝ) ≤
                  (3 / (q.totient : ℝ)) * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) := by
              have hnum : 2 * E₁ (y_pt k) 1 + E₁ (y_pt (k + 1)) 1 ≤
                  3 * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) := by
                linarith only [hsing_E1_1, hpair_sub_E1_1, hsumE1_1_nn]
              have hd := div_le_div_of_nonneg_right hnum hphi_pos.le
              calc E₁ (y_pt k) 1 / (q.totient : ℝ) +
                      (E₁ (y_pt (k + 1)) 1 + E₁ (y_pt k) 1) / (q.totient : ℝ)
                  = (2 * E₁ (y_pt k) 1 + E₁ (y_pt (k + 1)) 1) / (q.totient : ℝ) := by ring
                _ ≤ (3 * ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) / (q.totient : ℝ) := hd
                _ = (3 / (q.totient : ℝ)) * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) := by ring
            have hE1_comb :
                2 * E₁ (y_pt k) q + E₁ (y_pt (k + 1)) q ≤
                  3 * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) := by
              linarith only [hsing_E1, hpair_sub_E1, hsumE1_nn]
            have hΔ_twice : Δ / (q.totient : ℝ) + Δ / (q.totient : ℝ) =
                2 * Δ / (q.totient : ℝ) := by ring
            linarith only [habs_y, habs_yk, hgrid_AP_step, hth_div_step,
              hE1_1_comb, hE1_comb, h2Δ_le, hΔ_twice]
          · have hsplit4 :
                pintzShiftedPrimeLiouvilleAddLogAPSum y q a =
                  pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a +
                    (pintzShiftedPrimeLiouvilleAddLogAPSum y q a -
                      pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a) := by ring
            have ht1 : |pintzShiftedPrimeLiouvilleAddLogAPSum y q a| ≤
                |pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a| +
                  (chebyshevThetaAP (y_pt (k + 1)) q a - chebyshevThetaAP (y_pt k) q a) := by
              rw [hsplit4]
              have ha1 := abs_add_le
                (pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a)
                (pintzShiftedPrimeLiouvilleAddLogAPSum y q a -
                  pintzShiftedPrimeLiouvilleAddLogAPSum (y_pt k) q a)
              have ha2 := abs_pintzShiftedPrimeLiouvilleAddLogAPSum_sub_le_chebyshevThetaAP_sub
                hy_lo q a
              linarith only [ha1, ha2, hthAP_diff_le]
            have he4 := (hpt_E (y_pt k) q hq1 a ha_icc hcop).2
            have hE1_comb2 :
                E₁ (y_pt (k + 1)) q + E₁ (y_pt k) q ≤
                  2 * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) := by
              linarith only [hpair_sub_E1, hsumE1_nn]
            have hΔ_le_2Δ : Δ / (q.totient : ℝ) ≤ 2 * Δ / (q.totient : ℝ) :=
              div_le_div_of_nonneg_right (by linarith only [hΔ_nn]) hphi_pos.le
            linarith only [ht1, he4, hsing_E4, hgrid_AP_step, hE1_comb2, hΔ_le_2Δ, h2Δ_le]
      -- Conclude for `M₁ x q` and `M₄ x q`:
      refine ⟨?_, ?_⟩
      · rcases fold_max_zero_eq_zero_or_exists_mem (dom x q)
          (fun ya => |pintzPrimeLogAPDiscrepancy ya.1 q ya.2|) with h0 | ⟨ya, hya, heq⟩
        · change (dom x q).fold max 0 _ ≤ _
          rw [h0]
          have : 0 ≤ (3 / (q.totient : ℝ)) * (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) :=
            mul_nonneg (by positivity) hsumE1_1_nn
          have : 0 ≤ (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) := by positivity
          linarith
        · change (dom x q).fold max 0 _ ≤ _
          rw [heq]; exact (hpair ya hya).1
      · rcases fold_max_zero_eq_zero_or_exists_mem (dom x q)
          (fun ya => |pintzShiftedPrimeLiouvilleAddLogAPSum ya.1 q ya.2|) with h0 | ⟨ya, hya, heq⟩
        · change (dom x q).fold max 0 _ ≤ _
          rw [h0]
          have : 0 ≤ (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) := by positivity
          linarith
        · change (dom x q).fold max 0 _ ≤ _
          rw [heq]; exact (hpair ya hya).2
    -- Sum `hpt_bound` over `q ∈ Finset.Icc 1 Q` and bound each piece by `(1 / 4) * x / (log x)^A`:
    have hinv_tot : (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) ≤
        4 * (Real.log (x : ℝ)) ^ 2 := by
      have h1 := sum_Icc_inv_totient_le hQ_pos
      have hlogQ_le : 1 + Real.log (Q : ℝ) ≤ 2 * Real.log (x : ℝ) := by
        have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
        have hl : Real.log (Q : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log hQ_pos_r (Nat.cast_le.mpr hQ_le_x)
        linarith only [hl, hlog_ge4]
      have h1_nn : 0 ≤ 1 + Real.log (Q : ℝ) := by
        have h1Q : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ_pos
        linarith [Real.log_nonneg h1Q]
      calc (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ))
          ≤ (1 + Real.log (Q : ℝ)) ^ 2 := h1
        _ ≤ (2 * Real.log (x : ℝ)) ^ 2 := pow_le_pow_left₀ h1_nn hlogQ_le 2
        _ = 4 * (Real.log (x : ℝ)) ^ 2 := by ring
    -- Bound 1: `∑_{q ∈ Icc 1 Q} ((2 * Δ * log x) / φ(q) + log x) ≤ (1 / 2) * x / (log x)^A`:
    have hpiece_grid_span :
        (∑ q ∈ Finset.Icc 1 Q,
          ((2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ) + Real.log (x : ℝ))) ≤
          (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
      rw [Finset.sum_add_distrib]
      have h1_eq : (∑ q ∈ Finset.Icc 1 Q, (2 * Δ * Real.log (x : ℝ)) / (q.totient : ℝ)) =
          (2 * Δ * Real.log (x : ℝ)) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      have hΔ_hi : Δ ≤ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ B := by
        dsimp [Δ]
        have hxK_le : (x : ℝ) / (K : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ B :=
          div_le_div_of_nonneg_left hx_pos.le (pow_pos hlog_pos B) hK_gt_logB.le
        have h1_le : (1 : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ B := by
          rw [one_le_div (pow_pos hlog_pos B)]
          calc (Real.log (x : ℝ)) ^ B ≤ (K : ℝ) := hK_gt_logB.le
            _ ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (ε₀ / 4) := hK_le_xε4
            _ ≤ 1 * (x : ℝ) ^ (1 : ℝ) :=
                mul_le_mul (by norm_num)
                  (Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hε₀_le_half]))
                  (Real.rpow_nonneg hx_pos.le _) zero_le_one
            _ = (x : ℝ) := by rw [one_mul, Real.rpow_one]
        have h2eq : 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ B =
            (x : ℝ) / (Real.log (x : ℝ)) ^ B + (x : ℝ) / (Real.log (x : ℝ)) ^ B := by ring
        linarith only [hxK_le, h1_le, h2eq]
      have hterm1 :
          (2 * Δ * Real.log (x : ℝ)) * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) ≤
            (1 / 4 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        have hm1 : 2 * Δ * Real.log (x : ℝ) ≤
            4 * (x : ℝ) * Real.log (x : ℝ) / (Real.log (x : ℝ)) ^ B := by
          calc 2 * Δ * Real.log (x : ℝ)
              ≤ 2 * (2 * (x : ℝ) / (Real.log (x : ℝ)) ^ B) * Real.log (x : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith only [hΔ_hi]) hlog_pos.le
            _ = 4 * (x : ℝ) * Real.log (x : ℝ) / (Real.log (x : ℝ)) ^ B := by ring
        have hm2 := mul_le_mul hm1 hinv_tot
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        refine hm2.trans ?_
        have hpow_split : (Real.log (x : ℝ)) ^ B =
            (Real.log (x : ℝ)) ^ A * (Real.log (x : ℝ)) ^ 3 * (Real.log (x : ℝ)) ^ 5 := by
          dsimp [B]
          rw [show A + 8 = A + 3 + 5 by omega, pow_add, pow_add]
        rw [hpow_split]
        have hlog_ne : Real.log (x : ℝ) ≠ 0 := hlog_pos.ne'
        have hA_ne : (Real.log (x : ℝ)) ^ A ≠ 0 := (pow_pos hlog_pos A).ne'
        have h5_ne : (Real.log (x : ℝ)) ^ 5 ≠ 0 := (pow_pos hlog_pos 5).ne'
        have hsimpl :
            (4 * (x : ℝ) * Real.log (x : ℝ) /
              ((Real.log (x : ℝ)) ^ A * (Real.log (x : ℝ)) ^ 3 * (Real.log (x : ℝ)) ^ 5)) *
              (4 * (Real.log (x : ℝ)) ^ 2) =
            (16 / (Real.log (x : ℝ)) ^ 5) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by
          field_simp [hlog_ne, hA_ne, h5_ne]; ring
        rw [hsimpl]
        have hlog5_ge : (64 : ℝ) ≤ (Real.log (x : ℝ)) ^ 5 := by
          have hp5 : (8 : ℝ) ^ 5 ≤ (Real.log (x : ℝ)) ^ 5 :=
            pow_le_pow_left₀ (by norm_num) hlog_ge4 5
          linarith only [hp5]
        have hrat : (16 : ℝ) / (Real.log (x : ℝ)) ^ 5 ≤ 1 / 4 := by
          rw [div_le_iff₀ (pow_pos hlog_pos 5)]
          linarith only [hlog5_ge]
        calc (16 / (Real.log (x : ℝ)) ^ 5) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A)
            ≤ (1 / 4 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = (1 / 4 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by ring
      have hterm2 :
          (∑ _q ∈ Finset.Icc 1 Q, Real.log (x : ℝ)) ≤
            (1 / 4 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [le_div_iff₀ (pow_pos hlog_pos A)]
        have hlogA1 : (Real.log (x : ℝ)) ^ (A + 1) ≤ C_logA1 * (x : ℝ) ^ (ε₀ / 2) := by
          simpa [C_logA1] using log_pow_le_const_mul_rpow (by positivity : 0 < ε₀ / 2) (A + 1) hx1_r
        have h8C : 8 * C_logA1 ≤ (x : ℝ) ^ (ε₀ / 2) := by
          have h1 : 8 * C_logA1 + 4 ≤ (x : ℝ) ^ (ε₀ / 8) := (le_max_right _ _).trans hr8_big
          have h2 : (x : ℝ) ^ (ε₀ / 8) ≤ (x : ℝ) ^ (ε₀ / 2) :=
            Real.rpow_le_rpow_of_exponent_le hx1_r (by linarith only [hε₀_pos])
          linarith only [h1, h2]
        calc (Q : ℝ) * Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ A
            = (Q : ℝ) * (Real.log (x : ℝ)) ^ (A + 1) := by rw [pow_succ]; ring
          _ ≤ (x : ℝ) ^ (1 - ε₀) * (C_logA1 * (x : ℝ) ^ (ε₀ / 2)) :=
              mul_le_mul hQ_le_x1m hlogA1 (pow_nonneg hlog_pos.le _) (by positivity)
          _ = (x : ℝ) ^ (1 - ε₀) * (x : ℝ) ^ (ε₀ / 2) * C_logA1 := by ring
          _ ≤ (x : ℝ) ^ (1 - ε₀) * (x : ℝ) ^ (ε₀ / 2) * ((1 / 8 : ℝ) * (x : ℝ) ^ (ε₀ / 2)) :=
              mul_le_mul_of_nonneg_left (by linarith only [h8C]) (by positivity)
          _ = (1 / 8 : ℝ) * ((x : ℝ) ^ (1 - ε₀) * (x : ℝ) ^ (ε₀ / 2) * (x : ℝ) ^ (ε₀ / 2)) := by
              ring
          _ = (1 / 8 : ℝ) * (x : ℝ) := by
              rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
              have : 1 - ε₀ + ε₀ / 2 + ε₀ / 2 = (1 : ℝ) := by ring
              rw [this, Real.rpow_one]
          _ ≤ (1 / 4 : ℝ) * (x : ℝ) := by linarith only [hx_pos]
      rw [h1_eq]
      exact (add_le_add hterm1 hterm2).trans_eq (by ring)
    -- Bound 2: Endpoint grid sums `∑_{m ∈ Icc 1 K} ∑_{q ∈ Icc 1 Q} E_i (y_pt m) q`:
    have hendpoint_each : ∀ m ∈ Finset.Icc 1 K,
        (∑ q ∈ Finset.Icc 1 Q, E₁ (y_pt m) q) ≤
          ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' ∧
        (∑ q ∈ Finset.Icc 1 Q, E₄ (y_pt m) q) ≤
          ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' ∧
        E₁ (y_pt m) 1 ≤
          ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' := by
      intro m hm
      rcases hgrid_props m hm with ⟨hY0_m, _, hym_x, hlog_ym, hQ_ym, h1_Qym⟩
      rcases hY₀ (y_pt m) hY0_m with ⟨hE1_m, hE4_m⟩
      set Q_m := ⌊(y_pt m : ℝ) ^ (ϑ - ε₀ / 2)⌋₊
      have hsub_m : Finset.Icc 1 Q ⊆ Finset.Icc 1 Q_m := Finset.Icc_subset_Icc_right hQ_ym
      have h1_mem_m : 1 ∈ Finset.Icc 1 Q_m := Finset.mem_Icc.mpr ⟨le_rfl, h1_Qym⟩
      have hrhs_m :
          C' * (y_pt m : ℝ) / (Real.log (y_pt m : ℝ)) ^ A' ≤
            ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' := by
        have hnum : C' * (y_pt m : ℝ) ≤ C' * (x : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hym_x) hC'_pos.le
        have hhalf_pos : 0 < (Real.log (x : ℝ) / 2) := half_pos hlog_pos
        have hden : (Real.log (x : ℝ) / 2) ^ A' ≤ (Real.log (y_pt m : ℝ)) ^ A' := by
          have : Real.log (x : ℝ) / 2 ≤ Real.log (y_pt m : ℝ) := by linarith only [hlog_ym]
          exact pow_le_pow_left₀ hhalf_pos.le this A'
        calc C' * (y_pt m : ℝ) / (Real.log (y_pt m : ℝ)) ^ A'
            ≤ C' * (x : ℝ) / (Real.log (x : ℝ) / 2) ^ A' :=
              div_le_div₀ (mul_nonneg hC'_pos.le hx_pos.le) hnum (pow_pos hhalf_pos A') hden
          _ = ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' := by
              rw [div_pow, div_div_eq_mul_div]; ring
      refine ⟨?_, ?_, ?_⟩
      · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_m
          fun q hq _ => hE1_nn (y_pt m) q (Finset.mem_Icc.mp hq).1).trans (hE1_m.trans hrhs_m)
      · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_m
          fun q hq _ => hE4_nn (y_pt m) q (Finset.mem_Icc.mp hq).1).trans (hE4_m.trans hrhs_m)
      · exact (Finset.single_le_sum
          (fun q hq => hE1_nn (y_pt m) q (Finset.mem_Icc.mp hq).1) h1_mem_m).trans
          (hE1_m.trans hrhs_m)
    -- Bound the combined `K`-sum of endpoint terms by `(1 / 2) * x / (log x)^A`:
    have hendpoint_total :
        3 * (∑ q ∈ Finset.Icc 1 Q, ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) +
          (∑ q ∈ Finset.Icc 1 Q, (3 / (q.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) ≤
          (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A ∧
        2 * (∑ q ∈ Finset.Icc 1 Q, ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) q) +
          (∑ q ∈ Finset.Icc 1 Q, ∑ m ∈ Finset.Icc 1 K, E₄ (y_pt m) q) ≤
          (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
      rw [Finset.sum_comm (s := Finset.Icc 1 Q) (t := Finset.Icc 1 K)]
      rw [Finset.sum_comm (s := Finset.Icc 1 Q) (t := Finset.Icc 1 K)
        (f := fun q m => E₄ (y_pt m) q)]
      have hA'_eq : A' = B + (A + 8) := by dsimp [A']; omega
      have hpos_2A'C : 0 < (2 : ℝ) ^ A' * C' :=
        mul_pos (pow_pos (by norm_num) A') hC'_pos
      have hrhs_A'_nn : 0 ≤ ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' :=
        div_nonneg (mul_nonneg hpos_2A'C.le hx_pos.le) (pow_nonneg hlog_pos.le A')
      have hW_pos : 0 < (x : ℝ) / (Real.log (x : ℝ)) ^ A :=
        div_pos hx_pos (pow_pos hlog_pos A)
      have hS1 :
          (∑ m ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 Q, E₁ (y_pt m) q) ≤
            (2 * (2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 8) := by
        have h1 : (∑ m ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 Q, E₁ (y_pt m) q) ≤
            ∑ _m ∈ Finset.Icc 1 K, ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' :=
          Finset.sum_le_sum fun m hm => (hendpoint_each m hm).1
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        refine h1.trans ((mul_le_mul_of_nonneg_right hK_le_2logB hrhs_A'_nn).trans_eq ?_)
        nth_rw 2 [hA'_eq]
        rw [pow_add (Real.log (x : ℝ)) B (A + 8)]
        have hB_ne : (Real.log (x : ℝ)) ^ B ≠ 0 := (pow_pos hlog_pos B).ne'
        have hA8_ne : (Real.log (x : ℝ)) ^ (A + 8) ≠ 0 := (pow_pos hlog_pos (A + 8)).ne'
        field_simp [hB_ne, hA8_ne]
      have hS4 :
          (∑ m ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 Q, E₄ (y_pt m) q) ≤
            (2 * (2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 8) := by
        have h1 : (∑ m ∈ Finset.Icc 1 K, ∑ q ∈ Finset.Icc 1 Q, E₄ (y_pt m) q) ≤
            ∑ _m ∈ Finset.Icc 1 K, ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' :=
          Finset.sum_le_sum fun m hm => (hendpoint_each m hm).2.1
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        refine h1.trans ((mul_le_mul_of_nonneg_right hK_le_2logB hrhs_A'_nn).trans_eq ?_)
        nth_rw 2 [hA'_eq]
        rw [pow_add (Real.log (x : ℝ)) B (A + 8)]
        have hB_ne : (Real.log (x : ℝ)) ^ B ≠ 0 := (pow_pos hlog_pos B).ne'
        have hA8_ne : (Real.log (x : ℝ)) ^ (A + 8) ≠ 0 := (pow_pos hlog_pos (A + 8)).ne'
        field_simp [hB_ne, hA8_ne]
      have hS1_1 :
          (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) ≤
            (2 * (2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 8) := by
        have h1 : (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) ≤
            ∑ _m ∈ Finset.Icc 1 K, ((2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ A' :=
          Finset.sum_le_sum fun m hm => (hendpoint_each m hm).2.2
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        refine h1.trans ((mul_le_mul_of_nonneg_right hK_le_2logB hrhs_A'_nn).trans_eq ?_)
        nth_rw 2 [hA'_eq]
        rw [pow_add (Real.log (x : ℝ)) B (A + 8)]
        have hB_ne : (Real.log (x : ℝ)) ^ B ≠ 0 := (pow_pos hlog_pos B).ne'
        have hA8_ne : (Real.log (x : ℝ)) ^ (A + 8) ≠ 0 := (pow_pos hlog_pos (A + 8)).ne'
        field_simp [hB_ne, hA8_ne]
      -- Bound `∑_{q ≤ Q} (3 / φ(q)) * ∑_m E₁(y_m, 1)`:
      have hS1_tot :
          (∑ q ∈ Finset.Icc 1 Q, (3 / (q.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) ≤
            (24 * (2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 6) := by
        have h3sum : (∑ q ∈ Finset.Icc 1 Q, (3 : ℝ) / (q.totient : ℝ)) =
            3 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        have hfac :
            (∑ q ∈ Finset.Icc 1 Q, (3 / (q.totient : ℝ)) * ∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) =
              (3 * (∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q.totient : ℝ))) *
                (∑ m ∈ Finset.Icc 1 K, E₁ (y_pt m) 1) := by
          rw [← Finset.sum_mul, h3sum]
        rw [hfac]
        have hm := mul_le_mul
          (mul_le_mul_of_nonneg_left hinv_tot (by norm_num : (0 : ℝ) ≤ 3))
          hS1_1
          (Finset.sum_nonneg fun m _ => hE1_nn (y_pt m) 1 le_rfl)
          (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg hlog_pos.le 2)))
        refine hm.trans_eq ?_
        rw [show A + 8 = (A + 6) + 2 by omega, pow_add (Real.log (x : ℝ)) (A + 6) 2]
        have h1ne : (Real.log (x : ℝ)) ^ (A + 6) ≠ 0 := (pow_pos hlog_pos (A + 6)).ne'
        have h2ne : (Real.log (x : ℝ)) ^ 2 ≠ 0 := (pow_pos hlog_pos 2).ne'
        field_simp [h1ne, h2ne]; ring
      have hsmall8 :
          (2 * (2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 8) ≤
            (1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        rw [pow_add (Real.log (x : ℝ)) A 8]
        have hge : 32 * (2 : ℝ) ^ A' * C' ≤ (Real.log (x : ℝ)) ^ 8 := by
          have h1 : 32 * (2 : ℝ) ^ A' * C' ≤ 8 * C_end := by
            dsimp [C_end]; rw [pow_succ (2 : ℝ) A']
            linarith only [hpos_2A'C]
          have h2 : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 8 := by
            have h7 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 7 :=
              one_le_pow₀ (by linarith only [hlog_ge4])
            calc Real.log (x : ℝ) = Real.log (x : ℝ) * 1 := (mul_one _).symm
              _ ≤ Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ 7 :=
                  mul_le_mul_of_nonneg_left h7 hlog_pos.le
              _ = (Real.log (x : ℝ)) ^ 8 := (pow_succ' _ 7).symm
          linarith only [h1, hlog_ge_Cend, h2]
        have hrat : (2 * (2 : ℝ) ^ A' * C') / (Real.log (x : ℝ)) ^ 8 ≤ 1 / 16 := by
          rw [div_le_iff₀ (pow_pos hlog_pos 8)]; linarith only [hge]
        calc (2 * (2 : ℝ) ^ A' * C') * (x : ℝ) / ((Real.log (x : ℝ)) ^ A * (Real.log (x : ℝ)) ^ 8)
            = ((2 * (2 : ℝ) ^ A' * C') / (Real.log (x : ℝ)) ^ 8) *
                ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by ring
          _ ≤ (1 / 16 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) :=
              mul_le_mul_of_nonneg_right hrat hW_pos.le
          _ = (1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by ring
      have hsmall6 :
          (24 * (2 : ℝ) ^ A' * C') * (x : ℝ) / (Real.log (x : ℝ)) ^ (A + 6) ≤
            (1 / 4 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        rw [pow_add (Real.log (x : ℝ)) A 6]
        have hge : 96 * (2 : ℝ) ^ A' * C' ≤ (Real.log (x : ℝ)) ^ 6 := by
          have h1 : 96 * (2 : ℝ) ^ A' * C' ≤ 8 * C_end := by
            dsimp [C_end]; rw [pow_succ (2 : ℝ) A']
            linarith only [hpos_2A'C]
          have h2 : Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 6 := by
            have h5 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ 5 :=
              one_le_pow₀ (by linarith only [hlog_ge4])
            calc Real.log (x : ℝ) = Real.log (x : ℝ) * 1 := (mul_one _).symm
              _ ≤ Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ 5 :=
                  mul_le_mul_of_nonneg_left h5 hlog_pos.le
              _ = (Real.log (x : ℝ)) ^ 6 := (pow_succ' _ 5).symm
          linarith only [h1, hlog_ge_Cend, h2]
        have hrat : (24 * (2 : ℝ) ^ A' * C') / (Real.log (x : ℝ)) ^ 6 ≤ 1 / 4 := by
          rw [div_le_iff₀ (pow_pos hlog_pos 6)]; linarith only [hge]
        calc (24 * (2 : ℝ) ^ A' * C') * (x : ℝ) / ((Real.log (x : ℝ)) ^ A * (Real.log (x : ℝ)) ^ 6)
            = ((24 * (2 : ℝ) ^ A' * C') / (Real.log (x : ℝ)) ^ 6) *
                ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by ring
          _ ≤ (1 / 4 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) :=
              mul_le_mul_of_nonneg_right hrat hW_pos.le
          _ = (1 / 4 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by ring
      have hadd1 : 3 * ((1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A) +
          (1 / 4 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A ≤
          (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        have hrew : 3 * ((1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A) +
            (1 / 4 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A =
            (7 / 16 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by ring
        have hrew2 : (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A =
            (1 / 2 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by ring
        rw [hrew, hrew2]; linarith only [hW_pos]
      have hadd2 : 2 * ((1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A) +
          (1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A ≤
          (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by
        have hrew : 2 * ((1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A) +
            (1 / 16 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A =
            (3 / 16 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by ring
        have hrew2 : (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A =
            (1 / 2 : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ A) := by ring
        rw [hrew, hrew2]; linarith only [hW_pos]
      refine ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left (hS1.trans hsmall8) (by norm_num : (0 : ℝ) ≤ 3)
        have h2 := hS1_tot.trans hsmall6
        exact (add_le_add h1 h2).trans hadd1
      · have h1 := mul_le_mul_of_nonneg_left (hS1.trans hsmall8) (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := hS4.trans hsmall8
        exact (add_le_add h1 h2).trans hadd2
    -- Final combination over `Finset.Icc 1 Q_orig ⊆ Finset.Icc 1 Q`:
    refine ⟨?_, ?_⟩
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun q _ _ => hM1_nn q).trans ?_
      have hsum1 := Finset.sum_le_sum fun q hq => (hpt_bound q hq).1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc] at hsum1
      have htot := add_le_add hpiece_grid_span hendpoint_total.1
      calc (∑ q ∈ Finset.Icc 1 Q, M₁ x q)
          ≤ (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A +
              (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := hsum1.trans htot
        _ = 1 * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by ring
    · refine (Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun q _ _ => hM4_nn q).trans ?_
      have hsum4 := Finset.sum_le_sum fun q hq => (hpt_bound q hq).2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc] at hsum4
      have htot := add_le_add hpiece_grid_span hendpoint_total.2
      calc (∑ q ∈ Finset.Icc 1 Q, M₄ x q)
          ≤ (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A +
              (1 / 2 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ A := hsum4.trans htot
        _ = 1 * (x : ℝ) / (Real.log (x : ℝ)) ^ A := by ring

/-- **Conditional `0.605` Twin Prime Theorem Directly from Pintz's Verbatim Endpoint Two-Sequence
Hypothesis (`arXiv:1004.1067`, Eqs. (1.2) & (1.4) at Endpoint `N` with Main Term `N / φ(q)`),
Plus `< 1/2` Motohashi Convolution BV and Un-Pre-Sieved Rosser–Jurkat–Richert Main Term
(Addressing Early Draft Feedback #26, Risk 1, Suggestion 1 & Suggestion 4)**:
- Assumes `PintzVerbatimTwoSequenceBV ϑ` at `ϑ ≥ 121 / 200 = 0.605` (evaluated strictly at the
  endpoint `N` with main term `N / φ(q)` for `log p` and `0` for `λ(p + 2) log p`, with no prefix
  maximum in the hypothesis and no `ϑ ≤ 1` cap required by `PintzVerbatimTwoSequenceBV.anti`),
  together with the two classical `< 1/2` / linear-sieve inputs `MotohashiPrimeBoundedConvolutionBV 116 C_conv`
  and `hmain_rosser`.
- Deduces `PintzTwoSequenceLogWeightedBV (min ϑ 1)` via `pintzVerbatimTwoSequenceBV_implies_logWeightedPrefixBV`
  and concludes both `(7 / 1000) * twinSieveScale twinPrimeConstantC2 N ≤ (twinPrimesInWindow ⌊N^{27/100}⌋₊ N).card`
  eventually and `TwinPrimeConjecture`. -/
theorem twinPrimePositiveDensity_and_conjecture_of_pintzVerbatimTwoSequence605_rosserMainTerm_and_motohashi116
    {ϑ C_conv ε_P : ℝ}
    (hϑ : (121 / 200 : ℝ) ≤ ϑ) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hpintz_verb2 : PintzVerbatimTwoSequenceBV ϑ)
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (hmain_rosser :
      ∃ E_rosser_main : ℕ → ℝ,
        Tendsto
          (fun N : ℕ => |E_rosser_main N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let D_605 := iwaniecBase605Level ε_P N
          rosserBaseOnly605ContinuousDensity ε_P *
              twinSieveScale twinPrimeConstantC2 N - E_rosser_main N ≤
            ∑ d ∈ pascadiBaseSupport D_605,
              rosserBaseLowerWeight z D_605 d * pascadiTotientMainTerm z N d) :
    (∀ᶠ N : ℕ in Filter.atTop,
      (7 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((twinPrimesInWindow ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ)) ∧
    TwinPrimeConjecture := by
  set ϑ₀ : ℝ := min ϑ 1
  have hϑ₀_ge : (121 / 200 : ℝ) ≤ ϑ₀ := le_min hϑ (by norm_num)
  have hϑ₀_pos : 0 < ϑ₀ := lt_of_lt_of_le (by norm_num) hϑ₀_ge
  have hϑ₀_le1 : ϑ₀ ≤ 1 := min_le_right ϑ 1
  have hverb₀ : PintzVerbatimTwoSequenceBV ϑ₀ :=
    hpintz_verb2.anti (min_le_left ϑ 1)
  have hprefix : PintzTwoSequenceLogWeightedBV ϑ₀ :=
    pintzVerbatimTwoSequenceBV_implies_logWeightedPrefixBV hϑ₀_pos hϑ₀_le1 hverb₀
  exact twinPrimePositiveDensity_and_conjecture_of_pintzTwoSequenceLogBV605_rosserMainTerm_and_motohashi116
    hϑ₀_ge hCconv hεP_pos hεP_hi hprefix hmoto116 hmain_rosser

/-- Five-sequence corollary directly from Pintz's verbatim five-sequence endpoint hypothesis
`PintzVerbatimFiveSequenceBV ϑ` at `ϑ ≥ 121 / 200 = 0.605` (lowering Pintz's `0.7284` threshold to
`0.605` under `MotohashiPrimeBoundedConvolutionBV 116` and `hmain_rosser`). -/
theorem twinPrimePositiveDensity_and_conjecture_of_pintzVerbatimFiveSequence605_rosserMainTerm_and_motohashi116
    {ϑ C_conv ε_P : ℝ}
    (hϑ : (121 / 200 : ℝ) ≤ ϑ) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hpintz_verb5 : PintzVerbatimFiveSequenceBV ϑ)
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (hmain_rosser :
      ∃ E_rosser_main : ℕ → ℝ,
        Tendsto
          (fun N : ℕ => |E_rosser_main N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) ∧
        ∀ᶠ N : ℕ in atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let D_605 := iwaniecBase605Level ε_P N
          rosserBaseOnly605ContinuousDensity ε_P *
              twinSieveScale twinPrimeConstantC2 N - E_rosser_main N ≤
            ∑ d ∈ pascadiBaseSupport D_605,
              rosserBaseLowerWeight z D_605 d * pascadiTotientMainTerm z N d) :
    (∀ᶠ N : ℕ in Filter.atTop,
      (7 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((twinPrimesInWindow ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ)) ∧
    TwinPrimeConjecture :=
  twinPrimePositiveDensity_and_conjecture_of_pintzVerbatimTwoSequence605_rosserMainTerm_and_motohashi116
    hϑ hCconv hεP_pos hεP_hi hpintz_verb5.toTwoSequence hmoto116 hmain_rosser


/-! ### Part 2: Pre-Sieve Relative-Error Fundamental Lemma at `log D_pre / log G(0) ≈ 1 / (2 * ε_P)`
and Certification Inside the `8 * ε_P` Allowance
(Addressing Early Draft Feedback #26, Risk 3 & Suggestion 3) -/

private lemma oddPrimesBelow_succ_eq (m : ℕ) :
    (3 ≤ m ∧ Nat.Prime m → oddPrimesBelow (m + 1) = insert m (oddPrimesBelow m) ∧
      m ∉ oddPrimesBelow m) ∧
    (¬ (3 ≤ m ∧ Nat.Prime m) → oddPrimesBelow (m + 1) = oddPrimesBelow m) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hm3, hm_pr⟩
    have hm_not : m ∉ oddPrimesBelow m := by
      unfold oddPrimesBelow; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    refine ⟨?_, hm_not⟩
    ext q
    unfold oddPrimesBelow
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hq3, hlt⟩, hq_pr⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with hqe | hlt'
      · exact Or.inl hqe
      · exact Or.inr ⟨⟨hq3, hlt'⟩, hq_pr⟩
    · rintro (hqe | ⟨⟨hq3, hlt'⟩, hq_pr⟩)
      · rw [hqe]; exact ⟨⟨hm3, Nat.lt_succ_self m⟩, hm_pr⟩
      · exact ⟨⟨hq3, Nat.lt_succ_of_lt hlt'⟩, hq_pr⟩
  · intro hnot
    ext q
    unfold oddPrimesBelow
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hq3, hlt⟩, hq_pr⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
      · exact absurd ⟨hq3, hq_pr⟩ hnot
      · exact ⟨⟨hq3, hlt'⟩, hq_pr⟩
    · rintro ⟨⟨hq3, hlt'⟩, hq_pr⟩
      exact ⟨⟨hq3, Nat.lt_succ_of_lt hlt'⟩, hq_pr⟩

private lemma oddEulerTotientProd_sub_succ (m : ℕ) :
    oddEulerTotientProd m - oddEulerTotientProd (m + 1) =
      if 3 ≤ m ∧ Nat.Prime m then (1 / (m.totient : ℝ)) * oddEulerTotientProd m else 0 := by
  by_cases hm : 3 ≤ m ∧ Nat.Prime m
  · rcases (oddPrimesBelow_succ_eq m).1 hm with ⟨hins, hm_not⟩
    rw [ite_true_p50 hm]
    unfold oddEulerTotientProd
    rw [hins, Finset.prod_insert hm_not]; ring
  · have hsame := (oddPrimesBelow_succ_eq m).2 hm
    rw [ite_false_p50 hm]
    unfold oddEulerTotientProd
    rw [hsame]; ring

private lemma oddEulerTotientProd_anti {a b : ℕ} (hab : a ≤ b) :
    oddEulerTotientProd b ≤ oddEulerTotientProd a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hdiff := oddEulerTotientProd_sub_succ k
    have hnn : 0 ≤ oddEulerTotientProd k - oddEulerTotientProd (k + 1) := by
      rw [hdiff]
      split_ifs
      · exact mul_nonneg (by positivity) (oddEulerTotientProd_pos k).le
      · exact le_rfl
    linarith only [ih, hnn]

private lemma oddEulerTotientProd_le_one (u : ℕ) : oddEulerTotientProd u ≤ 1 := by
  have h0 : oddEulerTotientProd 0 = 1 := by
    unfold oddEulerTotientProd
    have : oddPrimesBelow 0 = ∅ := rfl
    rw [this, Finset.prod_empty]
  exact (oddEulerTotientProd_anti (Nat.zero_le u)).trans_eq h0

/-- Exact telescoping identity `∑_{a ≤ p < b, p odd prime} (1 / φ(p)) * V(p) = V(a) - V(b)`. -/
theorem sum_oddPrimes_Ico_div_totient_mul_eulerProd_eq_sub {a b : ℕ} (hab : a ≤ b) :
    (∑ p ∈ (oddPrimesBelow b).filter (fun p => a ≤ p),
      (1 / (p.totient : ℝ)) * oddEulerTotientProd p) =
      oddEulerTotientProd a - oddEulerTotientProd b := by
  induction b, hab using Nat.le_induction with
  | base =>
    have hemp : (oddPrimesBelow a).filter (fun p => a ≤ p) = ∅ := by
      ext p; unfold oddPrimesBelow
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, sub_self]
  | succ k hk ih =>
    have hstep := oddEulerTotientProd_sub_succ k
    by_cases hpr : 3 ≤ k ∧ Nat.Prime k
    · rcases (oddPrimesBelow_succ_eq k).1 hpr with ⟨hins, hk_not⟩
      have hfilt : (oddPrimesBelow (k + 1)).filter (fun p => a ≤ p) =
          insert k ((oddPrimesBelow k).filter (fun p => a ≤ p)) := by
        rw [hins, Finset.filter_insert, ite_true_p50 hk]
      have hk_not_f : k ∉ (oddPrimesBelow k).filter (fun p => a ≤ p) :=
        fun h => hk_not (Finset.mem_filter.mp h).1
      rw [hfilt, Finset.sum_insert hk_not_f, ih]
      rw [ite_true_p50 hpr] at hstep
      linarith only [hstep]
    · have hsame := (oddPrimesBelow_succ_eq k).2 hpr
      rw [hsame, ih]
      rw [ite_false_p50 hpr] at hstep
      linarith only [hstep]

/-- **Exact Discrete Abel Summation Identity Against `oddEulerTotientProd`**:
Rewrites `∑_{a ≤ p ≤ b, p odd prime} (1 / φ(p)) * V(p) * f(p)` into boundary evaluations plus
`∑_{m ∈ Icc a b} V(m + 1) * (f(m + 1) - f(m))` across consecutive integers `m`. -/
theorem sum_oddPrimes_Icc_weighted_eq_abel (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ p ∈ (oddPrimesBelow (b + 1)).filter (fun p => a ≤ p),
      (1 / (p.totient : ℝ)) * oddEulerTotientProd p * f p) =
      oddEulerTotientProd a * f a - oddEulerTotientProd (b + 1) * f (b + 1) +
        ∑ m ∈ Finset.Icc a b, oddEulerTotientProd (m + 1) * (f (m + 1) - f m) := by
  have hlhs_eq : ∀ k : ℕ, a ≤ k →
      (∑ p ∈ (oddPrimesBelow (k + 1)).filter (fun p => a ≤ p),
        (1 / (p.totient : ℝ)) * oddEulerTotientProd p * f p) =
      ∑ m ∈ Finset.Icc a k, (oddEulerTotientProd m - oddEulerTotientProd (m + 1)) * f m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, oddEulerTotientProd_sub_succ a]
      by_cases hpr : 3 ≤ a ∧ Nat.Prime a
      · rcases (oddPrimesBelow_succ_eq a).1 hpr with ⟨hins, ha_not⟩
        have hemp : (oddPrimesBelow a).filter (fun p => a ≤ p) = ∅ := by
          ext p; unfold oddPrimesBelow
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hins, Finset.filter_insert, ite_true_p50 le_rfl, hemp,
          Finset.sum_insert (Finset.notMem_empty a), Finset.sum_empty, add_zero,
          ite_true_p50 hpr]
      · have hsame := (oddPrimesBelow_succ_eq a).2 hpr
        have hemp : (oddPrimesBelow a).filter (fun p => a ≤ p) = ∅ := by
          ext p; unfold oddPrimesBelow
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
        rw [hsame, hemp, Finset.sum_empty, ite_false_p50 hpr, zero_mul]
    | succ m hm ih =>
      have hicc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_icc : m + 1 ∉ Finset.Icc a m := by simp only [Finset.mem_Icc]; omega
      rw [hicc, Finset.sum_insert hnot_icc, ← ih, oddEulerTotientProd_sub_succ (m + 1)]
      by_cases hpr : 3 ≤ m + 1 ∧ Nat.Prime (m + 1)
      · rcases (oddPrimesBelow_succ_eq (m + 1)).1 hpr with ⟨hins, hm1_not⟩
        have hfilt : (oddPrimesBelow (m + 2)).filter (fun p => a ≤ p) =
            insert (m + 1) ((oddPrimesBelow (m + 1)).filter (fun p => a ≤ p)) := by
          rw [hins, Finset.filter_insert, ite_true_p50 (Nat.le_succ_of_le hm)]
        have hm1_not_f : m + 1 ∉ (oddPrimesBelow (m + 1)).filter (fun p => a ≤ p) :=
          fun h => hm1_not (Finset.mem_filter.mp h).1
        rw [hfilt, Finset.sum_insert hm1_not_f, ite_true_p50 hpr]
      · have hsame := (oddPrimesBelow_succ_eq (m + 1)).2 hpr
        rw [hsame, ite_false_p50 hpr, zero_mul, zero_add]
  rw [hlhs_eq b hab]
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]; ring
  | succ m hm ih =>
    have hicc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_icc : m + 1 ∉ Finset.Icc a m := by simp only [Finset.mem_Icc]; omega
    rw [hicc, Finset.sum_insert hnot_icc, Finset.sum_insert hnot_icc, ih]; ring

/-- **Unconditional Mertens Ratio Bounds on `oddEulerTotientProd w / oddEulerTotientProd u`**
derived from first-principles rational PNT (`tendsto_primeCounting_mul_log_div`), discrete Abel
summation (`sum_Ioc_filter_prime_inv_eq_abel`), and `log_log_succ_sub_bounds`. -/
theorem exists_oddEulerTotientProd_mertens_ratio_bounds :
    ∃ N₀ : ℕ, 10000 ≤ N₀ ∧
      ∀ {w u : ℕ}, N₀ ≤ w → w ≤ u →
        (200 / 201 : ℝ) *
            (Real.log (u : ℝ) / Real.log (w : ℝ)) ^ (1 - (1 / 500 : ℝ)) ≤
          oddEulerTotientProd w / oddEulerTotientProd u ∧
        oddEulerTotientProd w / oddEulerTotientProd u ≤
          (201 / 200 : ℝ) *
            (Real.log (u : ℝ) / Real.log (w : ℝ)) ^ (1 + (1 / 500 : ℝ)) := by
  set δ_pnt : ℝ := 1 / 4000
  have hδ_pos : 0 < δ_pnt := by norm_num
  rcases (Metric.tendsto_atTop.mp tendsto_primeCounting_mul_log_div) δ_pnt hδ_pos with
    ⟨N_pnt, hNpnt⟩
  set N₀ : ℕ := max (max 10000 (N_pnt + 2)) (⌊Real.exp 10000⌋₊ + 2)
  have hN₀_10000 : 10000 ≤ N₀ := (le_max_left 10000 _).trans (le_max_left _ _)
  have hN₀_pnt : N_pnt + 2 ≤ N₀ := (le_max_right 10000 _).trans (le_max_left _ _)
  have hN₀_exp : ⌊Real.exp 10000⌋₊ + 2 ≤ N₀ := le_max_right _ _
  refine ⟨N₀, hN₀_10000, ?_⟩
  intro w u hw hu
  rcases eq_or_lt_of_le hu with rfl | hwu_lt
  · have hlogw_pos : 0 < Real.log (w : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < w by omega))
    rw [div_self (oddEulerTotientProd_pos w).ne', div_self hlogw_pos.ne',
      Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    exact ⟨by norm_num, by norm_num⟩
  · -- Product factorization `oddEulerTotientProd w / oddEulerTotientProd u`:
    have hsub_pr : oddPrimesBelow w ⊆ oddPrimesBelow u := by
      intro p hp
      unfold oddPrimesBelow at hp ⊢
      rcases Finset.mem_filter.mp hp with ⟨hico, hpr⟩
      rcases Finset.mem_Ico.mp hico with ⟨h3, hlt⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h3, lt_trans hlt hwu_lt⟩, hpr⟩
    have hfilt_sdiff :
        oddPrimesBelow u \ oddPrimesBelow w =
          (Finset.Ioc (w - 1) (u - 1)).filter Nat.Prime := by
      ext p
      unfold oddPrimesBelow
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h3, hpu⟩, hpr⟩, hnot⟩
        have hwp : w ≤ p := by
          by_contra hlt; exact hnot ⟨⟨h3, not_le.mp hlt⟩, hpr⟩
        exact ⟨⟨by omega, by omega⟩, hpr⟩
      · rintro ⟨⟨hlo, hhi⟩, hpr⟩
        exact ⟨⟨⟨by omega, by omega⟩, hpr⟩, fun ⟨⟨_, hlt⟩, _⟩ => by omega⟩
    have hquot_prod :
        oddEulerTotientProd w / oddEulerTotientProd u =
          ∏ p ∈ (Finset.Ioc (w - 1) (u - 1)).filter Nat.Prime,
            (1 - 1 / (p.totient : ℝ))⁻¹ := by
      unfold oddEulerTotientProd
      have hun : oddPrimesBelow u = oddPrimesBelow w ∪ (oddPrimesBelow u \ oddPrimesBelow w) :=
        (Finset.union_sdiff_of_subset hsub_pr).symm
      have hdisj : Disjoint (oddPrimesBelow w) (oddPrimesBelow u \ oddPrimesBelow w) :=
        Finset.disjoint_sdiff
      have hVw_pos : 0 < ∏ p ∈ oddPrimesBelow w, (1 - 1 / (p.totient : ℝ)) :=
        oddEulerTotientProd_pos w
      have hrem_pos : 0 < ∏ p ∈ oddPrimesBelow u \ oddPrimesBelow w, (1 - 1 / (p.totient : ℝ)) := by
        refine Finset.prod_pos fun p hp => ?_
        have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have h3 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
        rw [Nat.totient_prime hpr]
        have : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
        have hinv : 1 / (((p - 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) this
        linarith only [hinv]
      rw [hun, Finset.prod_union hdisj, ← hfilt_sdiff]
      have hdiv :
          (∏ p ∈ oddPrimesBelow w, (1 - 1 / (p.totient : ℝ))) /
            ((∏ p ∈ oddPrimesBelow w, (1 - 1 / (p.totient : ℝ))) *
              ∏ p ∈ oddPrimesBelow u \ oddPrimesBelow w, (1 - 1 / (p.totient : ℝ))) =
          (∏ p ∈ oddPrimesBelow u \ oddPrimesBelow w, (1 - 1 / (p.totient : ℝ)))⁻¹ := by
        field_simp [hVw_pos.ne', hrem_pos.ne']
      rw [hdiv, Finset.prod_inv_distrib]
    -- Pointwise exponential sandwich on `(1 - 1 / φ(p))⁻¹` for `p > w - 1 ≥ 9999`:
    set S_pr := (Finset.Ioc (w - 1) (u - 1)).filter Nat.Prime
    have hfactor_bounds : ∀ p ∈ S_pr,
        Real.exp ((1 : ℝ) / (p : ℝ)) ≤ (1 - 1 / (p.totient : ℝ))⁻¹ ∧
        (1 - 1 / (p.totient : ℝ))⁻¹ ≤ Real.exp ((2001 / 2000 : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr⟩
      have hp_lo : w ≤ p := by have := (Finset.mem_Ioc.mp hp_ioc).1; omega
      have hp_10000 : 10000 ≤ p := hN₀_10000.trans (hw.trans hp_lo)
      have hp10000_r : (10000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_10000
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith only [hp10000_r]
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp10000_r]
      have hpm2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith only [hp10000_r]
      have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have htot_eq : (1 - 1 / (p.totient : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 2) := by
        rw [Nat.totient_prime hp_pr, hpm1_cast]
        have hsub1 : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          field_simp [hpm1_pos.ne']; ring
        rw [hsub1, inv_div]
        field_simp [hpm2_pos.ne']; ring
      rw [htot_eq]
      refine ⟨?_, ?_⟩
      · have he1 := Real.add_one_le_exp (-(1 / (p : ℝ)))
        have hprod1 : Real.exp (-(1 / (p : ℝ))) * Real.exp (1 / (p : ℝ)) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hmul := mul_le_mul_of_nonneg_right he1 (Real.exp_pos (1 / (p : ℝ))).le
        rw [hprod1] at hmul
        have hexp_le : Real.exp (1 / (p : ℝ)) ≤ 1 + 1 / ((p : ℝ) - 1) := by
          have hrew : (1 - 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) = 1 := by
            field_simp [hp_pos.ne', hpm1_pos.ne']; ring
          have hnn1 : 0 ≤ 1 + 1 / ((p : ℝ) - 1) := add_nonneg zero_le_one (div_nonneg zero_le_one hpm1_pos.le)
          have hm2 := mul_le_mul_of_nonneg_left hmul hnn1
          have hsimp : (1 + 1 / ((p : ℝ) - 1)) *
              ((-(1 / (p : ℝ)) + 1) * Real.exp (1 / (p : ℝ))) =
              ((1 - 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1))) * Real.exp (1 / (p : ℝ)) := by ring
          rw [hsimp, hrew, one_mul] at hm2
          linarith only [hm2]
        refine hexp_le.trans (add_le_add le_rfl ?_)
        exact div_le_div_of_nonneg_left zero_le_one hpm2_pos (by linarith only [hp10000_r])
      · have hpm2_ge : (2000 / 2001 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 2 := by linarith only [hp10000_r]
        have hinv_le : 1 / ((p : ℝ) - 2) ≤ (2001 / 2000 : ℝ) * ((1 : ℝ) / (p : ℝ)) := by
          have hpos2 : 0 < (2000 / 2001 : ℝ) * (p : ℝ) := by positivity
          have hd := div_le_div_of_nonneg_left zero_le_one hpos2 hpm2_ge
          refine hd.trans_eq ?_
          field_simp [hp_pos.ne']
        calc 1 + 1 / ((p : ℝ) - 2)
            ≤ 1 + (2001 / 2000 : ℝ) * ((1 : ℝ) / (p : ℝ)) := add_le_add le_rfl hinv_le
          _ ≤ Real.exp ((2001 / 2000 : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
              have := Real.add_one_le_exp ((2001 / 2000 : ℝ) * ((1 : ℝ) / (p : ℝ)))
              linarith only [this]
    -- Product of `Real.exp` over `S_pr`:
    have hprod_lo :
        Real.exp (∑ p ∈ S_pr, (1 : ℝ) / (p : ℝ)) ≤
          oddEulerTotientProd w / oddEulerTotientProd u := by
      rw [hquot_prod, Real.exp_sum]
      have hind : ∀ T : Finset ℕ,
          (∀ p ∈ T, Real.exp ((1 : ℝ) / (p : ℝ)) ≤ (1 - 1 / (p.totient : ℝ))⁻¹) →
          (∏ p ∈ T, Real.exp ((1 : ℝ) / (p : ℝ))) ≤ ∏ p ∈ T, (1 - 1 / (p.totient : ℝ))⁻¹ := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_le := hT a (Finset.mem_insert_self a t)
          have ht_le := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
          exact mul_le_mul ha_le ht_le
            (Finset.prod_nonneg fun p _ => (Real.exp_pos _).le)
            ((Real.exp_pos _).le.trans ha_le)
      exact hind S_pr fun p hp => (hfactor_bounds p hp).1
    have hprod_hi :
        oddEulerTotientProd w / oddEulerTotientProd u ≤
          Real.exp ((2001 / 2000 : ℝ) * ∑ p ∈ S_pr, (1 : ℝ) / (p : ℝ)) := by
      rw [hquot_prod, Finset.mul_sum, Real.exp_sum]
      have hind : ∀ T : Finset ℕ,
          (∀ p ∈ T, 0 ≤ (1 - 1 / (p.totient : ℝ))⁻¹ ∧
            (1 - 1 / (p.totient : ℝ))⁻¹ ≤ Real.exp ((2001 / 2000 : ℝ) * ((1 : ℝ) / (p : ℝ)))) →
          (∏ p ∈ T, (1 - 1 / (p.totient : ℝ))⁻¹) ≤
            ∏ p ∈ T, Real.exp ((2001 / 2000 : ℝ) * ((1 : ℝ) / (p : ℝ))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_p := hT a (Finset.mem_insert_self a t)
          have ht_le := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
          exact mul_le_mul ha_p.2 ht_le
            (Finset.prod_nonneg fun p hp => (hT p (Finset.mem_insert_of_mem hp)).1)
            (Real.exp_pos _).le
      exact hind S_pr fun p hp =>
        ⟨((Real.exp_pos _).le.trans (hfactor_bounds p hp).1), (hfactor_bounds p hp).2⟩
    -- Bound `∑_{p ∈ S_pr} 1 / p` via `sum_Ioc_filter_prime_inv_eq_abel` + `log_log_succ_sub_bounds`:
    set A := w - 1
    set B := u - 1
    have hAB : A ≤ B := by omega
    have hA_ge9999 : 9999 ≤ A := by omega
    have hA_pnt : N_pnt ≤ A := by omega
    have hlogA_ge : (10000 : ℝ) ≤ Real.log (A : ℝ) := by
      have hexp_lt : Real.exp 10000 < (A : ℝ) := by
        have h1 : ⌊Real.exp 10000⌋₊ + 1 ≤ A := by omega
        have h1r : ((⌊Real.exp 10000⌋₊ + 1 : ℕ) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr h1
        push_cast at h1r
        exact lt_of_lt_of_le (Nat.lt_floor_add_one _) h1r
      exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr hexp_lt.le
    have hlogB_ge : (10000 : ℝ) ≤ Real.log (B : ℝ) :=
      hlogA_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hAB))
    have hpi_bound : ∀ n : ℕ, A ≤ n →
        (1 - δ_pnt) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n.primeCounting : ℝ) ∧
        (n.primeCounting : ℝ) ≤ (1 + δ_pnt) * ((n : ℝ) / Real.log (n : ℝ)) ∧
        (n.primeCounting : ℝ) / (n : ℝ) ≤ 1 / 5000 := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn_ge : (10000 : ℝ) ≤ Real.log (n : ℝ) :=
        hlogA_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hn))
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlogn_ge
      have hp := hNpnt n (hA_pnt.trans hn)
      rw [Real.dist_eq] at hp
      rcases abs_lt.mp hp with ⟨hlo, hhi⟩
      have h1 : (1 - δ_pnt) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (n.primeCounting : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left (by linarith only [hlo] :
          1 - δ_pnt ≤ (Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ))
          (div_nonneg hn_pos.le hlogn_pos.le)
        have hc : ((n : ℝ) / Real.log (n : ℝ)) *
            ((Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ)) = (n.primeCounting : ℝ) := by
          field_simp [hn_pos.ne', hlogn_pos.ne']
        rw [hc] at hm
        linarith only [hm]
      have h2 : (n.primeCounting : ℝ) ≤ (1 + δ_pnt) * ((n : ℝ) / Real.log (n : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left (by linarith only [hhi] :
          (Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ) ≤ 1 + δ_pnt)
          (div_nonneg hn_pos.le hlogn_pos.le)
        have hc : ((n : ℝ) / Real.log (n : ℝ)) *
            ((Real.log (n : ℝ) / (n : ℝ)) * (n.primeCounting : ℝ)) = (n.primeCounting : ℝ) := by
          field_simp [hn_pos.ne', hlogn_pos.ne']
        rw [hc] at hm
        linarith only [hm]
      have h3 : (n.primeCounting : ℝ) / (n : ℝ) ≤ 1 / 5000 := by
        have hd := div_le_div_of_nonneg_right h2 hn_pos.le
        have hrew : ((1 + δ_pnt) * ((n : ℝ) / Real.log (n : ℝ))) / (n : ℝ) =
            (1 + δ_pnt) / Real.log (n : ℝ) := by field_simp [hn_pos.ne']
        rw [hrew] at hd
        refine hd.trans ?_
        rw [div_le_iff₀ hlogn_pos]
        dsimp [δ_pnt]; linarith only [hlogn_ge]
      exact ⟨h1, h2, h3⟩
    let L₂ : ℕ → ℝ := fun n => Real.log (Real.log (n : ℝ))
    have htel_L2 :
        (∑ n ∈ Finset.Ico A B, (L₂ (n + 1) - L₂ n)) =
          Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      rw [Finset.sum_Ico_sub L₂ hAB]
      dsimp [L₂]
      rw [Real.log_div (lt_of_lt_of_le (by norm_num) hlogB_ge).ne'
        (lt_of_lt_of_le (by norm_num) hlogA_ge).ne']
    have hLR_AB_nn : 0 ≤ Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      refine Real.log_nonneg ((one_le_div (lt_of_lt_of_le (by norm_num) hlogA_ge)).mpr ?_)
      exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hAB)
    have hico_bounds : ∀ n ∈ Finset.Ico A B,
        (1998 / 2000 : ℝ) * (L₂ (n + 1) - L₂ n) ≤
          (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ∧
        (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
          (2001 / 2000 : ℝ) * (L₂ (n + 1) - L₂ n) := by
      intro n hn
      have hAn : A ≤ n := (Finset.mem_Ico.mp hn).1
      have hn3 : 3 ≤ n := by omega
      have hn9999 : (9999 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_ge9999.trans hAn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn9999]
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogn_ge : (10000 : ℝ) ≤ Real.log (n : ℝ) :=
        hlogA_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hAn))
      have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) hlogn_ge
      rcases hpi_bound n hAn with ⟨hpi_lo, hpi_hi, _⟩
      rcases log_log_succ_sub_bounds hn3 with ⟨hL2_lo, hL2_hi⟩
      refine ⟨?_, ?_⟩
      · have hrat_n : (9999 / 10000 : ℝ) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ hn1_pos]
          have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [this]; linarith only [hn9999]
        have h1 : (1998 / 2000 : ℝ) ≤ (1 - δ_pnt) * (9999 / 10000 : ℝ) := by
          dsimp [δ_pnt]; norm_num
        have h2 : (1998 / 2000 : ℝ) * ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) ≤
            (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          have hd := div_le_div_of_nonneg_right hpi_lo (mul_nonneg hn_pos.le hn1_pos.le)
          have hrw : ((1 - δ_pnt) * ((n : ℝ) / Real.log (n : ℝ))) /
              ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
              (1 - δ_pnt) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) *
                ((1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) := by
            field_simp [hn_pos.ne', hn1_pos.ne', hlogn_pos.ne']
          rw [hrw] at hd
          have hm1 : (1998 / 2000 : ℝ) ≤ (1 - δ_pnt) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hrat_n (by dsimp [δ_pnt]; norm_num))
          exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans hd
        exact (mul_le_mul_of_nonneg_left hL2_hi (by norm_num)).trans h2
      · -- Upper bound: compare `1 / (n * log n)` with `1 / ((n + 1) * log(n + 1))`:
        have hlogn1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤
            (10001 / 10000 : ℝ) * Real.log (n : ℝ) := by
          have hadd : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
            push_cast; field_simp [hn_pos.ne']
          rw [hadd, Real.log_mul hn_pos.ne' (by positivity)]
          have hl1 : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
            have := Real.add_one_le_exp (1 / (n : ℝ))
            exact (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith only [this])
          have hinv : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith only [hn9999]) hn_pos.le
          linarith only [hl1, hinv, hlogn_ge]
        have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le hlogn_pos (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
        have hlog_rat : (1 : ℝ) / Real.log (n : ℝ) ≤
            (10001 / 10000 : ℝ) * ((1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) := by
          rw [div_le_iff₀ hlogn_pos]
          have h1 := mul_le_mul_of_nonneg_right hlogn1_le
            (div_nonneg zero_le_one hlogn1_pos.le)
          rw [mul_one_div_cancel hlogn1_pos.ne'] at h1
          linarith only [h1]
        have hd := div_le_div_of_nonneg_right hpi_hi (mul_nonneg hn_pos.le hn1_pos.le)
        have hrw : ((1 + δ_pnt) * ((n : ℝ) / Real.log (n : ℝ))) /
            ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
            ((1 + δ_pnt) / ((n + 1 : ℕ) : ℝ)) * ((1 : ℝ) / Real.log (n : ℝ)) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
        rw [hrw] at hd
        have hm1 := mul_le_mul_of_nonneg_left hlog_rat
          (div_nonneg (by linarith only [hδ_pos] : 0 ≤ 1 + δ_pnt) hn1_pos.le)
        have hconst : (1 + δ_pnt) * (10001 / 10000 : ℝ) ≤ 2001 / 2000 := by
          dsimp [δ_pnt]; norm_num
        calc (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
            ≤ ((1 + δ_pnt) / ((n + 1 : ℕ) : ℝ)) *
                ((10001 / 10000 : ℝ) * ((1 : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))) := hd.trans hm1
          _ = ((1 + δ_pnt) * (10001 / 10000 : ℝ)) *
                ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by ring
          _ ≤ (2001 / 2000 : ℝ) *
                ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hconst (by positivity)
          _ ≤ (2001 / 2000 : ℝ) * (L₂ (n + 1) - L₂ n) :=
              mul_le_mul_of_nonneg_left hL2_lo (by norm_num)
    -- Assemble the `∑_{p ∈ S_pr} 1 / p` sandwich:
    have habel := sum_Ioc_filter_prime_inv_eq_abel (by omega : 1 ≤ A) hAB
    have hpiA_hi : (A.primeCounting : ℝ) / (A : ℝ) ≤ 1 / 5000 := (hpi_bound A le_rfl).2.2
    have hpiB_hi : (B.primeCounting : ℝ) / (B : ℝ) ≤ 1 / 5000 := (hpi_bound B hAB).2.2
    have hpiB_nn : 0 ≤ (B.primeCounting : ℝ) / (B : ℝ) := by positivity
    have hpiA_nn : 0 ≤ (A.primeCounting : ℝ) / (A : ℝ) := by positivity
    have hsum_ico_lo :
        (1998 / 2000 : ℝ) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
          ∑ n ∈ Finset.Ico A B, (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      have hs := Finset.sum_le_sum fun n hn => (hico_bounds n hn).1
      rwa [← Finset.mul_sum, htel_L2] at hs
    have hsum_ico_hi :
        (∑ n ∈ Finset.Ico A B, (n.primeCounting : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) ≤
          (2001 / 2000 : ℝ) * Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      have hs := Finset.sum_le_sum fun n hn => (hico_bounds n hn).2
      rwa [← Finset.mul_sum, htel_L2] at hs
    -- Relate `log (log B / log A)` (`B = u - 1`, `A = w - 1`) to `log (log u / log w)`:
    have hlogu_pos : 0 < Real.log (u : ℝ) :=
      lt_of_lt_of_le (by norm_num)
        (hlogB_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))))
    have hlogw_pos : 0 < Real.log (w : ℝ) :=
      lt_of_lt_of_le (by norm_num)
        (hlogA_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))))
    have hLR_wu_nn : 0 ≤ Real.log (Real.log (u : ℝ) / Real.log (w : ℝ)) := by
      refine Real.log_nonneg ((one_le_div hlogw_pos).mpr ?_)
      exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hu)
    have hshift_bounds :
        Real.log (Real.log (u : ℝ) / Real.log (w : ℝ)) - 1 / 5000 ≤
          Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ∧
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
          Real.log (Real.log (u : ℝ) / Real.log (w : ℝ)) + 1 / 5000 := by
      have hlogB_le_u : Real.log (B : ℝ) ≤ Real.log (u : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega : B ≤ u))
      have hlogA_le_w : Real.log (A : ℝ) ≤ Real.log (w : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega : A ≤ w))
      have hstep_log : ∀ m : ℕ, A ≤ m → Real.log ((m + 1 : ℕ) : ℝ) ≤
          Real.exp (1 / 5000) * Real.log (m : ℝ) := by
        intro m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogm_ge : (10000 : ℝ) ≤ Real.log (m : ℝ) :=
          hlogA_ge.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm))
        have hadd : ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) := by
          push_cast; field_simp [hm_pos.ne']
        rw [hadd, Real.log_mul hm_pos.ne' (by positivity)]
        have hl1 : Real.log (1 + 1 / (m : ℝ)) ≤ 1 := by
          have hinv : 1 / (m : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ m by omega)) hm_pos.le
          have he := Real.add_one_le_exp (1 : ℝ)
          exact (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith only [hinv, he])
        have h1 : Real.log (m : ℝ) + 1 ≤ (1 + 1 / 5000 : ℝ) * Real.log (m : ℝ) := by
          linarith only [hlogm_ge]
        have he2 := Real.add_one_le_exp (1 / 5000 : ℝ)
        have hm2 : (1 + 1 / 5000 : ℝ) * Real.log (m : ℝ) ≤
            Real.exp (1 / 5000) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [he2]) (by linarith only [hlogm_ge])
        linarith only [hl1, h1, hm2]
      have hu_eq : u = B + 1 := by dsimp [B]; omega
      have hw_eq : w = A + 1 := by dsimp [A]; omega
      have hlogu_le : Real.log (u : ℝ) ≤ Real.exp (1 / 5000) * Real.log (B : ℝ) := by
        rw [hu_eq]; exact hstep_log B hAB
      have hlogw_le : Real.log (w : ℝ) ≤ Real.exp (1 / 5000) * Real.log (A : ℝ) := by
        rw [hw_eq]; exact hstep_log A le_rfl
      have hlogA_pos : 0 < Real.log (A : ℝ) := lt_of_lt_of_le (by norm_num) hlogA_ge
      have hlogB_pos : 0 < Real.log (B : ℝ) := lt_of_lt_of_le (by norm_num) hlogB_ge
      refine ⟨?_, ?_⟩
      · have hdiv_lo :
            (Real.exp (1 / 5000))⁻¹ * (Real.log (u : ℝ) / Real.log (w : ℝ)) ≤
              Real.log (B : ℝ) / Real.log (A : ℝ) := by
          rw [le_div_iff₀ hlogA_pos]
          have h1 : (Real.exp (1 / 5000))⁻¹ * Real.log (u : ℝ) ≤ Real.log (B : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left hlogu_le
              (inv_nonneg.mpr (Real.exp_pos (1 / 5000 : ℝ)).le)
            rwa [inv_mul_cancel_left₀ (Real.exp_pos (1 / 5000 : ℝ)).ne'] at hm
          have h2 : Real.log (A : ℝ) / Real.log (w : ℝ) ≤ 1 :=
            div_le_one_of_le₀ hlogA_le_w hlogw_pos.le
          calc (Real.exp (1 / 5000))⁻¹ * (Real.log (u : ℝ) / Real.log (w : ℝ)) * Real.log (A : ℝ)
              = ((Real.exp (1 / 5000))⁻¹ * Real.log (u : ℝ)) *
                  (Real.log (A : ℝ) / Real.log (w : ℝ)) := by ring
            _ ≤ Real.log (B : ℝ) * 1 :=
                mul_le_mul h1 h2 (by positivity) hlogB_pos.le
            _ = Real.log (B : ℝ) := mul_one _
        have hl := Real.log_le_log (by positivity) hdiv_lo
        rw [Real.log_mul (inv_ne_zero (Real.exp_pos _).ne') (div_pos hlogu_pos hlogw_pos).ne',
          Real.log_inv, Real.log_exp] at hl
        linarith only [hl]
      · have hdiv_hi :
            Real.log (B : ℝ) / Real.log (A : ℝ) ≤
              Real.exp (1 / 5000) * (Real.log (u : ℝ) / Real.log (w : ℝ)) := by
          rw [div_le_iff₀ hlogA_pos]
          have h1 : Real.log (B : ℝ) ≤
              (Real.log (u : ℝ) / Real.log (w : ℝ)) * (Real.exp (1 / 5000) * Real.log (A : ℝ)) := by
            have hm := mul_le_mul hlogB_le_u hlogw_le hlogw_pos.le hlogu_pos.le
            have hd := div_le_div_of_nonneg_right hm hlogw_pos.le
            have hrw : (Real.log (B : ℝ) * Real.log (w : ℝ)) / Real.log (w : ℝ) =
                Real.log (B : ℝ) := mul_div_cancel_right₀ _ hlogw_pos.ne'
            rw [hrw] at hd
            refine hd.trans_eq ?_
            ring
          linarith only [h1]
        have hl := Real.log_le_log (div_pos hlogB_pos hlogA_pos) hdiv_hi
        rw [Real.log_mul (Real.exp_pos _).ne' (div_pos hlogu_pos hlogw_pos).ne',
          Real.log_exp] at hl
        linarith only [hl]
    -- Final exponentiation to `(200 / 201) * (log u / log w)^{499/500}` and `(201 / 200) * (log u / log w)^{501/500}`:
    set R_wu : ℝ := Real.log (u : ℝ) / Real.log (w : ℝ)
    have hR_pos : 0 < R_wu := div_pos hlogu_pos hlogw_pos
    refine ⟨?_, ?_⟩
    · have hsum_lo :
          (1 - (1 / 500 : ℝ)) * Real.log R_wu - 2 / 5000 ≤
            ∑ p ∈ S_pr, (1 : ℝ) / (p : ℝ) := by
        dsimp [S_pr]
        rw [habel]
        have h1 : (1 - (1 / 500 : ℝ)) * Real.log R_wu ≤
            (1998 / 2000 : ℝ) * Real.log R_wu :=
          mul_le_mul_of_nonneg_right (by norm_num) hLR_wu_nn
        have h2 := mul_le_mul_of_nonneg_left hshift_bounds.1 (by norm_num : (0 : ℝ) ≤ 1998 / 2000)
        linarith only [hpiB_nn, hpiA_hi, hsum_ico_lo, h1, h2]
      have hexp_lo := (Real.exp_le_exp.mpr hsum_lo).trans hprod_lo
      have hrw : Real.exp ((1 - (1 / 500 : ℝ)) * Real.log R_wu - 2 / 5000) =
          Real.exp (-2 / 5000 : ℝ) * R_wu ^ (1 - (1 / 500 : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.rpow_def_of_pos hR_pos,
          mul_comm (Real.log R_wu)]
        congr 2; norm_num
      rw [hrw] at hexp_lo
      have he_c : (200 / 201 : ℝ) ≤ Real.exp (-2 / 5000 : ℝ) := by
        have h1 := Real.add_one_le_exp (-2 / 5000 : ℝ)
        linarith only [h1]
      exact (mul_le_mul_of_nonneg_right he_c (Real.rpow_nonneg hR_pos.le _)).trans hexp_lo
    · have hsum_hi :
          (2001 / 2000 : ℝ) * (∑ p ∈ S_pr, (1 : ℝ) / (p : ℝ)) ≤
            (1 + (1 / 500 : ℝ)) * Real.log R_wu + 3 / 5000 := by
        dsimp [S_pr]
        rw [habel]
        have h1 : (2001 / 2000 : ℝ) * (2001 / 2000 : ℝ) ≤ 1 + (1 / 500 : ℝ) := by norm_num
        have h2 := mul_le_mul_of_nonneg_left hshift_bounds.2
          (by norm_num : (0 : ℝ) ≤ (2001 / 2000 : ℝ) * (2001 / 2000 : ℝ))
        have h3 := mul_le_mul_of_nonneg_right h1 hLR_wu_nn
        linarith only [hpiB_hi, hpiA_nn, hsum_ico_hi, h2, h3]
      have hexp_hi := hprod_hi.trans (Real.exp_le_exp.mpr hsum_hi)
      have hrw : Real.exp ((1 + (1 / 500 : ℝ)) * Real.log R_wu + 3 / 5000) =
          Real.exp (3 / 5000 : ℝ) * R_wu ^ (1 + (1 / 500 : ℝ)) := by
        rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos hR_pos, mul_comm (Real.log R_wu)]
      rw [hrw] at hexp_hi
      have he_c : Real.exp (3 / 5000 : ℝ) ≤ 201 / 200 := by
        have h1 := Real.add_one_le_exp (-3 / 5000 : ℝ)
        have hp : Real.exp (-3 / 5000 : ℝ) * Real.exp (3 / 5000 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (3 / 5000 : ℝ)).le
        rw [hp] at hm
        linarith only [hm]
      exact hexp_hi.trans (mul_le_mul_of_nonneg_right he_c (Real.rpow_nonneg hR_pos.le _))

/-- Signed real-level pre-sieve error `Δ(b, u, D_r)`:
`S^+(u, D_r) - V(u)` for `b = true`, and `V(u) - S^-(u, D_r)` for `b = false`. -/
noncomputable def rosserPreSieveSignedErrorReal (b : Bool) (u : ℕ) (D_r : ℝ) : ℝ :=
  if b then
    rosserPreSieveTotientSumReal true u D_r - oddEulerTotientProd u
  else
    oddEulerTotientProd u - rosserPreSieveTotientSumReal false u D_r

private lemma rosserPreSieveTotientSumReal_succ (b : Bool) (m : ℕ) (D_r : ℝ) :
    rosserPreSieveTotientSumReal b (m + 1) D_r =
      if 3 ≤ m ∧ Nat.Prime m then
        rosserPreSieveTotientSumReal b m D_r -
          if (b = true → (m : ℝ) ^ (3 : ℕ) ≤ D_r) then
            (1 / (m.totient : ℝ)) * rosserPreSieveTotientSumReal (!b) m (D_r / (m : ℝ))
          else 0
      else
        rosserPreSieveTotientSumReal b m D_r := by
  by_cases hm_cond : 3 ≤ m ∧ Nat.Prime m
  · rw [ite_true_p50 hm_cond]
    rcases hm_cond with ⟨hm3, hm_pr⟩
    rcases (oddPrimesBelow_succ_eq m).1 ⟨hm3, hm_pr⟩ with ⟨hins, hm_not⟩
    unfold rosserPreSieveTotientSumReal
    rw [hins, Finset.powerset_insert]
    have hdisj : Disjoint (oddPrimesBelow m).powerset
        ((oddPrimesBelow m).powerset.image (insert m)) := by
      rw [Finset.disjoint_left]
      intro S hS himg
      rcases Finset.mem_image.mp himg with ⟨T, _, hTS⟩
      exact hm_not ((Finset.mem_powerset.mp hS) (hTS ▸ Finset.mem_insert_self m T))
    rw [Finset.sum_union hdisj, Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
      ext x
      by_cases hxm : x = m
      · subst hxm
        have h1 : x ∉ T₁ := fun h => hm_not ((Finset.mem_powerset.mp hT₁) h)
        have h2 : x ∉ T₂ := fun h => hm_not ((Finset.mem_powerset.mp hT₂) h)
        simp [h1, h2]
      · have hiff : x ∈ insert m T₁ ↔ x ∈ insert m T₂ := by rw [heq]
        simpa [hxm] using hiff)]
    have hterm : ∀ S ∈ (oddPrimesBelow m).powerset,
        (if InRosserSieveReal b D_r (∏ p ∈ insert m S, p) then
          (-1 : ℝ) ^ (insert m S).card / ((∏ p ∈ insert m S, p).totient : ℝ)
        else 0) =
        if (b = true → (m : ℝ) ^ (3 : ℕ) ≤ D_r) then
          -(1 / (m.totient : ℝ)) *
            (if InRosserSieveReal (!b) (D_r / (m : ℝ)) (∏ p ∈ S, p) then
              (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
            else 0)
        else 0 := by
      intro S hS
      have hm_not_S : m ∉ S := fun h => hm_not ((Finset.mem_powerset.mp hS) h)
      have hprod1 : 1 ≤ ∏ p ∈ S, p :=
        Finset.one_le_prod fun q hq =>
          (Finset.mem_filter.mp ((Finset.mem_powerset.mp hS) hq)).2.pos
      have hsm_m : ∀ q : ℕ, Nat.Prime q → q ∣ (∏ p ∈ S, p) → q < m := by
        intro q hq hqd
        rcases Prime.exists_mem_finset_dvd hq.prime hqd with ⟨r, hrS, hqr⟩
        have hr_mem := (Finset.mem_powerset.mp hS) hrS
        rcases Finset.mem_filter.mp hr_mem with ⟨hr_ico, hr_pr⟩
        have hqe : q = r := ((Nat.Prime.dvd_iff_eq hr_pr hq.ne_one).mp hqr).symm
        rw [hqe]; exact (Finset.mem_Ico.mp hr_ico).2
      have hcop_m : Nat.Coprime m (∏ p ∈ S, p) :=
        hm_pr.coprime_iff_not_dvd.mpr fun hmd => Nat.lt_irrefl m (hsm_m m hm_pr hmd)
      rw [Finset.prod_insert hm_not_S, Finset.card_insert_of_notMem hm_not_S,
        inRosserSieveReal_mul_prime_iff b D_r hm_pr hprod1 hsm_m,
        Nat.totient_mul hcop_m, pow_succ (-1 : ℝ) S.card]
      by_cases hstop : (b = true → (m : ℝ) ^ (3 : ℕ) ≤ D_r)
      · by_cases hr : InRosserSieveReal (!b) (D_r / (m : ℝ)) (∏ p ∈ S, p)
        · rw [ite_true_p50 ⟨hstop, hr⟩, ite_true_p50 hstop, ite_true_p50 hr]
          push_cast; ring
        · rw [ite_false_p50 (fun h => hr h.2), ite_true_p50 hstop, ite_false_p50 hr]
          ring
      · rw [ite_false_p50 (fun h => hstop h.1), ite_false_p50 hstop]
    rw [Finset.sum_congr rfl hterm]
    by_cases hstop : (b = true → (m : ℝ) ^ (3 : ℕ) ≤ D_r)
    · have hsimp : ∀ S : Finset ℕ,
          (if (b = true → (m : ℝ) ^ (3 : ℕ) ≤ D_r) then
            -(1 / (m.totient : ℝ)) *
              (if InRosserSieveReal (!b) (D_r / (m : ℝ)) (∏ p ∈ S, p) then
                (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
              else 0)
          else 0) =
          -(1 / (m.totient : ℝ)) *
            (if InRosserSieveReal (!b) (D_r / (m : ℝ)) (∏ p ∈ S, p) then
              (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
            else 0) := fun _ => ite_true_p50 hstop
      simp_rw [hsimp, ← Finset.mul_sum]
      rw [ite_true_p50 hstop]; ring
    · have hsimp : ∀ S : Finset ℕ,
          (if (b = true → (m : ℝ) ^ (3 : ℕ) ≤ D_r) then
            -(1 / (m.totient : ℝ)) *
              (if InRosserSieveReal (!b) (D_r / (m : ℝ)) (∏ p ∈ S, p) then
                (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
              else 0)
          else 0) = 0 := fun _ => ite_false_p50 hstop
      simp_rw [hsimp, Finset.sum_const_zero, ite_false_p50 hstop]; ring
  · rw [ite_false_p50 hm_cond]
    have hsame := (oddPrimesBelow_succ_eq m).2 hm_cond
    unfold rosserPreSieveTotientSumReal
    rw [hsame]

/-- Exact 1-step Buchstab prime-sum identities and nonnegativity for `rosserPreSieveSignedErrorReal`. -/
theorem rosserPreSieveSignedErrorReal_buchstab_identities (u : ℕ) (D_r : ℝ) :
    0 ≤ rosserPreSieveSignedErrorReal false u D_r ∧
    0 ≤ rosserPreSieveSignedErrorReal true u D_r ∧
    rosserPreSieveSignedErrorReal false u D_r =
      (∑ p ∈ oddPrimesBelow u,
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))) ∧
    rosserPreSieveSignedErrorReal true u D_r =
      (∑ p ∈ (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r),
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) +
      (∑ p ∈ (oddPrimesBelow u).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D_r)),
        (1 / (p.totient : ℝ)) * oddEulerTotientProd p) := by
  have hid : ∀ k : ℕ, ∀ D : ℝ,
      0 ≤ rosserPreSieveSignedErrorReal false k D ∧
      0 ≤ rosserPreSieveSignedErrorReal true k D ∧
      rosserPreSieveSignedErrorReal false k D =
        (∑ p ∈ oddPrimesBelow k,
          (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D / (p : ℝ))) ∧
      rosserPreSieveSignedErrorReal true k D =
        (∑ p ∈ (oddPrimesBelow k).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D),
          (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D / (p : ℝ))) +
        (∑ p ∈ (oddPrimesBelow k).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D)),
          (1 / (p.totient : ℝ)) * oddEulerTotientProd p) := by
    intro k
    induction k with
    | zero =>
      intro D
      have hemp : oddPrimesBelow 0 = ∅ := rfl
      have hV0 : oddEulerTotientProd 0 = 1 := by unfold oddEulerTotientProd; rw [hemp]; simp
      have hS0 : ∀ b : Bool, rosserPreSieveTotientSumReal b 0 D = 1 := by
        intro b
        unfold rosserPreSieveTotientSumReal
        rw [hemp, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty,
          Finset.card_empty, ite_true_p50 (InRosserSieveReal.one b D)]
        norm_num
      unfold rosserPreSieveSignedErrorReal
      simp [hemp, hV0, hS0]
    | succ m ih =>
      intro D
      have hV_sub := oddEulerTotientProd_sub_succ m
      have hS_f := rosserPreSieveTotientSumReal_succ false m D
      have hS_t := rosserPreSieveTotientSumReal_succ true m D
      by_cases hm : 3 ≤ m ∧ Nat.Prime m
      · rcases (oddPrimesBelow_succ_eq m).1 hm with ⟨hins, hm_not⟩
        rw [ite_true_p50 hm] at hV_sub hS_f hS_t
        have hstep_f :
            rosserPreSieveSignedErrorReal false (m + 1) D =
              rosserPreSieveSignedErrorReal false m D +
                (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal true m (D / (m : ℝ)) := by
          unfold rosserPreSieveSignedErrorReal
          rw [ite_true_p50 (fun h => Bool.noConfusion h)] at hS_f
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hS_f ⊢
          linarith only [hV_sub, hS_f]
        rcases ih D with ⟨hnn_f, hnn_t, heq_f, heq_t⟩
        rcases ih (D / (m : ℝ)) with ⟨hnn_df, hnn_dt, _, _⟩
        have hf_sum :
            rosserPreSieveSignedErrorReal false (m + 1) D =
              ∑ p ∈ oddPrimesBelow (m + 1),
                (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D / (p : ℝ)) := by
          rw [hins, Finset.sum_insert hm_not, hstep_f, heq_f]; ring
        have hf_nn : 0 ≤ rosserPreSieveSignedErrorReal false (m + 1) D := by
          rw [hstep_f]; exact add_nonneg hnn_f (mul_nonneg (by positivity) hnn_dt)
        by_cases hstop : (m : ℝ) ^ (3 : ℕ) ≤ D
        · have hstep_t :
              rosserPreSieveSignedErrorReal true (m + 1) D =
                rosserPreSieveSignedErrorReal true m D +
                  (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal false m (D / (m : ℝ)) := by
            unfold rosserPreSieveSignedErrorReal
            rw [ite_true_p50 (fun _ => hstop)] at hS_t
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hS_t ⊢
            linarith only [hV_sub, hS_t]
          have hfilt1 : (oddPrimesBelow (m + 1)).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D) =
              insert m ((oddPrimesBelow m).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D)) := by
            rw [hins, Finset.filter_insert, ite_true_p50 hstop]
          have hfilt2 : (oddPrimesBelow (m + 1)).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D)) =
              (oddPrimesBelow m).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D)) := by
            rw [hins, Finset.filter_insert, ite_false_p50 (not_not.mpr hstop)]
          have hm_not1 : m ∉ (oddPrimesBelow m).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D) :=
            fun h => hm_not (Finset.mem_filter.mp h).1
          refine ⟨hf_nn, ?_, hf_sum, ?_⟩
          · rw [hstep_t]; exact add_nonneg hnn_t (mul_nonneg (by positivity) hnn_df)
          · rw [hfilt1, hfilt2, Finset.sum_insert hm_not1, hstep_t, heq_t]; ring
        · have hstep_t :
              rosserPreSieveSignedErrorReal true (m + 1) D =
                rosserPreSieveSignedErrorReal true m D +
                  (1 / (m.totient : ℝ)) * oddEulerTotientProd m := by
            unfold rosserPreSieveSignedErrorReal
            rw [ite_false_p50 (fun h => hstop (h rfl))] at hS_t
            simp only [↓reduceIte] at hS_t ⊢
            linarith only [hV_sub, hS_t]
          have hfilt1 : (oddPrimesBelow (m + 1)).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D) =
              (oddPrimesBelow m).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D) := by
            rw [hins, Finset.filter_insert, ite_false_p50 hstop]
          have hfilt2 : (oddPrimesBelow (m + 1)).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D)) =
              insert m ((oddPrimesBelow m).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D))) := by
            rw [hins, Finset.filter_insert, ite_true_p50 hstop]
          have hm_not2 : m ∉ (oddPrimesBelow m).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D)) :=
            fun h => hm_not (Finset.mem_filter.mp h).1
          refine ⟨hf_nn, ?_, hf_sum, ?_⟩
          · rw [hstep_t]
            exact add_nonneg hnn_t (mul_nonneg (by positivity) (oddEulerTotientProd_pos m).le)
          · rw [hfilt1, hfilt2, Finset.sum_insert hm_not2, hstep_t, heq_t]; ring
      · have hsame := (oddPrimesBelow_succ_eq m).2 hm
        rw [ite_false_p50 hm] at hV_sub hS_f hS_t
        have heqf : rosserPreSieveSignedErrorReal false (m + 1) D =
            rosserPreSieveSignedErrorReal false m D := by
          unfold rosserPreSieveSignedErrorReal
          simp only [Bool.false_eq_true, ↓reduceIte]
          linarith only [hV_sub, hS_f]
        have heqt : rosserPreSieveSignedErrorReal true (m + 1) D =
            rosserPreSieveSignedErrorReal true m D := by
          unfold rosserPreSieveSignedErrorReal
          simp only [↓reduceIte]
          linarith only [hV_sub, hS_t]
        rw [heqf, heqt, hsame]
        exact ih D
  exact hid u D_r

/-! #### Piecewise 1-Step Buchstab Contraction Weights & Elementary MVT Antiderivatives -/

private noncomputable def buchstabWeightFalse (s : ℝ) : ℝ :=
  Real.exp (-s)

private noncomputable def buchstabWeightTrue (s : ℝ) : ℝ :=
  (23 / 20 : ℝ) *
    if s ≤ 3 then Real.exp (-2) / s else (Real.exp 1 / 3) * Real.exp (-s)

private lemma buchstabWeightFalse_pos (s : ℝ) : 0 < buchstabWeightFalse s :=
  Real.exp_pos (-s)

private lemma buchstabWeightTrue_pos {s : ℝ} (hs : 0 < s) : 0 < buchstabWeightTrue s := by
  unfold buchstabWeightTrue
  split_ifs
  · exact mul_pos (by norm_num) (div_pos (Real.exp_pos _) hs)
  · exact mul_pos (by norm_num) (mul_pos (div_pos (Real.exp_pos _) (by norm_num)) (Real.exp_pos _))

private lemma hasDerivAt_rpow_of_pos {x : ℝ} (hx : 0 < x) (p : ℝ) :
    HasDerivAt (fun u : ℝ => u ^ p) (p * x ^ (p - 1)) x := by
  have hev : (fun u : ℝ => u ^ p) =ᶠ[𝓝 x] (fun u : ℝ => Real.exp (p * Real.log u)) := by
    filter_upwards [lt_mem_nhds hx] with u hu
    rw [Real.rpow_def_of_pos hu, mul_comm]
  rw [hev.hasDerivAt_iff]
  have hd_log : HasDerivAt (fun u : ℝ => p * Real.log u) (p * (1 / x)) x :=
    ((hasDerivAt_id' x).log hx.ne').const_mul p
  have hd_exp := hd_log.exp
  convert hd_exp using 1
  have h1 : Real.exp (p * Real.log x) = x ^ p := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  rw [h1]
  have hsplit : x ^ p = x ^ (p - 1) * x ^ (1 : ℝ) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hsplit, Real.rpow_one]
  field_simp [hx.ne']

private lemma hasDerivAt_div_log {x : ℝ} (hx1 : 1 < x) (S : ℝ) :
    HasDerivAt (fun u : ℝ => S / Real.log u) (- S / (x * (Real.log x) ^ 2)) x := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hd := ((hasDerivAt_id' x).log hx_pos.ne').inv hlog_pos.ne'
  have hd2 := hd.const_mul S
  have hfn : (fun u : ℝ => S / Real.log u) = (fun u : ℝ => S * (Real.log u)⁻¹) := by
    funext u; exact div_eq_mul_inv S (Real.log u)
  rw [hfn]
  convert hd2 using 1
  field_simp [hx_pos.ne', hlog_pos.ne']

private noncomputable def buchstabEpsM : ℝ := 1 / 500

private noncomputable def buchstabAntiderivExp (s y_low y : ℝ) : ℝ :=
  (y / s) ^ (1 + buchstabEpsM) * Real.exp (1 - y) +
    ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
      (y_low / s) ^ buchstabEpsM *
      Real.exp (1 - y_low - (1 - buchstabEpsM) * (y - y_low))

private lemma mvt_step_buchstabExp
    {S U_log y_low a b c_m : ℝ}
    (hS_pos : 0 < S) (hU_pos : 0 < U_log)
    (hy_low1 : 1 ≤ y_low) (ha1 : 1 < a) (hab : a < b)
    (hy_b_ge : y_low ≤ S / Real.log b)
    (hc_le : c_m ≤ (U_log / Real.log b) ^ (1 + buchstabEpsM)) :
    let s := S / U_log
    c_m * (Real.exp (1 - S / Real.log b) - Real.exp (1 - S / Real.log a)) ≤
      buchstabAntiderivExp s y_low (S / Real.log b) -
        buchstabAntiderivExp s y_low (S / Real.log a) := by
  intro s
  have hs_pos : 0 < s := div_pos hS_pos hU_pos
  set yfn : ℝ → ℝ := fun x => S / Real.log x
  set H : ℝ → ℝ := fun x => c_m * Real.exp (1 - yfn x) - buchstabAntiderivExp s y_low (yfn x)
  set J_deriv : ℝ → ℝ := fun y =>
    (((1 + buchstabEpsM) / s) * (y / s) ^ buchstabEpsM - (y / s) ^ (1 + buchstabEpsM)) *
        Real.exp (1 - y) -
      ((1 + buchstabEpsM) / s) * (y_low / s) ^ buchstabEpsM *
        Real.exp (1 - y_low - (1 - buchstabEpsM) * (y - y_low))
  have hJ_hasDeriv : ∀ y : ℝ, 0 < y →
      HasDerivAt (buchstabAntiderivExp s y_low) (J_deriv y) y := by
    intro y hy_pos
    unfold buchstabAntiderivExp
    have hys_pos : 0 < y / s := div_pos hy_pos hs_pos
    have hd_ys : HasDerivAt (fun u : ℝ => u / s) (1 / s) y := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' y).mul_const s⁻¹
    have hd_rp : HasDerivAt (fun u : ℝ => (u / s) ^ (1 + buchstabEpsM))
        (((1 + buchstabEpsM) * (y / s) ^ ((1 + buchstabEpsM) - 1)) * (1 / s)) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_rpow_of_pos hys_pos (1 + buchstabEpsM)).comp y hd_ys
    have hd_e1 : HasDerivAt (fun u : ℝ => Real.exp (1 - u)) (Real.exp (1 - y) * (0 - 1)) y :=
      ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).exp
    have hd_term1 := hd_rp.mul hd_e1
    have hd_lin : HasDerivAt
        (fun u : ℝ => 1 - y_low - (1 - buchstabEpsM) * (u - y_low))
        (0 - (1 - buchstabEpsM) * (1 - 0)) y :=
      (hasDerivAt_const y (1 - y_low)).sub
        (((hasDerivAt_id' y).sub (hasDerivAt_const y y_low)).const_mul (1 - buchstabEpsM))
    have hd_term2 := (hd_lin.exp).const_mul
      (((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) * (y_low / s) ^ buchstabEpsM)
    have hd_all := hd_term1.add hd_term2
    convert hd_all using 1
    dsimp [J_deriv]
    have hsub_e : (1 + buchstabEpsM) - 1 = buchstabEpsM := by ring
    rw [hsub_e]
    have h1m_ne : 1 - buchstabEpsM ≠ 0 := by unfold buchstabEpsM; norm_num
    field_simp [hs_pos.ne', h1m_ne]; ring
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt H
        ((c_m * Real.exp (1 - yfn x) + J_deriv (yfn x)) * (S / (x * (Real.log x) ^ 2))) x := by
    intro x hx
    have hx1 : 1 < x := lt_of_lt_of_le ha1 hx.1
    have hy_pos : 0 < yfn x := div_pos hS_pos (Real.log_pos hx1)
    have hd_y : HasDerivAt yfn (- S / (x * (Real.log x) ^ 2)) x := hasDerivAt_div_log hx1 S
    have hd_1 : HasDerivAt (fun u : ℝ => c_m * Real.exp (1 - yfn u))
        (c_m * (Real.exp (1 - yfn x) * (0 - (- S / (x * (Real.log x) ^ 2))))) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub hd_y).exp).const_mul c_m
    have hd_2 : HasDerivAt (fun u : ℝ => buchstabAntiderivExp s y_low (yfn u))
        (J_deriv (yfn x) * (- S / (x * (Real.log x) ^ 2))) x :=
      (hJ_hasDeriv (yfn x) hy_pos).comp x hd_y
    convert hd_1.sub hd_2 using 1
    ring
  have hcont : ContinuousOn H (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope H _ hab hcont
    (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨x₀, hx₀, hslope⟩
  -- Show the derivative at `x₀ ∈ (a, b)` is `≤ 0`:
  have hx₀_1 : 1 < x₀ := lt_trans ha1 hx₀.1
  have hx₀_pos : 0 < x₀ := lt_trans zero_lt_one hx₀_1
  have hlog_x₀_pos : 0 < Real.log x₀ := Real.log_pos hx₀_1
  have hlog_b_pos : 0 < Real.log b := Real.log_pos (lt_trans ha1 hab)
  have hlog_le_b : Real.log x₀ ≤ Real.log b := Real.log_le_log hx₀_pos hx₀.2.le
  set y₀ : ℝ := yfn x₀
  have hy₀_ge_yb : S / Real.log b ≤ y₀ :=
    div_le_div_of_nonneg_left hS_pos.le hlog_x₀_pos hlog_le_b
  have hy₀_ge_low : y_low ≤ y₀ := hy_b_ge.trans hy₀_ge_yb
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hy_low1) hy₀_ge_low
  have hc_le_y₀ : c_m ≤ (y₀ / s) ^ (1 + buchstabEpsM) := by
    have h1 : U_log / Real.log b ≤ U_log / Real.log x₀ :=
      div_le_div_of_nonneg_left hU_pos.le hlog_x₀_pos hlog_le_b
    have h2 : U_log / Real.log x₀ = y₀ / s := by
      dsimp [y₀, yfn, s]
      field_simp [hS_pos.ne', hU_pos.ne', hlog_x₀_pos.ne']
    rw [← h2]
    exact hc_le.trans (Real.rpow_le_rpow (div_nonneg hU_pos.le hlog_b_pos.le) h1
      (by unfold buchstabEpsM; norm_num))
  have hrpow_dom :
      (y₀ / s) ^ buchstabEpsM * Real.exp (1 - y₀) ≤
        (y_low / s) ^ buchstabEpsM *
          Real.exp (1 - y_low - (1 - buchstabEpsM) * (y₀ - y_low)) := by
    have hy_low_pos : 0 < y_low := lt_of_lt_of_le zero_lt_one hy_low1
    have hrat_pos : 0 < y₀ / y_low := div_pos hy₀_pos hy_low_pos
    have hsplit : (y₀ / s) ^ buchstabEpsM =
        (y_low / s) ^ buchstabEpsM * (y₀ / y_low) ^ buchstabEpsM := by
      rw [← Real.mul_rpow (div_nonneg hy_low_pos.le hs_pos.le) hrat_pos.le]
      congr 1; field_simp [hy_low_pos.ne', hs_pos.ne']
    have hrat_rpow : (y₀ / y_low) ^ buchstabEpsM ≤ Real.exp (buchstabEpsM * (y₀ - y_low)) := by
      rw [Real.rpow_def_of_pos hrat_pos, mul_comm (Real.log _)]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by unfold buchstabEpsM; norm_num))
      have hl : Real.log (y₀ / y_low) ≤ y₀ / y_low - 1 := by
        have he := Real.add_one_le_exp (y₀ / y_low - 1)
        exact (Real.log_le_iff_le_exp hrat_pos).mpr (by linarith only [he])
      have hd : y₀ / y_low - 1 ≤ y₀ - y_low := by
        have : y₀ / y_low - 1 = (y₀ - y_low) / y_low := by field_simp [hy_low_pos.ne']
        rw [this]
        exact div_le_self (sub_nonneg.mpr hy₀_ge_low) hy_low1
      exact hl.trans hd
    rw [hsplit]
    calc (y_low / s) ^ buchstabEpsM * (y₀ / y_low) ^ buchstabEpsM * Real.exp (1 - y₀)
        ≤ (y_low / s) ^ buchstabEpsM * Real.exp (buchstabEpsM * (y₀ - y_low)) * Real.exp (1 - y₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrat_rpow
              (Real.rpow_nonneg (div_nonneg hy_low_pos.le hs_pos.le) _))
            (Real.exp_pos _).le
      _ = (y_low / s) ^ buchstabEpsM *
            (Real.exp (buchstabEpsM * (y₀ - y_low)) * Real.exp (1 - y₀)) := by ring
      _ = (y_low / s) ^ buchstabEpsM *
            Real.exp (1 - y_low - (1 - buchstabEpsM) * (y₀ - y_low)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hsum_nonpos : c_m * Real.exp (1 - y₀) + J_deriv y₀ ≤ 0 := by
    dsimp [J_deriv]
    have h1 : c_m * Real.exp (1 - y₀) ≤ (y₀ / s) ^ (1 + buchstabEpsM) * Real.exp (1 - y₀) :=
      mul_le_mul_of_nonneg_right hc_le_y₀ (Real.exp_pos _).le
    have h2 : ((1 + buchstabEpsM) / s) * ((y₀ / s) ^ buchstabEpsM * Real.exp (1 - y₀)) ≤
        ((1 + buchstabEpsM) / s) * ((y_low / s) ^ buchstabEpsM *
          Real.exp (1 - y_low - (1 - buchstabEpsM) * (y₀ - y_low))) :=
      mul_le_mul_of_nonneg_left hrpow_dom (div_nonneg (by unfold buchstabEpsM; norm_num) hs_pos.le)
    linarith only [h1, h2]
  have hderiv_nonpos :
      (c_m * Real.exp (1 - yfn x₀) + J_deriv (yfn x₀)) * (S / (x₀ * (Real.log x₀) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hsum_nonpos
      (div_nonneg hS_pos.le (mul_nonneg hx₀_pos.le (sq_nonneg _)))
  rw [hslope] at hderiv_nonpos
  have hH_le : H b - H a ≤ 0 := by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hm := mul_nonpos_of_nonpos_of_nonneg hderiv_nonpos hba_pos.le
    rwa [div_mul_cancel₀ _ hba_pos.ne'] at hm
  dsimp [H, yfn] at hH_le
  linarith only [hH_le]

private noncomputable def buchstabAntiderivInv (s y : ℝ) : ℝ :=
  (y / s) ^ (1 + buchstabEpsM) * (Real.exp (-2) / (y - 1)) +
    Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM) *
      Real.log (3 / (y - 1))

private lemma mvt_step_buchstabInv
    {S U_log a b c_m : ℝ}
    (hS_pos : 0 < S) (hU_pos : 0 < U_log)
    (hs_ge2 : 2 ≤ S / U_log) (ha1 : 1 < a) (hab : a < b)
    (hy_b_gt1 : 1 < S / Real.log b) (hy_a_le4 : S / Real.log a ≤ 4)
    (hc_le : c_m ≤ (U_log / Real.log b) ^ (1 + buchstabEpsM)) :
    let s := S / U_log
    c_m * (Real.exp (-2) / (S / Real.log b - 1) - Real.exp (-2) / (S / Real.log a - 1)) ≤
      buchstabAntiderivInv s (S / Real.log b) -
        buchstabAntiderivInv s (S / Real.log a) := by
  intro s
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs_ge2
  set yfn : ℝ → ℝ := fun x => S / Real.log x
  set H : ℝ → ℝ := fun x => c_m * (Real.exp (-2) / (yfn x - 1)) - buchstabAntiderivInv s (yfn x)
  set J_deriv : ℝ → ℝ := fun y =>
    ((1 + buchstabEpsM) / s) * (y / s) ^ buchstabEpsM * (Real.exp (-2) / (y - 1)) -
      (y / s) ^ (1 + buchstabEpsM) * (Real.exp (-2) / (y - 1) ^ 2) -
      Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM) * (1 / (y - 1))
  have hJ_hasDeriv : ∀ y : ℝ, 1 < y →
      HasDerivAt (buchstabAntiderivInv s) (J_deriv y) y := by
    intro y hy1
    unfold buchstabAntiderivInv
    have hy_pos : 0 < y := lt_trans zero_lt_one hy1
    have hym1_pos : 0 < y - 1 := sub_pos.mpr hy1
    have hys_pos : 0 < y / s := div_pos hy_pos hs_pos
    have hd_ys : HasDerivAt (fun u : ℝ => u / s) (1 / s) y := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' y).mul_const s⁻¹
    have hd_rp : HasDerivAt (fun u : ℝ => (u / s) ^ (1 + buchstabEpsM))
        (((1 + buchstabEpsM) * (y / s) ^ ((1 + buchstabEpsM) - 1)) * (1 / s)) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_rpow_of_pos hys_pos (1 + buchstabEpsM)).comp y hd_ys
    have hd_ym1 : HasDerivAt (fun u : ℝ => u - 1) (1 - 0) y :=
      (hasDerivAt_id' y).sub (hasDerivAt_const y (1 : ℝ))
    have hd_inv : HasDerivAt (fun u : ℝ => Real.exp (-2) / (u - 1))
        (Real.exp (-2) * (- (1 - 0) / (y - 1) ^ 2)) y := by
      simpa [div_eq_mul_inv] using (hd_ym1.inv hym1_pos.ne').const_mul (Real.exp (-2))
    have hd_term1 := hd_rp.mul hd_inv
    have hd_3div : HasDerivAt (fun u : ℝ => 3 / (u - 1)) (3 * (- (1 - 0) / (y - 1) ^ 2)) y := by
      simpa [div_eq_mul_inv] using (hd_ym1.inv hym1_pos.ne').const_mul (3 : ℝ)
    have hd_log : HasDerivAt (fun u : ℝ => Real.log (3 / (u - 1)))
        ((3 * (- (1 - 0) / (y - 1) ^ 2)) / (3 / (y - 1))) y :=
      hd_3div.log (div_pos (by norm_num) hym1_pos).ne'
    have hd_term2 := hd_log.const_mul
      (Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM))
    convert hd_term1.add hd_term2 using 1
    dsimp [J_deriv]
    have hsub_e : (1 + buchstabEpsM) - 1 = buchstabEpsM := by ring
    rw [hsub_e]
    field_simp [hs_pos.ne', hym1_pos.ne']; ring
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt H
        ((c_m * (Real.exp (-2) / (yfn x - 1) ^ 2) + J_deriv (yfn x)) *
          (S / (x * (Real.log x) ^ 2))) x := by
    intro x hx
    have hx1 : 1 < x := lt_of_lt_of_le ha1 hx.1
    have hlog_x_le_b : Real.log x ≤ Real.log b :=
      Real.log_le_log (lt_trans zero_lt_one hx1) hx.2
    have hy_gt1 : 1 < yfn x :=
      lt_of_lt_of_le hy_b_gt1 (div_le_div_of_nonneg_left hS_pos.le (Real.log_pos hx1) hlog_x_le_b)
    have hym1_pos : 0 < yfn x - 1 := sub_pos.mpr hy_gt1
    have hd_y : HasDerivAt yfn (- S / (x * (Real.log x) ^ 2)) x := hasDerivAt_div_log hx1 S
    have hd_ym1 : HasDerivAt (fun u : ℝ => yfn u - 1) (- S / (x * (Real.log x) ^ 2) - 0) x :=
      hd_y.sub (hasDerivAt_const x (1 : ℝ))
    have hd_1 : HasDerivAt (fun u : ℝ => c_m * (Real.exp (-2) / (yfn u - 1)))
        (c_m * (Real.exp (-2) * (- (- S / (x * (Real.log x) ^ 2) - 0) / (yfn x - 1) ^ 2))) x := by
      simpa [div_eq_mul_inv, mul_assoc] using
        ((hd_ym1.inv hym1_pos.ne').const_mul (Real.exp (-2))).const_mul c_m
    have hd_2 : HasDerivAt (fun u : ℝ => buchstabAntiderivInv s (yfn u))
        (J_deriv (yfn x) * (- S / (x * (Real.log x) ^ 2))) x :=
      (hJ_hasDeriv (yfn x) hy_gt1).comp x hd_y
    convert hd_1.sub hd_2 using 1
    ring
  have hcont : ContinuousOn H (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope H _ hab hcont
    (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨x₀, hx₀, hslope⟩
  have hx₀_1 : 1 < x₀ := lt_trans ha1 hx₀.1
  have hx₀_pos : 0 < x₀ := lt_trans zero_lt_one hx₀_1
  have hlog_x₀_pos : 0 < Real.log x₀ := Real.log_pos hx₀_1
  have hlog_a_pos : 0 < Real.log a := Real.log_pos ha1
  have hlog_b_pos : 0 < Real.log b := Real.log_pos (lt_trans ha1 hab)
  have hlog_le_b : Real.log x₀ ≤ Real.log b := Real.log_le_log hx₀_pos hx₀.2.le
  have hlog_ge_a : Real.log a ≤ Real.log x₀ := Real.log_le_log (lt_trans zero_lt_one ha1) hx₀.1.le
  set y₀ : ℝ := yfn x₀
  have hy₀_gt1 : 1 < y₀ :=
    lt_of_lt_of_le hy_b_gt1 (div_le_div_of_nonneg_left hS_pos.le hlog_x₀_pos hlog_le_b)
  have hy₀_le4 : y₀ ≤ 4 :=
    (div_le_div_of_nonneg_left hS_pos.le hlog_a_pos hlog_ge_a).trans hy_a_le4
  have hc_le_y₀ : c_m ≤ (y₀ / s) ^ (1 + buchstabEpsM) := by
    have h1 : U_log / Real.log b ≤ U_log / Real.log x₀ :=
      div_le_div_of_nonneg_left hU_pos.le hlog_x₀_pos hlog_le_b
    have h2 : U_log / Real.log x₀ = y₀ / s := by
      dsimp [y₀, yfn, s]
      field_simp [hS_pos.ne', hU_pos.ne', hlog_x₀_pos.ne']
    rw [← h2]
    exact hc_le.trans (Real.rpow_le_rpow (div_nonneg hU_pos.le hlog_b_pos.le) h1
      (by unfold buchstabEpsM; norm_num))
  have hys_le2 : (y₀ / s) ^ buchstabEpsM ≤ (2 : ℝ) ^ buchstabEpsM := by
    have h2 : y₀ / s ≤ 2 := by
      rw [div_le_iff₀ hs_pos]; linarith only [hy₀_le4, hs_ge2]
    exact Real.rpow_le_rpow (div_nonneg (lt_trans zero_lt_one hy₀_gt1).le hs_pos.le) h2
      (by unfold buchstabEpsM; norm_num)
  have hym1_pos : 0 < y₀ - 1 := sub_pos.mpr hy₀_gt1
  have hsum_nonpos : c_m * (Real.exp (-2) / (y₀ - 1) ^ 2) + J_deriv y₀ ≤ 0 := by
    dsimp [J_deriv]
    have h1 : c_m * (Real.exp (-2) / (y₀ - 1) ^ 2) ≤
        (y₀ / s) ^ (1 + buchstabEpsM) * (Real.exp (-2) / (y₀ - 1) ^ 2) :=
      mul_le_mul_of_nonneg_right hc_le_y₀ (by positivity)
    have h2 : ((1 + buchstabEpsM) / s) * (y₀ / s) ^ buchstabEpsM * (Real.exp (-2) / (y₀ - 1)) ≤
        Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM) * (1 / (y₀ - 1)) := by
      have hpos_ep : 0 ≤ 1 + buchstabEpsM := by unfold buchstabEpsM; norm_num
      have hm := mul_le_mul_of_nonneg_left hys_le2
        (mul_nonneg (div_nonneg hpos_ep hs_pos.le)
          (div_nonneg (Real.exp_pos (-2)).le hym1_pos.le))
      calc ((1 + buchstabEpsM) / s) * (y₀ / s) ^ buchstabEpsM * (Real.exp (-2) / (y₀ - 1))
          = ((1 + buchstabEpsM) / s * (Real.exp (-2) / (y₀ - 1))) * (y₀ / s) ^ buchstabEpsM := by ring
        _ ≤ ((1 + buchstabEpsM) / s * (Real.exp (-2) / (y₀ - 1))) * (2 : ℝ) ^ buchstabEpsM := hm
        _ = Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM) * (1 / (y₀ - 1)) := by ring
    linarith only [h1, h2]
  have hderiv_nonpos :
      (c_m * (Real.exp (-2) / (yfn x₀ - 1) ^ 2) + J_deriv (yfn x₀)) *
        (S / (x₀ * (Real.log x₀) ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hsum_nonpos
      (div_nonneg hS_pos.le (mul_nonneg hx₀_pos.le (sq_nonneg _)))
  rw [hslope] at hderiv_nonpos
  have hH_le : H b - H a ≤ 0 := by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hm := mul_nonpos_of_nonpos_of_nonneg hderiv_nonpos hba_pos.le
    rwa [div_mul_cancel₀ _ hba_pos.ne'] at hm
  dsimp [H, yfn] at hH_le
  linarith only [hH_le]

/-- **Unconditional Explicit Euler-Product Upper Bound `oddEulerTotientProd u ≤ 2 / log u`**
for all `u ≥ 2`, proved via the smooth-number harmonic product bound
`log u ≤ ∑_{1 ≤ n < u} 1 / n ≤ 2 * ∏_{3 ≤ p < u} (p / (p - 1)) ≤ 2 / oddEulerTotientProd u`. -/
theorem oddEulerTotientProd_le_two_div_log {u : ℕ} (hu2 : 2 ≤ u) :
    oddEulerTotientProd u ≤ 2 / Real.log (u : ℝ) := by
  have hlog_pos : 0 < Real.log (u : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < u by omega))
  -- Step 1: `log u ≤ ∑_{1 ≤ n < u} 1 / n`
  have hlog_le_harm : Real.log (u : ℝ) ≤ ∑ n ∈ Finset.Ico 1 u, (1 : ℝ) / (n : ℝ) := by
    have hclaim : ∀ m : ℕ, 1 ≤ m →
        Real.log (m : ℝ) ≤ ∑ n ∈ Finset.Ico 1 m, (1 : ℝ) / (n : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk]
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hadd : ((k + 1 : ℕ) : ℝ) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
          push_cast; field_simp [hk_pos.ne']
        rw [hadd, Real.log_mul hk_pos.ne' (by positivity)]
        have hl : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
          have he := Real.add_one_le_exp (1 / (k : ℝ))
          exact (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith only [he])
        linarith only [ih, hl]
    exact hclaim u (by omega)
  -- Step 2: Geometric finite sum `∑_{e < u} r^e ≤ 1 / (1 - r)` for `0 ≤ r < 1`:
  have hgeom_le : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      (∑ e ∈ Finset.range u, r ^ e) ≤ 1 / (1 - r) := by
    intro r hr0 hr1
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
    rw [le_div_iff₀ h1mr_pos]
    have htel : ∀ m : ℕ, (∑ e ∈ Finset.range m, r ^ e) * (1 - r) = 1 - r ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih]; ring
    rw [htel u]
    have : 0 ≤ r ^ u := pow_nonneg hr0 u
    linarith only [this]
  -- Step 3: Smooth-number harmonic induction up to `k`:
  let smoothSet (k : ℕ) : Finset ℕ :=
    (Finset.Ico 1 u).filter (fun n => ∀ q : ℕ, Nat.Prime q → q ∣ n → q = 2 ∨ q < k)
  have hsmooth_ind : ∀ k : ℕ, 3 ≤ k →
      (∑ n ∈ smoothSet k, (1 : ℝ) / (n : ℝ)) ≤
        2 * ∏ p ∈ oddPrimesBelow k, ((p : ℝ) / ((p : ℝ) - 1)) := by
    intro k hk3
    induction k, hk3 using Nat.le_induction with
    | base =>
      have hemp : oddPrimesBelow 3 = ∅ := rfl
      rw [hemp, Finset.prod_empty, mul_one]
      -- Every `n ∈ smoothSet 3` is a power of `2` (`2^e` with `e ∈ range u`):
      have hpow2 : ∀ n : ℕ, 1 ≤ n →
          (∀ q : ℕ, Nat.Prime q → q ∣ n → q = 2 ∨ q < 3) →
          ∃ e : ℕ, n = 2 ^ e := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih_n =>
          intro hn1 hpr_n
          rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
          · exact ⟨0, rfl⟩
          · have hmin_pr : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
            have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
            have hmin_eq2 : n.minFac = 2 := by
              rcases hpr_n n.minFac hmin_pr hmin_dvd with h2 | hlt3
              · exact h2
              · have := hmin_pr.two_le; omega
            rw [hmin_eq2] at hmin_dvd
            have hmul2 : 2 * (n / 2) = n := Nat.mul_div_cancel' hmin_dvd
            have hdiv_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
            have hdiv_pos : 1 ≤ n / 2 := by omega
            rcases ih_n (n / 2) hdiv_lt hdiv_pos
              (fun q hq hqd => hpr_n q hq (dvd_trans hqd ⟨2, by rw [mul_comm, hmul2]⟩)) with
              ⟨e', he'⟩
            exact ⟨e' + 1, by rw [← hmul2, he', pow_succ']⟩
      have hsub_img : smoothSet 3 ⊆ (Finset.range u).image (fun e => 2 ^ e) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hico, hpr_n⟩
        rcases Finset.mem_Ico.mp hico with ⟨hn1, hnu⟩
        rcases hpow2 n hn1 hpr_n with ⟨e, rfl⟩
        refine Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr ?_, rfl⟩
        have he_lt : e < 2 ^ e := Nat.lt_two_pow_self
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ => by positivity).trans ?_
      rw [Finset.sum_image (fun e₁ _ e₂ _ h =>
        Nat.pow_right_injective (by norm_num : 1 < 2) h)]
      have hrew : (∑ e ∈ Finset.range u, (1 : ℝ) / ((2 ^ e : ℕ) : ℝ)) =
          ∑ e ∈ Finset.range u, ((1 / 2 : ℝ)) ^ e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        push_cast; rw [one_div_pow]
      rw [hrew]
      exact (hgeom_le (by norm_num) (by norm_num)).trans_eq (by norm_num)
    | succ m hm3 ih =>
      by_cases hm_pr : Nat.Prime m
      · rcases (oddPrimesBelow_succ_eq m).1 ⟨hm3, hm_pr⟩ with ⟨hins, hm_not⟩
        rw [hins, Finset.prod_insert hm_not]
        -- Extract maximal power of `m` from every `n ∈ smoothSet (m + 1)`:
        have hdecomp : ∀ n : ℕ, 1 ≤ n → n < u →
            (∀ q : ℕ, Nat.Prime q → q ∣ n → q = 2 ∨ q < m + 1) →
            ∃ p ∈ (Finset.range u) ×ˢ (smoothSet m), n = m ^ p.1 * p.2 := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ih_n =>
            intro hn1 hnu hpr_n
            by_cases hmd : m ∣ n
            · have hmul_m : m * (n / m) = n := Nat.mul_div_cancel' hmd
              have hdiv_lt : n / m < n := Nat.div_lt_self (by omega) hm_pr.one_lt
              have hdiv_pos : 1 ≤ n / m := by
                have : 0 < m * (n / m) := by rw [hmul_m]; omega
                exact Nat.pos_of_mul_pos_left this
              rcases ih_n (n / m) hdiv_lt hdiv_pos (lt_trans hdiv_lt hnu)
                (fun q hq hqd => hpr_n q hq (dvd_trans hqd ⟨m, by rw [mul_comm, hmul_m]⟩)) with
                ⟨⟨e', r⟩, hmem, heq_div⟩
              rcases Finset.mem_product.mp hmem with ⟨_, hr_sm⟩
              have hr1 : 1 ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr_sm).1).1
              have hn_eq : n = m ^ (e' + 1) * r := by
                rw [← hmul_m, heq_div, pow_succ']; ring
              have he1_lt_u : e' + 1 < u := by
                have hpow_le : m ^ (e' + 1) ≤ n := by
                  rw [hn_eq]; exact Nat.le_mul_of_pos_right _ hr1
                have he_lt_pow_all : ∀ e : ℕ, e + 1 < m ^ (e + 1) := by
                  intro e
                  induction e with
                  | zero => simp; omega
                  | succ d ih_d =>
                    rw [pow_succ']
                    have h1 : 1 ≤ m ^ (d + 1) := Nat.one_le_pow _ m (by omega)
                    nlinarith [ih_d, hm3, h1]
                have he_lt_pow : e' + 1 < m ^ (e' + 1) := he_lt_pow_all e'
                omega
              exact ⟨(e' + 1, r),
                Finset.mem_product.mpr ⟨Finset.mem_range.mpr he1_lt_u, hr_sm⟩, hn_eq⟩
            · refine ⟨(0, n), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
                by simp⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn1, hnu⟩, ?_⟩
              intro q hq hqd
              rcases hpr_n q hq hqd with h2 | hlt
              · exact Or.inl h2
              · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
                · exact absurd hqd hmd
                · exact Or.inr hlt'
        have hsub_prod :
            smoothSet (m + 1) ⊆
              ((Finset.range u) ×ˢ (smoothSet m)).image (fun p => m ^ p.1 * p.2) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hico, hpr_n⟩
          rcases Finset.mem_Ico.mp hico with ⟨hn1, hnu⟩
          rcases hdecomp n hn1 hnu hpr_n with ⟨p, hp_mem, rfl⟩
          exact Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩
        -- Note `sum_image_le_of_nonneg` avoids needing injectivity (though it is injective too!):
        have himg_le : ∀ {α β : Type} [DecidableEq β] (T : Finset α) (g : α → β) (w : β → ℝ),
            (∀ b, 0 ≤ w b) → (∑ b ∈ T.image g, w b) ≤ ∑ a ∈ T, w (g a) := by
          intro α β _ T g w hw
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih_t =>
            rw [Finset.image_insert, Finset.sum_insert ha]
            by_cases hmem : g a ∈ t.image g
            · rw [Finset.insert_eq_of_mem hmem]
              exact ih_t.trans (le_add_of_nonneg_left (hw (g a)))
            · rw [Finset.sum_insert hmem]
              exact add_le_add le_rfl ih_t
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_prod
          fun _ _ _ => by positivity).trans ?_
        refine (himg_le (α := ℕ × ℕ) (β := ℕ)
          ((Finset.range u) ×ˢ (smoothSet m)) (fun p => m ^ p.1 * p.2)
          (fun i => (1 : ℝ) / (i : ℝ))
          (fun i => div_nonneg zero_le_one (Nat.cast_nonneg i))).trans ?_
        rw [Finset.sum_product]
        have hprod_sum :
            (∑ e ∈ Finset.range u, ∑ r ∈ smoothSet m, (1 : ℝ) / ((m ^ e * r : ℕ) : ℝ)) =
              (∑ e ∈ Finset.range u, ((1 / (m : ℝ))) ^ e) *
                (∑ r ∈ smoothSet m, (1 : ℝ) / (r : ℝ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          push_cast; rw [one_div_pow]; ring
        rw [hprod_sum]
        have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge3]
        have hg_m : (∑ e ∈ Finset.range u, ((1 / (m : ℝ))) ^ e) ≤ (m : ℝ) / ((m : ℝ) - 1) := by
          refine (hgeom_le (by positivity)
            (div_lt_one hm_pos |>.mpr (by linarith only [hm_ge3]))).trans_eq ?_
          have : (m : ℝ) - 1 ≠ 0 := by linarith only [hm_ge3]
          field_simp [hm_pos.ne', this]
        have hm_step := mul_le_mul hg_m ih
          (Finset.sum_nonneg fun _ _ => by positivity)
          (div_nonneg hm_pos.le (by linarith only [hm_ge3]))
        linarith only [hm_step]
      · have hsame_pr := (oddPrimesBelow_succ_eq m).2 (fun h => hm_pr h.2)
        have hsame_sm : smoothSet (m + 1) = smoothSet m := by
          ext n
          dsimp [smoothSet]
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ⟨fun h q hq hqd => ?_, fun h q hq hqd => ?_⟩
          · rcases h q hq hqd with h2 | hlt
            · exact Or.inl h2
            · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
              · exact absurd hq hm_pr
              · exact Or.inr hlt'
          · rcases h q hq hqd with h2 | hlt
            · exact Or.inl h2
            · exact Or.inr (Nat.lt_succ_of_lt hlt)
        rw [hsame_sm, hsame_pr]
        exact ih
  -- Step 4: Specialize at `k = max u 3` (where `smoothSet k = Finset.Ico 1 u`):
  set K_u : ℕ := max u 3
  have hKu_3 : 3 ≤ K_u := le_max_right u 3
  have hKu_ge_u : u ≤ K_u := le_max_left u 3
  have hsmooth_eq : smoothSet K_u = Finset.Ico 1 u := by
    ext n
    dsimp [smoothSet]
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hico q _ hqd
    rcases Finset.mem_Ico.mp hico with ⟨hn1, hnu⟩
    have hq_le_n : q ≤ n := Nat.le_of_dvd hn1 hqd
    exact Or.inr (lt_of_le_of_lt hq_le_n (lt_of_lt_of_le hnu hKu_ge_u))
  have hharm_hi := hsmooth_ind K_u hKu_3
  rw [hsmooth_eq] at hharm_hi
  -- Combine `oddEulerTotientProd K_u * ∏_{p ∈ oddPrimesBelow K_u} (p / (p - 1)) ≤ 1`:
  have hprod_le1 :
      oddEulerTotientProd K_u * (∏ p ∈ oddPrimesBelow K_u, ((p : ℝ) / ((p : ℝ) - 1))) ≤ 1 := by
    unfold oddEulerTotientProd
    rw [← Finset.prod_mul_distrib]
    have hind : ∀ T : Finset ℕ,
        (∀ p ∈ T, 0 ≤ (1 - 1 / (p.totient : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) ∧
          (1 - 1 / (p.totient : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) ≤ 1) →
        (∏ p ∈ T, (1 - 1 / (p.totient : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1))) ≤ 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih_t =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha_p := hT a (Finset.mem_insert_self a t)
        have ht_le := ih_t (fun p hp => hT p (Finset.mem_insert_of_mem hp))
        have ht_nn : 0 ≤ ∏ p ∈ t, (1 - 1 / (p.totient : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) :=
          Finset.prod_nonneg fun p hp => (hT p (Finset.mem_insert_of_mem hp)).1
        calc ((1 - 1 / (a.totient : ℝ)) * ((a : ℝ) / ((a : ℝ) - 1))) *
                (∏ p ∈ t, (1 - 1 / (p.totient : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)))
            ≤ 1 * 1 := mul_le_mul ha_p.2 ht_le ht_nn zero_le_one
          _ = 1 := one_mul 1
    refine hind (oddPrimesBelow K_u) fun p hp => ?_
    unfold oddPrimesBelow at hp
    rcases Finset.mem_filter.mp hp with ⟨hico, hp_pr⟩
    have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hico).1
    have hp3_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpm1_pos : 0 < (p : ℝ) - 1 := by linarith only [hp3_r]
    rw [Nat.totient_prime hp_pr, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hsub1 : (1 - 1 / ((p : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) =
        (((p : ℝ) - 2) * (p : ℝ)) / (((p : ℝ) - 1) ^ 2) := by
      field_simp [hpm1_pos.ne']; ring
    rw [hsub1]
    refine ⟨div_nonneg (mul_nonneg (by linarith only [hp3_r]) (by linarith only [hp3_r]))
      (sq_nonneg _), ?_⟩
    rw [div_le_one (sq_pos_of_pos hpm1_pos)]
    linarith [sq_nonneg (1 : ℝ)]
  -- Note `u ≤ 3` vs `3 ≤ u`:
  rcases le_or_gt u 3 with hu_le3 | hu_gt3
  · have hemp : oddPrimesBelow u = ∅ := by
      ext p; unfold oddPrimesBelow
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    have hVu : oddEulerTotientProd u = 1 := by
      unfold oddEulerTotientProd; rw [hemp, Finset.prod_empty]
    rw [hVu, le_div_iff₀ hlog_pos, one_mul]
    have hu_le3_r : (u : ℝ) ≤ 3 := by exact_mod_cast hu_le3
    have hl : Real.log (u : ℝ) ≤ Real.log 3 :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) hu_le3_r
    have hl3 : Real.log 3 ≤ 2 := by
      have he := Real.add_one_le_exp (2 : ℝ)
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith only [he])
    linarith only [hl, hl3]
  · have hKu_eq : K_u = u := max_eq_left (by omega)
    rw [hKu_eq] at hharm_hi hprod_le1
    rw [le_div_iff₀ hlog_pos]
    have hm := mul_le_mul_of_nonneg_left (hlog_le_harm.trans hharm_hi)
      (oddEulerTotientProd_pos u).le
    have hrw : oddEulerTotientProd u *
        (2 * ∏ p ∈ oddPrimesBelow u, ((p : ℝ) / ((p : ℝ) - 1))) =
        2 * (oddEulerTotientProd u * ∏ p ∈ oddPrimesBelow u, ((p : ℝ) / ((p : ℝ) - 1))) := by ring
    rw [hrw, mul_comm (oddEulerTotientProd u) (Real.log (u : ℝ))] at hm
    linarith only [hm, hprod_le1]

/-- Continuous piecewise antiderivative matching `buchstabWeightTrue (y - 1)` across the `y = 4`
(`s' = y - 1 = 3`) breakpoint when `2 ≤ s < 4`, and coinciding with the pure exponential branch
when `s ≥ 4`. -/
private noncomputable def buchstabAntiderivTrue (s y : ℝ) : ℝ :=
  (23 / 20 : ℝ) *
    if 4 ≤ s then
      (Real.exp 1 / 3) * buchstabAntiderivExp s s y
    else if y ≤ 4 then
      buchstabAntiderivInv s y +
        ((Real.exp 1 / 3) * buchstabAntiderivExp s 4 4 -
          (4 / s) ^ (1 + buchstabEpsM) * (Real.exp (-2) / 3))
    else
      (Real.exp 1 / 3) * buchstabAntiderivExp s 4 y

private lemma buchstabWeightTrue_eq_exp_of_ge_three {u : ℝ} (hu : 3 ≤ u) :
    buchstabWeightTrue u = (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (-u)) := by
  unfold buchstabWeightTrue
  by_cases heq : u = 3
  · rw [heq, ite_true_p50 le_rfl]
    have h1 : Real.exp 1 * Real.exp (-(3 : ℝ)) = Real.exp (-2) := by
      rw [← Real.exp_add]; norm_num
    calc (23 / 20 : ℝ) * (Real.exp (-2) / 3)
        = (23 / 20 : ℝ) * ((Real.exp 1 * Real.exp (-(3 : ℝ))) / 3) := by rw [← h1]
      _ = (23 / 20 : ℝ) * (Real.exp 1 / 3 * Real.exp (-(3 : ℝ))) := by ring
  · rw [ite_false_p50 (not_le.mpr (lt_of_le_of_ne hu (Ne.symm heq)))]

private lemma mvt_step_buchstabTrue
    {S U_log a b c_m : ℝ}
    (hS_pos : 0 < S) (hU_pos : 0 < U_log)
    (hs_ge2 : 2 ≤ S / U_log) (ha1 : 1 < a) (hab : a < b)
    (hy_b_ge_s : S / U_log ≤ S / Real.log b)
    (hc_le : c_m ≤ (U_log / Real.log b) ^ (1 + buchstabEpsM)) :
    let s := S / U_log
    c_m * (buchstabWeightTrue (S / Real.log b - 1) - buchstabWeightTrue (S / Real.log a - 1)) ≤
      buchstabAntiderivTrue s (S / Real.log b) -
        buchstabAntiderivTrue s (S / Real.log a) := by
  intro s
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs_ge2
  have hlog_a_pos : 0 < Real.log a := Real.log_pos ha1
  have hlog_b_pos : 0 < Real.log b := Real.log_pos (lt_trans ha1 hab)
  have hya_gt_yb : S / Real.log b < S / Real.log a :=
    div_lt_div_of_pos_left hS_pos hlog_a_pos (Real.log_lt_log (lt_trans zero_lt_one ha1) hab)
  have hyb_gt1 : 1 < S / Real.log b := lt_of_lt_of_le (by linarith only [hs_ge2]) hy_b_ge_s
  by_cases hs4 : 4 ≤ s
  · -- Pure exponential branch (`y ≥ s ≥ 4` everywhere on `[a, b]`):
    have hyb_ge4 : 4 ≤ S / Real.log b := hs4.trans hy_b_ge_s
    have hya_ge4 : 4 ≤ S / Real.log a := hyb_ge4.trans hya_gt_yb.le
    have hwb : buchstabWeightTrue (S / Real.log b - 1) =
        (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (1 - S / Real.log b)) := by
      rw [buchstabWeightTrue_eq_exp_of_ge_three (by linarith only [hyb_ge4])]
      congr 2; congr 1; ring
    have hwa : buchstabWeightTrue (S / Real.log a - 1) =
        (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (1 - S / Real.log a)) := by
      rw [buchstabWeightTrue_eq_exp_of_ge_three (by linarith only [hya_ge4])]
      congr 2; congr 1; ring
    have hJb : buchstabAntiderivTrue s (S / Real.log b) =
        (23 / 20 : ℝ) * ((Real.exp 1 / 3) * buchstabAntiderivExp s s (S / Real.log b)) := by
      unfold buchstabAntiderivTrue; rw [ite_true_p50 hs4]
    have hJa : buchstabAntiderivTrue s (S / Real.log a) =
        (23 / 20 : ℝ) * ((Real.exp 1 / 3) * buchstabAntiderivExp s s (S / Real.log a)) := by
      unfold buchstabAntiderivTrue; rw [ite_true_p50 hs4]
    rw [hwb, hwa, hJb, hJa]
    have hm := mvt_step_buchstabExp hS_pos hU_pos (by linarith only [hs4] : 1 ≤ s) ha1 hab
      hy_b_ge_s hc_le
    have hfac : 0 ≤ (23 / 20 : ℝ) * (Real.exp 1 / 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hm hfac
    linarith only [hmul]
  · -- `2 ≤ s < 4`: check whether `[S / log b, S / log a]` lies below `4`, above `4`, or crosses `4`:
    by_cases hya_le4 : S / Real.log a ≤ 4
    · -- Both endpoints `≤ 4`: pure reciprocal branch!
      have hyb_le4 : S / Real.log b ≤ 4 := hya_gt_yb.le.trans hya_le4
      have hwb : buchstabWeightTrue (S / Real.log b - 1) =
          (23 / 20 : ℝ) * (Real.exp (-2) / (S / Real.log b - 1)) := by
        unfold buchstabWeightTrue; rw [ite_true_p50 (by linarith only [hyb_le4])]
      have hwa : buchstabWeightTrue (S / Real.log a - 1) =
          (23 / 20 : ℝ) * (Real.exp (-2) / (S / Real.log a - 1)) := by
        unfold buchstabWeightTrue; rw [ite_true_p50 (by linarith only [hya_le4])]
      have hJ_diff :
          buchstabAntiderivTrue s (S / Real.log b) - buchstabAntiderivTrue s (S / Real.log a) =
            (23 / 20 : ℝ) * (buchstabAntiderivInv s (S / Real.log b) -
              buchstabAntiderivInv s (S / Real.log a)) := by
        unfold buchstabAntiderivTrue
        rw [ite_false_p50 hs4, ite_false_p50 hs4, ite_true_p50 hyb_le4, ite_true_p50 hya_le4]
        ring
      rw [hwb, hwa, hJ_diff]
      have hm := mul_le_mul_of_nonneg_left
        (mvt_step_buchstabInv hS_pos hU_pos hs_ge2 ha1 hab hyb_gt1 hya_le4 hc_le)
        (by norm_num : (0 : ℝ) ≤ 23 / 20)
      linarith only [hm]
    · by_cases hyb_ge4 : 4 ≤ S / Real.log b
      · -- Both endpoints `≥ 4` (`S / log a > S / log b ≥ 4`):
        have hya_gt4 : 4 < S / Real.log a := lt_of_le_of_lt hyb_ge4 hya_gt_yb
        have hwb : buchstabWeightTrue (S / Real.log b - 1) =
            (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (1 - S / Real.log b)) := by
          rw [buchstabWeightTrue_eq_exp_of_ge_three (by linarith only [hyb_ge4])]
          congr 2; congr 1; ring
        have hwa : buchstabWeightTrue (S / Real.log a - 1) =
            (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (1 - S / Real.log a)) := by
          rw [buchstabWeightTrue_eq_exp_of_ge_three (by linarith only [hya_gt4])]
          congr 2; congr 1; ring
        -- Continuity at `y = 4` ensures `buchstabAntiderivTrue s (S / log b)` matches the `y > 4` formula even if `S / log b = 4`!
        have hJb : buchstabAntiderivTrue s (S / Real.log b) =
            (23 / 20 : ℝ) * ((Real.exp 1 / 3) * buchstabAntiderivExp s 4 (S / Real.log b)) := by
          unfold buchstabAntiderivTrue
          rw [ite_false_p50 hs4]
          by_cases hle4 : S / Real.log b ≤ 4
          · have heq4 : S / Real.log b = 4 := le_antisymm hle4 hyb_ge4
            rw [heq4, ite_true_p50 le_rfl]
            unfold buchstabAntiderivInv
            have : (3 : ℝ) / (4 - 1) = 1 := by norm_num
            rw [this, Real.log_one, mul_zero, add_zero]
            ring
          · rw [ite_false_p50 hle4]
        have hJa : buchstabAntiderivTrue s (S / Real.log a) =
            (23 / 20 : ℝ) * ((Real.exp 1 / 3) * buchstabAntiderivExp s 4 (S / Real.log a)) := by
          unfold buchstabAntiderivTrue
          rw [ite_false_p50 hs4, ite_false_p50 (not_le.mpr hya_gt4)]
        rw [hwb, hwa, hJb, hJa]
        have hm := mvt_step_buchstabExp hS_pos hU_pos (by norm_num : (1 : ℝ) ≤ 4) ha1 hab
          hyb_ge4 hc_le
        have hfac : 0 ≤ (23 / 20 : ℝ) * (Real.exp 1 / 3) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hm hfac
        linarith only [hmul]
      · -- Crossing case `S / log b < 4 < S / log a`: split `[a, b]` at `x_* = exp (S / 4) ∈ (a, b)`!
        have hyb_lt4 : S / Real.log b < 4 := not_le.mp hyb_ge4
        have hya_gt4 : 4 < S / Real.log a := not_le.mp hya_le4
        set x_star : ℝ := Real.exp (S / 4)
        have hlog_star : Real.log x_star = S / 4 := Real.log_exp (S / 4)
        have hy_star : S / Real.log x_star = 4 := by
          rw [hlog_star]; field_simp [hS_pos.ne']
        have ha_lt_star : a < x_star := by
          have h1 : Real.log a < S / 4 := by
            have := (lt_div_iff₀ hlog_a_pos).mp hya_gt4
            linarith only [this]
          rw [← Real.exp_log (lt_trans zero_lt_one ha1)]
          exact Real.exp_lt_exp.mpr h1
        have hstar_lt_b : x_star < b := by
          have h1 : S / 4 < Real.log b := by
            have := (div_lt_iff₀ hlog_b_pos).mp hyb_lt4
            linarith only [this]
          rw [← Real.exp_log (lt_trans zero_lt_one (lt_trans ha1 hab))]
          exact Real.exp_lt_exp.mpr h1
        have hc_le_star : c_m ≤ (U_log / Real.log x_star) ^ (1 + buchstabEpsM) := by
          have h1 : U_log / Real.log b ≤ U_log / Real.log x_star :=
            div_le_div_of_nonneg_left hU_pos.le
              (by rw [hlog_star]; positivity)
              (Real.log_le_log (Real.exp_pos _) hstar_lt_b.le)
          exact hc_le.trans (Real.rpow_le_rpow (div_nonneg hU_pos.le hlog_b_pos.le) h1
            (by unfold buchstabEpsM; norm_num))
        -- Apply exponential step on `[a, x_star]` and reciprocal step on `[x_star, b]`:
        have hstep1 := mvt_step_buchstabExp hS_pos hU_pos (by norm_num : (1 : ℝ) ≤ 4)
          ha1 ha_lt_star (by rw [hy_star]) hc_le_star
        have hstep2 := mvt_step_buchstabInv hS_pos hU_pos hs_ge2
          (lt_trans ha1 ha_lt_star) hstar_lt_b hyb_gt1 (by rw [hy_star]) hc_le
        dsimp only [] at hstep1 hstep2
        rw [hy_star] at hstep1 hstep2
        have hwb : buchstabWeightTrue (S / Real.log b - 1) =
            (23 / 20 : ℝ) * (Real.exp (-2) / (S / Real.log b - 1)) := by
          unfold buchstabWeightTrue; rw [ite_true_p50 (by linarith only [hyb_lt4])]
        have hwa : buchstabWeightTrue (S / Real.log a - 1) =
            (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (1 - S / Real.log a)) := by
          rw [buchstabWeightTrue_eq_exp_of_ge_three (by linarith only [hya_gt4])]
          congr 2; congr 1; ring
        have he_match : (Real.exp 1 / 3) * Real.exp (1 - 4) = Real.exp (-2) / (4 - 1) := by
          have h1 : Real.exp 1 * Real.exp (-3) = Real.exp (-2) := by
            rw [← Real.exp_add]; norm_num
          have h14 : (1 : ℝ) - 4 = -3 := by norm_num
          rw [h14]
          calc (Real.exp 1 / 3) * Real.exp (-3)
              = (Real.exp 1 * Real.exp (-3)) / (4 - 1) := by ring
            _ = Real.exp (-2) / (4 - 1) := by rw [h1]
        have hJb : buchstabAntiderivTrue s (S / Real.log b) =
            (23 / 20 : ℝ) * (buchstabAntiderivInv s (S / Real.log b) +
              ((Real.exp 1 / 3) * buchstabAntiderivExp s 4 4 -
                (4 / s) ^ (1 + buchstabEpsM) * (Real.exp (-2) / 3))) := by
          unfold buchstabAntiderivTrue
          rw [ite_false_p50 hs4, ite_true_p50 hyb_lt4.le]
        have hJa : buchstabAntiderivTrue s (S / Real.log a) =
            (23 / 20 : ℝ) * ((Real.exp 1 / 3) * buchstabAntiderivExp s 4 (S / Real.log a)) := by
          unfold buchstabAntiderivTrue
          rw [ite_false_p50 hs4, ite_false_p50 (not_le.mpr hya_gt4)]
        have hJ_inv4 : buchstabAntiderivInv s 4 =
            (4 / s) ^ (1 + buchstabEpsM) * (Real.exp (-2) / 3) := by
          unfold buchstabAntiderivInv
          have h33 : (3 : ℝ) / (4 - 1) = 1 := by norm_num
          have h41 : (4 : ℝ) - 1 = 3 := by norm_num
          rw [h33, h41, Real.log_one, mul_zero, add_zero]
        rw [hwb, hwa, hJb, hJa]
        change c_m * (Real.exp (-2) / (S / Real.log b - 1) - Real.exp (-2) / (4 - 1)) ≤
          buchstabAntiderivInv s (S / Real.log b) - buchstabAntiderivInv s 4 at hstep2
        rw [hJ_inv4] at hstep2
        have hm1 := mul_le_mul_of_nonneg_left hstep1
          (by positivity : 0 ≤ (23 / 20 : ℝ) * (Real.exp 1 / 3))
        have hm2 := mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 23 / 20)
        have hlhs : c_m * ((23 / 20 : ℝ) * (Real.exp (-2) / (S / Real.log b - 1)) -
              (23 / 20 : ℝ) * (Real.exp 1 / 3 * Real.exp (1 - S / Real.log a))) =
            (23 / 20 : ℝ) * (c_m * (Real.exp (-2) / (S / Real.log b - 1) - Real.exp (-2) / (4 - 1))) +
              (23 / 20 : ℝ) * (Real.exp 1 / 3) *
                (c_m * (Real.exp (1 - 4) - Real.exp (1 - S / Real.log a))) := by
          linear_combination -(23 / 20 : ℝ) * c_m * he_match
        rw [hlhs]
        linarith [hm1, hm2]

private lemma exp_one_le_272_div_100 : Real.exp 1 ≤ 272 / 100 := by
  have h1 : (1023 / 1024 : ℝ) ≤ Real.exp (-1 / 1024) := by
    have := Real.add_one_le_exp (-1 / 1024 : ℝ)
    linarith
  have hs1 : (984488 / 1000000 : ℝ) ≤ (1023 / 1024 : ℝ) ^ (16 : ℕ) := by norm_num
  have hs2 : (882436 / 1000000 : ℝ) ≤ (984488 / 1000000 : ℝ) ^ (8 : ℕ) := by norm_num
  have hs3 : (367676 / 1000000 : ℝ) ≤ (882436 / 1000000 : ℝ) ^ (8 : ℕ) := by norm_num
  have hpow : (367676 / 1000000 : ℝ) ≤ (1023 / 1024 : ℝ) ^ (1024 : ℕ) := by
    have ha : (882436 / 1000000 : ℝ) ≤ (1023 / 1024 : ℝ) ^ (128 : ℕ) := by
      calc (882436 / 1000000 : ℝ)
          ≤ ((984488 / 1000000 : ℝ)) ^ (8 : ℕ) := hs2
        _ ≤ ((1023 / 1024 : ℝ) ^ (16 : ℕ)) ^ (8 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hs1 8
        _ = (1023 / 1024 : ℝ) ^ (128 : ℕ) := by rw [← pow_mul]
    calc (367676 / 1000000 : ℝ)
        ≤ ((882436 / 1000000 : ℝ)) ^ (8 : ℕ) := hs3
      _ ≤ ((1023 / 1024 : ℝ) ^ (128 : ℕ)) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) ha 8
      _ = (1023 / 1024 : ℝ) ^ (1024 : ℕ) := by rw [← pow_mul]
  have h2 : (367676 / 1000000 : ℝ) ≤ Real.exp (-1) := by
    calc (367676 / 1000000 : ℝ)
        ≤ (1023 / 1024 : ℝ) ^ (1024 : ℕ) := hpow
      _ ≤ (Real.exp (-1 / 1024)) ^ (1024 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) h1 1024
      _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]; norm_num
  have h3 : (1 : ℝ) ≤ (367676 / 1000000 : ℝ) * (272 / 100) := by norm_num
  have h4 : (1 : ℝ) ≤ Real.exp (-1) * (272 / 100) :=
    h3.trans (mul_le_mul_of_nonneg_right h2 (by norm_num))
  have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 1).le
  have h6 : Real.exp 1 * (Real.exp (-1) * (272 / 100)) = 272 / 100 := by
    rw [← mul_assoc, ← Real.exp_add]; norm_num
  linarith [h5, h6]







private lemma rpow_two_epsM_le : (2 : ℝ) ^ buchstabEpsM ≤ 500 / 499 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hexp_le : Real.exp (Real.log 2 * buchstabEpsM) ≤ Real.exp (1 / 500) := by
    refine Real.exp_le_exp.mpr ?_
    unfold buchstabEpsM; linarith
  have h1 : (499 / 500 : ℝ) ≤ Real.exp (-1 / 500) := by
    have := Real.add_one_le_exp (-1 / 500 : ℝ); linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (1 / 500)).le
  have h3 : Real.exp (1 / 500) * Real.exp (-1 / 500) = 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h3] at h2
  linarith [hexp_le, h2]

private lemma rpow_four_epsM_le : (4 : ℝ) ^ buchstabEpsM ≤ (500 / 499 : ℝ) ^ (2 : ℕ) := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hrw : (4 : ℝ) ^ buchstabEpsM = ((2 : ℝ) ^ buchstabEpsM) ^ (2 : ℕ) := by
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrw]
  exact pow_le_pow_left₀ (by positivity) rpow_two_epsM_le 2

private lemma log_three_div_two_le : Real.log (3 / 2 : ℝ) ≤ 412 / 1000 := by
  have h1 : (16412 / 16000 : ℝ) ≤ Real.exp (412 / 16000) := by
    have := Real.add_one_le_exp (412 / 16000 : ℝ); linarith
  have h2 : (3 / 2 : ℝ) ≤ (16412 / 16000 : ℝ) ^ (16 : ℕ) := by norm_num
  have h3 : (3 / 2 : ℝ) ≤ Real.exp (412 / 1000) := by
    calc (3 / 2 : ℝ) ≤ (16412 / 16000 : ℝ) ^ (16 : ℕ) := h2
      _ ≤ (Real.exp (412 / 16000)) ^ (16 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 16
      _ = Real.exp (412 / 1000) := by rw [← Real.exp_nat_mul]; norm_num
  simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3

private lemma log_three_le_six_fifths : Real.log (3 : ℝ) ≤ 6 / 5 := by
  have h1 : (83 / 80 : ℝ) ≤ Real.exp (3 / 80) := by
    have := Real.add_one_le_exp (3 / 80 : ℝ); linarith
  have h2a : (9 / 5 : ℝ) ≤ (83 / 80 : ℝ) ^ (16 : ℕ) := by norm_num
  have h2 : (3 : ℝ) ≤ (83 / 80 : ℝ) ^ (32 : ℕ) := by
    calc (3 : ℝ) ≤ (9 / 5 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ ((83 / 80 : ℝ) ^ (16 : ℕ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) h2a 2
      _ = (83 / 80 : ℝ) ^ (32 : ℕ) := by rw [← pow_mul]
  have h3 : (3 : ℝ) ≤ Real.exp (6 / 5) := by
    calc (3 : ℝ) ≤ (83 / 80 : ℝ) ^ (32 : ℕ) := h2
      _ ≤ (Real.exp (3 / 80)) ^ (32 : ℕ) := pow_le_pow_left₀ (by norm_num) h1 32
      _ = Real.exp (6 / 5) := by rw [← Real.exp_nat_mul]; norm_num
  simpa [Real.log_exp] using Real.log_le_log (by norm_num) h3

private lemma buchstab_false_low_fn_le {s : ℝ} (hs2 : 2 ≤ s) :
    (Real.exp (s - 2) / s) * (Real.log (3 / (s - 1)) + 335 / 1000) ≤ 307 / 400 := by
  set F : ℝ → ℝ := fun x =>
    (Real.exp (x - 2) / x) * (Real.log 3 - Real.log (x - 1) + 335 / 1000)
  have hFs : (Real.exp (s - 2) / s) * (Real.log (3 / (s - 1)) + 335 / 1000) = F s := by
    dsimp [F]
    rw [Real.log_div (by norm_num) (by linarith only [hs2])]
  have hF2 : F 2 ≤ 307 / 400 := by
    dsimp [F]
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have h22 : (2 : ℝ) - 2 = 0 := by norm_num
    rw [h21, h22, Real.exp_zero, Real.log_one]
    linarith [log_three_le_six_fifths]
  rw [hFs]
  rcases eq_or_lt_of_le hs2 with rfl | hs_gt2
  · exact hF2
  · set F' : ℝ → ℝ := fun x =>
      ((Real.exp (x - 2) * x - Real.exp (x - 2) * 1) / x ^ 2) *
          (Real.log 3 - Real.log (x - 1) + 335 / 1000) +
        (Real.exp (x - 2) / x) * (0 - 1 / (x - 1))
    have hderiv : ∀ x ∈ Set.Icc 2 s, HasDerivAt F (F' x) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      have hx1_pos : 0 < x - 1 := by linarith [hx.1]
      have hd_e : HasDerivAt (fun u : ℝ => Real.exp (u - 2)) (Real.exp (x - 2)) x := by
        simpa using (((hasDerivAt_id' x).sub_const (2 : ℝ)).exp)
      have hd_q : HasDerivAt (fun u : ℝ => Real.exp (u - 2) / u)
          ((Real.exp (x - 2) * x - Real.exp (x - 2) * 1) / x ^ 2) x :=
        hd_e.div (hasDerivAt_id' x) hx_pos.ne'
      have hd_l1 : HasDerivAt (fun u : ℝ => Real.log (u - 1)) (1 / (x - 1)) x := by
        simpa using (((hasDerivAt_id' x).sub_const (1 : ℝ)).log hx1_pos.ne')
      have hd_l : HasDerivAt (fun u : ℝ => Real.log 3 - Real.log (u - 1) + 335 / 1000)
          (0 - 1 / (x - 1)) x := by
        simpa using ((hasDerivAt_const x (Real.log 3)).sub hd_l1).add_const (335 / 1000 : ℝ)
      exact hd_q.mul hd_l
    have hcont : ContinuousOn F (Set.Icc 2 s) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope F F' hs_gt2 hcont
      (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩) with ⟨x₀, hx₀, hslope⟩
    have hx₀_pos : 0 < x₀ := lt_trans (by norm_num) hx₀.1
    have hx₀_1 : 0 < x₀ - 1 := by linarith [hx₀.1]
    have hlog_x₀ : Real.log 3 - Real.log (x₀ - 1) + 335 / 1000 ≤
        2 / (x₀ - 1) - 253 / 1000 := by
      have hdiv_eq : (2 / (x₀ - 1)) = (3 / (x₀ - 1)) / (3 / 2) := by ring
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hx₀_1)
      have h2 : Real.log (2 / (x₀ - 1)) = Real.log 3 - Real.log (x₀ - 1) - Real.log (3 / 2) := by
        rw [hdiv_eq, Real.log_div (div_pos (by norm_num) hx₀_1).ne' (by norm_num),
          Real.log_div (by norm_num) hx₀_1.ne']
      linarith [h1, h2, log_three_div_two_le]
    have hF'_nonpos : F' x₀ ≤ 0 := by
      have hfac_eq : F' x₀ =
          (Real.exp (x₀ - 2) / (x₀ ^ 2 * (x₀ - 1))) *
            (((x₀ - 1) * (Real.log 3 - Real.log (x₀ - 1) + 335 / 1000)) * (x₀ - 1) - x₀) := by
        dsimp [F']
        field_simp [hx₀_pos.ne', hx₀_1.ne']
        ring
      rw [hfac_eq]
      have hm1 : (x₀ - 1) * (Real.log 3 - Real.log (x₀ - 1) + 335 / 1000) ≤
          2 - (253 / 1000) * (x₀ - 1) := by
        have hm := mul_le_mul_of_nonneg_left hlog_x₀ hx₀_1.le
        have h2c : (x₀ - 1) * (2 / (x₀ - 1) - 253 / 1000) = 2 - (253 / 1000) * (x₀ - 1) := by
          field_simp [hx₀_1.ne']
        rwa [h2c] at hm
      have hm2 := mul_le_mul_of_nonneg_right hm1 hx₀_1.le
      have hquad : (2 - (253 / 1000) * (x₀ - 1)) * (x₀ - 1) - x₀ ≤ 0 := by
        nlinarith [sq_nonneg (x₀ - 753 / 253)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hm2, hquad])
    have hdiff_nonpos : F s - F 2 ≤ 0 := by
      have hs2_pos : 0 < s - 2 := sub_pos.mpr hs_gt2
      rw [hslope] at hF'_nonpos
      have hm := mul_nonpos_of_nonpos_of_nonneg hF'_nonpos hs2_pos.le
      rwa [div_mul_cancel₀ _ hs2_pos.ne'] at hm
    linarith [hdiff_nonpos, hF2]

private lemma sum_Icc_succ_sub (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Icc a b, (g (m + 1) - g m)) = g (b + 1) - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hins : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc a k := by simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot, ih]; ring

private lemma rosserPreSieveSignedErrorReal_le_coarse :
    ∀ (u : ℕ) {D_r : ℝ}, 0 < D_r → ∀ b : Bool,
      rosserPreSieveSignedErrorReal b u D_r ≤
        ((4 : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r := by
  intro u
  induction u with
  | zero =>
    intro D_r hDr b
    have hemp : oddPrimesBelow 0 = ∅ := rfl
    have hV0 : oddEulerTotientProd 0 = 1 := by unfold oddEulerTotientProd; rw [hemp]; simp
    have hS0 : rosserPreSieveTotientSumReal b 0 D_r = 1 := by
      unfold rosserPreSieveTotientSumReal
      rw [hemp, Finset.powerset_empty, Finset.sum_singleton, Finset.prod_empty,
        Finset.card_empty, ite_true_p50 (InRosserSieveReal.one b D_r)]
      norm_num
    unfold rosserPreSieveSignedErrorReal
    cases b <;> simp [hV0, hS0] <;> positivity
  | succ m ih =>
    intro D_r hDr b
    have hV_sub := oddEulerTotientProd_sub_succ m
    have hS_b := rosserPreSieveTotientSumReal_succ b m D_r
    have hBm_le : (4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ) ≤
        (4 : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
      have h1 : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 4) m]
      have h2 : (((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) ≤ (((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ)) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show m + 1 ≤ m + 1 + 1 by omega)) 3
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    by_cases hm : 3 ≤ m ∧ Nat.Prime m
    · rw [ite_true_p50 hm] at hV_sub hS_b
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm_tot : (m : ℝ) / (m.totient : ℝ) ≤ 2 := by
        have htot_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Nat.totient_prime hm.2, div_le_iff₀ htot_pos]
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
        rw [hsub]
        have hm3_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
        linarith
      have hB_rec : 3 * ((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) ≤
          (4 : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
        have h1 : 3 * (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 4) m]
        have h2 : (((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) ≤ (((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ)) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show m + 1 ≤ m + 1 + 1 by omega)) 3
        calc 3 * ((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ))
            = (3 * (4 : ℝ) ^ m) * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by ring
          _ ≤ (4 : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
      cases b
      · -- `b = false`:
        have hstep : rosserPreSieveSignedErrorReal false (m + 1) D_r =
            rosserPreSieveSignedErrorReal false m D_r +
              (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal true m (D_r / (m : ℝ)) := by
          unfold rosserPreSieveSignedErrorReal
          rw [ite_true_p50 (fun h => Bool.noConfusion h)] at hS_b
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hS_b ⊢
          linarith only [hV_sub, hS_b]
        rw [hstep]
        have h1 := ih hDr false
        have h2 := ih (div_pos hDr hm_pos) true
        have h2' : (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal true m (D_r / (m : ℝ)) ≤
            2 * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) := by
          calc (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal true m (D_r / (m : ℝ))
              ≤ (1 / (m.totient : ℝ)) * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / (D_r / (m : ℝ))) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = ((m : ℝ) / (m.totient : ℝ)) * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) := by
                field_simp [hDr.ne', hm_pos.ne']
            _ ≤ 2 * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) :=
                mul_le_mul_of_nonneg_right hm_tot (by positivity)
        calc rosserPreSieveSignedErrorReal false m D_r +
              (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal true m (D_r / (m : ℝ))
            ≤ (3 * ((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ))) / D_r := by
              have : (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) +
                  2 * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) =
                (3 * ((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ))) / D_r := by ring
              linarith [h1, h2', this]
          _ ≤ ((4 : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r :=
              div_le_div_of_nonneg_right hB_rec hDr.le
      · -- `b = true`:
        by_cases hstop : (m : ℝ) ^ (3 : ℕ) ≤ D_r
        · have hstep : rosserPreSieveSignedErrorReal true (m + 1) D_r =
              rosserPreSieveSignedErrorReal true m D_r +
                (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal false m (D_r / (m : ℝ)) := by
            unfold rosserPreSieveSignedErrorReal
            rw [ite_true_p50 (fun _ => hstop)] at hS_b
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hS_b ⊢
            linarith only [hV_sub, hS_b]
          rw [hstep]
          have h1 := ih hDr true
          have h2 := ih (div_pos hDr hm_pos) false
          have h2' : (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal false m (D_r / (m : ℝ)) ≤
              2 * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) := by
            calc (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal false m (D_r / (m : ℝ))
                ≤ (1 / (m.totient : ℝ)) * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / (D_r / (m : ℝ))) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = ((m : ℝ) / (m.totient : ℝ)) * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) := by
                  field_simp [hDr.ne', hm_pos.ne']
              _ ≤ 2 * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) :=
                  mul_le_mul_of_nonneg_right hm_tot (by positivity)
          calc rosserPreSieveSignedErrorReal true m D_r +
                (1 / (m.totient : ℝ)) * rosserPreSieveSignedErrorReal false m (D_r / (m : ℝ))
              ≤ (3 * ((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ))) / D_r := by
                have : (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) +
                    2 * (((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r) =
                  (3 * ((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ))) / D_r := by ring
                linarith [h1, h2', this]
            _ ≤ ((4 : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r :=
                div_le_div_of_nonneg_right hB_rec hDr.le
        · have hstep : rosserPreSieveSignedErrorReal true (m + 1) D_r =
              rosserPreSieveSignedErrorReal true m D_r +
                (1 / (m.totient : ℝ)) * oddEulerTotientProd m := by
            unfold rosserPreSieveSignedErrorReal
            rw [ite_false_p50 (fun h => hstop (h rfl))] at hS_b
            simp only [↓reduceIte] at hS_b ⊢
            linarith only [hV_sub, hS_b]
          rw [hstep]
          have h1 := ih hDr true
          have hDr_lt : D_r < (m : ℝ) ^ (3 : ℕ) := not_le.mp hstop
          have htot_ge1 : (1 : ℝ) ≤ (m.totient : ℝ) :=
            Nat.one_le_cast.mpr (Nat.totient_pos.mpr (by omega))
          have hleaf : (1 / (m.totient : ℝ)) * oddEulerTotientProd m ≤ (m : ℝ) ^ (3 : ℕ) / D_r := by
            have ha : (1 / (m.totient : ℝ)) * oddEulerTotientProd m ≤ 1 := by
              calc (1 / (m.totient : ℝ)) * oddEulerTotientProd m
                  ≤ 1 * 1 := mul_le_mul ((div_le_one (by positivity)).mpr htot_ge1)
                    (oddEulerTotientProd_le_one m) (oddEulerTotientProd_pos m).le zero_le_one
                _ = 1 := one_mul 1
            exact ha.trans ((one_le_div hDr).mpr hDr_lt.le)
          have hB_leaf : (4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ) + (m : ℝ) ^ (3 : ℕ) ≤
              (4 : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
            have hm_le : (m : ℝ) ^ (3 : ℕ) ≤ ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show m ≤ m + 1 by omega)) 3
            have h4_1 : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
            nlinarith [hB_rec, hm_le, h4_1]
          calc rosserPreSieveSignedErrorReal true m D_r + (1 / (m.totient : ℝ)) * oddEulerTotientProd m
              ≤ ((4 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ) + (m : ℝ) ^ (3 : ℕ)) / D_r := by
                rw [add_div]; exact add_le_add h1 hleaf
            _ ≤ ((4 : ℝ) ^ (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r :=
                div_le_div_of_nonneg_right hB_leaf hDr.le
    · rw [ite_false_p50 hm] at hV_sub hS_b
      have heq : rosserPreSieveSignedErrorReal b (m + 1) D_r =
          rosserPreSieveSignedErrorReal b m D_r := by
        unfold rosserPreSieveSignedErrorReal
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith only [hV_sub, hS_b]
      rw [heq]
      exact (ih hDr b).trans (div_le_div_of_nonneg_right hBm_le hDr.le)

private lemma buchstabWeight_exp_bounds :
    (∀ {s : ℝ}, 1 ≤ s → Real.exp (-s) ≤ 10 * buchstabWeightTrue s) ∧
    (∀ {s : ℝ}, 2 ≤ s → buchstabWeightTrue s ≤ 2 * Real.exp (-s)) := by
  have he1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have he1_hi := exp_one_le_272_div_100
  refine ⟨?_, ?_⟩
  · intro s hs1
    unfold buchstabWeightTrue
    by_cases hs3 : s ≤ 3
    · rw [ite_true_p50 hs3]
      have h1 : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-1) = Real.exp 1 * Real.exp (-2) := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (-2) / 3 ≤ Real.exp (-2) / s :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hs3
      have h4 : Real.exp 1 * Real.exp (-2) ≤ (272 / 100) * Real.exp (-2) :=
        mul_le_mul_of_nonneg_right he1_hi (Real.exp_pos _).le
      linarith [h1, h2, h3, h4, Real.exp_pos (-2)]
    · rw [ite_false_p50 hs3]
      have h1 : (1 / 10 : ℝ) * Real.exp (-s) ≤
          (23 / 20 : ℝ) * ((2 / 3 : ℝ) * Real.exp (-s)) := by
        nlinarith [Real.exp_pos (-s)]
      have h2 : (23 / 20 : ℝ) * ((2 / 3 : ℝ) * Real.exp (-s)) ≤
          (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (-s)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith
      linarith [h1, h2]
  · intro s hs2
    unfold buchstabWeightTrue
    by_cases hs3 : s ≤ 3
    · rw [ite_true_p50 hs3]
      have h1 : Real.exp (-2) / s ≤ Real.exp (-2) / 2 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hs2
      have h2 : Real.exp (-2) = Real.exp 1 * Real.exp (-3) := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (-3) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
      have h4 : Real.exp 1 * Real.exp (-3) ≤ (272 / 100) * Real.exp (-s) :=
        mul_le_mul he1_hi h3 (Real.exp_pos _).le (by norm_num)
      linarith [h1, h2, h4, Real.exp_pos (-s)]
    · rw [ite_false_p50 hs3]
      have h1 : (Real.exp 1 / 3) * Real.exp (-s) ≤ ((272 / 100) / 3) * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      linarith [h1, Real.exp_pos (-s)]

private lemma buchstab_false_top_bound {s : ℝ} (hs_ge2 : 2 ≤ s) :
    (201 / 200 : ℝ) * buchstabAntiderivTrue s s - buchstabWeightTrue (s - 1) ≤
      (94 / 100 : ℝ) * buchstabWeightFalse s := by
  unfold buchstabWeightFalse
  by_cases hs4 : 4 ≤ s
  · have hwu : buchstabWeightTrue (s - 1) =
        (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (1 - s)) := by
      rw [buchstabWeightTrue_eq_exp_of_ge_three (by linarith)]
      congr 2; congr 1; ring
    have hJu : buchstabAntiderivTrue s s =
        (23 / 20 : ℝ) * ((Real.exp 1 / 3) *
          (1 + (501 / (499 * s))) * Real.exp (1 - s)) := by
      unfold buchstabAntiderivTrue
      rw [ite_true_p50 hs4]
      unfold buchstabAntiderivExp buchstabEpsM
      have hss : s / s = 1 := div_self (by linarith)
      rw [hss, Real.one_rpow, Real.one_rpow, sub_self, mul_zero, sub_zero]
      ring
    rw [hwu, hJu]
    have hexp_1s : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by
      rw [← Real.exp_add]; rfl
    rw [hexp_1s]
    have hs_inv : 501 / (499 * s) ≤ 501 / (499 * 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have he_sq : Real.exp 1 * Real.exp 1 ≤ (272 / 100) * (272 / 100) :=
      mul_le_mul exp_one_le_272_div_100 exp_one_le_272_div_100
        (Real.exp_pos 1).le (by norm_num)
    have hfac1 : (23 / 20 : ℝ) * ((Real.exp 1 * Real.exp 1) / 3) *
        ((1 / 200 : ℝ) + (201 / 200 : ℝ) * (501 / (499 * s))) ≤
        (23 / 20 : ℝ) * (((272 / 100) * (272 / 100)) / 3) *
        ((1 / 200 : ℝ) + (201 / 200 : ℝ) * (501 / (499 * 4))) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have hnum : (23 / 20 : ℝ) * (((272 / 100 : ℝ) * (272 / 100)) / 3) *
        ((1 / 200 : ℝ) + (201 / 200 : ℝ) * (501 / (499 * 4))) ≤ 94 / 100 := by
      norm_num
    have hid : (201 / 200 : ℝ) *
          ((23 / 20 : ℝ) * (Real.exp 1 / 3 * (1 + 501 / (499 * s)) *
            (Real.exp 1 * Real.exp (-s)))) -
        (23 / 20 : ℝ) * (Real.exp 1 / 3 * (Real.exp 1 * Real.exp (-s))) =
      ((23 / 20 : ℝ) * ((Real.exp 1 * Real.exp 1) / 3) *
        ((1 / 200 : ℝ) + (201 / 200 : ℝ) * (501 / (499 * s)))) * Real.exp (-s) := by
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right (hfac1.trans hnum) (Real.exp_pos (-s)).le
  · have hs_lt4 : s < 4 := not_le.mp hs4
    have hwu : buchstabWeightTrue (s - 1) =
        (23 / 20 : ℝ) * (Real.exp (-2) / (s - 1)) := by
      unfold buchstabWeightTrue; rw [ite_true_p50 (by linarith)]
    have hJu_le : buchstabAntiderivTrue s s ≤
        (23 / 20 : ℝ) * (Real.exp (-2) / (s - 1) +
          Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM) *
            (Real.log (3 / (s - 1)) + 335 / 1000)) := by
      unfold buchstabAntiderivTrue
      rw [ite_false_p50 hs4, ite_true_p50 hs_lt4.le]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      unfold buchstabAntiderivInv buchstabAntiderivExp
      have hss : s / s = 1 := div_self (by linarith)
      rw [hss, Real.one_rpow, one_mul, sub_self, mul_zero, sub_zero]
      have he13 : (Real.exp 1 / 3) * Real.exp (1 - 4) = Real.exp (-2) / 3 := by
        have h1 : Real.exp 1 * Real.exp (-3) = Real.exp (-2) := by
          rw [← Real.exp_add]; norm_num
        have h14 : (1 : ℝ) - 4 = -3 := by norm_num
        rw [h14]
        calc (Real.exp 1 / 3) * Real.exp (-3)
            = (Real.exp 1 * Real.exp (-3)) / 3 := by ring
          _ = Real.exp (-2) / 3 := by rw [h1]
      have h4s_le2 : (4 / s) ^ buchstabEpsM ≤ (2 : ℝ) ^ buchstabEpsM :=
        Real.rpow_le_rpow (by positivity)
          ((div_le_iff₀ (by linarith)).mpr (by linarith))
          (by unfold buchstabEpsM; norm_num)
      have h335 : 1 / (3 * (1 - buchstabEpsM)) ≤ (335 / 1000 : ℝ) := by
        unfold buchstabEpsM; norm_num
      have hmid : (Real.exp 1 / 3) *
            ((4 / s) ^ (1 + buchstabEpsM) * Real.exp (1 - 4) +
              ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
                (4 / s) ^ buchstabEpsM * Real.exp (1 - 4)) -
          (4 / s) ^ (1 + buchstabEpsM) * (Real.exp (-2) / 3) =
        Real.exp (-2) * ((1 + buchstabEpsM) / s) * (4 / s) ^ buchstabEpsM *
          (1 / (3 * (1 - buchstabEpsM))) := by
        have h1em : 1 - buchstabEpsM ≠ 0 := by unfold buchstabEpsM; norm_num
        have hs_ne : s ≠ 0 := by linarith
        have hfac : (Real.exp 1 / 3) *
              ((4 / s) ^ (1 + buchstabEpsM) * Real.exp (1 - 4) +
                ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
                  (4 / s) ^ buchstabEpsM * Real.exp (1 - 4)) =
            ((4 / s) ^ (1 + buchstabEpsM) +
              ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
                (4 / s) ^ buchstabEpsM) * ((Real.exp 1 / 3) * Real.exp (1 - 4)) := by ring
        rw [hfac, he13]
        field_simp [h1em, hs_ne]
        ring
      rw [hmid]
      have hpos_f : 0 ≤ Real.exp (-2) * ((1 + buchstabEpsM) / s) := by
        have : 0 ≤ 1 + buchstabEpsM := by unfold buchstabEpsM; norm_num
        positivity
      have hm := mul_le_mul h4s_le2 h335
        (by unfold buchstabEpsM; positivity) (by positivity)
      have hm' := mul_le_mul_of_nonneg_left hm hpos_f
      linarith [hm']
    have hexp_m2 : Real.exp (-2) = Real.exp (s - 2) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hterm1 : Real.exp (s - 2) / (s - 1) ≤ (272 / 100) ^ (2 : ℕ) := by
      have h1 : Real.exp (s - 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp 2 ≤ (272 / 100) ^ (2 : ℕ) := by
        have : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_272_div_100 2
      calc Real.exp (s - 2) / (s - 1) ≤ Real.exp (s - 2) / 1 :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one (by linarith)
        _ = Real.exp (s - 2) := div_one _
        _ ≤ (272 / 100) ^ (2 : ℕ) := h1.trans h2
    have hFlow := buchstab_false_low_fn_le hs_ge2
    have hr2 := rpow_two_epsM_le
    have hcomb :
        (201 / 200 : ℝ) *
          ((23 / 20 : ℝ) * (Real.exp (-2) / (s - 1) +
            Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM) *
              (Real.log (3 / (s - 1)) + 335 / 1000))) -
          (23 / 20 : ℝ) * (Real.exp (-2) / (s - 1)) ≤
        (94 / 100 : ℝ) * Real.exp (-s) := by
      have hid :
          (201 / 200 : ℝ) *
            ((23 / 20 : ℝ) * (Real.exp (-2) / (s - 1) +
              Real.exp (-2) * ((1 + buchstabEpsM) / s) * ((2 : ℝ) ^ buchstabEpsM) *
                (Real.log (3 / (s - 1)) + 335 / 1000))) -
            (23 / 20 : ℝ) * (Real.exp (-2) / (s - 1)) =
          (((1 / 200 : ℝ) * (23 / 20) * (Real.exp (s - 2) / (s - 1))) +
            ((201 / 200 : ℝ) * (23 / 20) * (1 + buchstabEpsM) *
              ((2 : ℝ) ^ buchstabEpsM) *
              ((Real.exp (s - 2) / s) * (Real.log (3 / (s - 1)) + 335 / 1000)))) *
            Real.exp (-s) := by
        rw [hexp_m2]; ring
      rw [hid]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-s)).le
      have hFlow_nn : 0 ≤ (Real.exp (s - 2) / s) *
          (Real.log (3 / (s - 1)) + 335 / 1000) := by
        have hlog_nn : 0 ≤ Real.log (3 / (s - 1)) :=
          Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
        positivity
      have hm_prod : ((2 : ℝ) ^ buchstabEpsM) *
          ((Real.exp (s - 2) / s) * (Real.log (3 / (s - 1)) + 335 / 1000)) ≤
          (500 / 499 : ℝ) * (307 / 400) :=
        mul_le_mul hr2 hFlow hFlow_nn (by norm_num)
      unfold buchstabEpsM at hm_prod ⊢
      linarith [hterm1, hm_prod]
    have hJu_scaled := mul_le_mul_of_nonneg_left hJu_le (by norm_num : (0 : ℝ) ≤ 201 / 200)
    rw [hwu]
    linarith [hJu_scaled, hcomb]

private lemma buchstab_true_low_top_bound
    {s y_low V_u V_M : ℝ}
    (hs_ge1 : 1 ≤ s) (hs_lt3 : s < 3)
    (hy_low_ge3 : 3 ≤ y_low) (hy_low_hi : y_low ≤ 3003 / 1000)
    (hVu_pos : 0 < V_u)
    (hys_rp_hi : (y_low / s) ^ buchstabEpsM ≤ (500 / 499 : ℝ) ^ (2 : ℕ))
    (hVM_lo : (200 / 201 : ℝ) * ((499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s)) * V_u ≤ V_M) :
    ((201 / 200 : ℝ) * V_u) * buchstabAntiderivExp s y_low y_low -
        V_M * Real.exp (1 - y_low) ≤
      (94 / 100 : ℝ) * buchstabWeightTrue s * V_u := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hpos_ys : 0 < y_low / s := div_pos (lt_of_lt_of_le (by norm_num) hy_low_ge3) hs_pos
  have hws_low : buchstabWeightTrue s = (23 / 20 : ℝ) * (Real.exp (-2) / s) := by
    unfold buchstabWeightTrue; rw [ite_true_p50 hs_lt3.le]
  have hJBM_eq : buchstabAntiderivExp s y_low y_low =
      ((y_low / s) * (y_low / s) ^ buchstabEpsM +
        ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
          (y_low / s) ^ buchstabEpsM) * Real.exp (1 - y_low) := by
    unfold buchstabAntiderivExp
    have hrp_add : (y_low / s) ^ (1 + buchstabEpsM) =
        (y_low / s) * (y_low / s) ^ buchstabEpsM := by
      rw [Real.rpow_add hpos_ys, Real.rpow_one]
    rw [hrp_add, sub_self, mul_zero, sub_zero]; ring
  rw [hJBM_eq, hws_low]
  have hm_lo := mul_le_mul_of_nonneg_right hVM_lo (Real.exp_pos (1 - y_low)).le
  have hexp_le : Real.exp (1 - y_low) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith only [hy_low_ge3])
  have hy_div_hi : y_low / s ≤ (3003 / 1000 : ℝ) / s :=
    div_le_div_of_nonneg_right hy_low_hi hs_pos.le
  have h1 : (y_low / s) * (y_low / s) ^ buchstabEpsM ≤
      (y_low / s) * (500 / 499 : ℝ) ^ (2 : ℕ) :=
    mul_le_mul_of_nonneg_left hys_rp_hi hpos_ys.le
  have h2 : ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
        (y_low / s) ^ buchstabEpsM ≤
      ((501 / 499 : ℝ) * (500 / 499) ^ (2 : ℕ)) / s := by
    unfold buchstabEpsM
    have hm := mul_le_mul_of_nonneg_left hys_rp_hi
      (by positivity : 0 ≤ (1 + (1 / 500 : ℝ)) / ((1 - (1 / 500 : ℝ)) * s))
    have hrw : ((1 + (1 / 500 : ℝ)) / ((1 - (1 / 500 : ℝ)) * s)) *
        (500 / 499 : ℝ) ^ (2 : ℕ) =
        ((501 / 499 : ℝ) * (500 / 499) ^ (2 : ℕ)) / s := by ring
    rwa [hrw] at hm
  have hcoef_pos : 0 ≤ (201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
      (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ) := by norm_num
  have h3 := mul_le_mul_of_nonneg_left hy_div_hi hcoef_pos
  have hlin_mid :
      (201 / 200 : ℝ) * ((y_low / s) * (y_low / s) ^ buchstabEpsM +
        ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
          (y_low / s) ^ buchstabEpsM) -
      (200 / 201 : ℝ) * ((499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s)) ≤
      (((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
          (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * (3003 / 1000) +
        (201 / 200 : ℝ) * (501 / 499) * (500 / 499) ^ (2 : ℕ)) / s := by
    have hrw_r : (((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
          (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * (3003 / 1000) +
        (201 / 200 : ℝ) * (501 / 499) * (500 / 499) ^ (2 : ℕ)) / s =
      ((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
        (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * ((3003 / 1000 : ℝ) / s) +
      (201 / 200 : ℝ) * (((501 / 499 : ℝ) * (500 / 499) ^ (2 : ℕ)) / s) := by ring
    rw [hrw_r]
    linarith only [h1, h2, h3]
  have hmid_nn :
      0 ≤ (((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
            (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * (3003 / 1000) +
          (201 / 200 : ℝ) * (501 / 499) * (500 / 499) ^ (2 : ℕ)) / s := by
    positivity
  have hm_exp := mul_le_mul hlin_mid hexp_le (Real.exp_pos _).le hmid_nn
  have hm_Vu := mul_le_mul_of_nonneg_right hm_exp hVu_pos.le
  have hdiff_le :
      ((201 / 200 : ℝ) * V_u) *
        (((y_low / s) * (y_low / s) ^ buchstabEpsM +
          ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
            (y_low / s) ^ buchstabEpsM) * Real.exp (1 - y_low)) -
      ((200 / 201 : ℝ) * ((499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s)) *
        V_u) * Real.exp (1 - y_low) ≤
      ((((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
          (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * (3003 / 1000) +
        (201 / 200 : ℝ) * (501 / 499) * (500 / 499) ^ (2 : ℕ)) *
        (Real.exp (-2) / s)) * V_u := by
    calc ((201 / 200 : ℝ) * V_u) *
          (((y_low / s) * (y_low / s) ^ buchstabEpsM +
            ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
              (y_low / s) ^ buchstabEpsM) * Real.exp (1 - y_low)) -
        ((200 / 201 : ℝ) * ((499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s)) *
          V_u) * Real.exp (1 - y_low)
        = (((201 / 200 : ℝ) * ((y_low / s) * (y_low / s) ^ buchstabEpsM +
            ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
              (y_low / s) ^ buchstabEpsM) -
          (200 / 201 : ℝ) * ((499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s))) *
          Real.exp (1 - y_low)) * V_u := by ring
      _ ≤ (((((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
              (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * (3003 / 1000) +
            (201 / 200 : ℝ) * (501 / 499) * (500 / 499) ^ (2 : ℕ)) / s) *
          Real.exp (-2)) * V_u := hm_Vu
      _ = ((((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
              (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * (3003 / 1000) +
            (201 / 200 : ℝ) * (501 / 499) * (500 / 499) ^ (2 : ℕ)) *
          (Real.exp (-2) / s)) * V_u := by ring
  have hnum_B2 :
      (((201 / 200 : ℝ) * (500 / 499) ^ (2 : ℕ) -
          (200 / 201 : ℝ) * (499 / 500) ^ (2 : ℕ)) * (3003 / 1000) +
        (201 / 200 : ℝ) * (501 / 499) * (500 / 499) ^ (2 : ℕ)) ≤
      (94 / 100 : ℝ) * (23 / 20) := by norm_num
  have hm_num := mul_le_mul_of_nonneg_right hnum_B2
    (mul_nonneg (div_nonneg (Real.exp_pos (-2)).le hs_pos.le) hVu_pos.le)
  linarith only [hm_lo, hdiff_le, hm_num]

private lemma one_lt_log_of_ge_three {u : ℕ} (hu3 : 3 ≤ u) : 1 < Real.log (u : ℝ) := by
  have he : Real.exp 1 < (u : ℝ) := by
    have hu_r : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
    linarith [exp_one_le_272_div_100, hu_r]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he

private lemma buchstab_case_false
    {N₀ u : ℕ} {C_FL D_r : ℝ}
    (hN₀_3 : 3 ≤ N₀) (hN₀_lt_u : N₀ < u)
    (hC_FL_pos : 0 < C_FL)
    (hmertens : ∀ ⦃w v : ℕ⦄, N₀ ≤ w → w ≤ v →
      (200 / 201 : ℝ) * (Real.log (v : ℝ) / Real.log (w : ℝ)) ^ (1 - (1 / 500 : ℝ)) ≤
        oddEulerTotientProd w / oddEulerTotientProd v ∧
      oddEulerTotientProd w / oddEulerTotientProd v ≤
        (201 / 200 : ℝ) * (Real.log (v : ℝ) / Real.log (w : ℝ)) ^ (1 + (1 / 500 : ℝ)))
    (ht_ge10 : (10 : ℝ) ≤ Real.log (u : ℝ) / Real.log (N₀ : ℝ))
    (hhead_exp_Vu : 20 * Real.exp (-((Real.log (u : ℝ) / Real.log (N₀ : ℝ)) / 2)) ≤
      (1 / 100 : ℝ) * oddEulerTotientProd u)
    (hsum_head_V_le1 : (∑ p ∈ (oddPrimesBelow u).filter (fun p => p < N₀),
      (1 / (p.totient : ℝ)) * oddEulerTotientProd p) ≤ 1)
    (hih_true : ∀ p : ℕ, p < u → 3 ≤ p → ∀ D : ℝ, (p : ℝ) ≤ D →
      rosserPreSieveSignedErrorReal true p D ≤
        C_FL * buchstabWeightTrue (Real.log D / Real.log (p : ℝ)) * oddEulerTotientProd p)
    (hDr_sq : (u : ℝ) ^ (2 : ℕ) ≤ D_r) :
    rosserPreSieveSignedErrorReal false u D_r ≤
      C_FL * buchstabWeightFalse (Real.log D_r / Real.log (u : ℝ)) *
        oddEulerTotientProd u := by
  have hu3 : 3 ≤ u := by omega
  have hU_log_pos : 0 < Real.log (u : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_three hu3)
  have hlog_N₀_pos : 0 < Real.log (N₀ : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_three hN₀_3)
  set U_log : ℝ := Real.log (u : ℝ)
  set t_head : ℝ := U_log / Real.log (N₀ : ℝ)
  have hDr_pos : 0 < D_r := lt_of_lt_of_le (by positivity) hDr_sq
  set S : ℝ := Real.log D_r
  set s : ℝ := S / U_log
  have hs_ge2 : 2 ≤ s := by
    dsimp [s, S, U_log]
    rw [le_div_iff₀ hU_log_pos]
    have hlog := Real.log_le_log (by positivity) hDr_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hS_pos : 0 < S := by
    have := mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hs_ge2) hU_log_pos
    rwa [div_mul_cancel₀ _ hU_log_pos.ne'] at this
  rw [(rosserPreSieveSignedErrorReal_buchstab_identities u D_r).2.2.1]
  have hsplit_sum :
      (∑ p ∈ oddPrimesBelow u,
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))) =
      (∑ p ∈ (oddPrimesBelow u).filter (fun p => p < N₀),
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))) +
      (∑ p ∈ (oddPrimesBelow u).filter (fun p => N₀ ≤ p),
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (oddPrimesBelow u) (fun p => p < N₀)]
    congr 2; ext p; simp only [Finset.mem_filter, not_lt]
  rw [hsplit_sum]
  have hih_p : ∀ p ∈ oddPrimesBelow u,
      rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ)) ≤
        C_FL * buchstabWeightTrue (S / Real.log (p : ℝ) - 1) * oddEulerTotientProd p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ico, _⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨hp3, hpu⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_le_div : (p : ℝ) ≤ D_r / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      have hp_le_u : (p : ℝ) ≤ (u : ℝ) := by exact_mod_cast hpu.le
      calc (p : ℝ) * (p : ℝ) = (p : ℝ) ^ (2 : ℕ) := by ring
        _ ≤ (u : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hp_pos.le hp_le_u 2
        _ ≤ D_r := hDr_sq
    have hlog_div : Real.log (D_r / (p : ℝ)) / Real.log (p : ℝ) =
        S / Real.log (p : ℝ) - 1 := by
      have hlp_pos : 0 < Real.log (p : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_three hp3)
      rw [Real.log_div hDr_pos.ne' hp_pos.ne', sub_div, div_self hlp_pos.ne']
    simpa [hlog_div] using hih_true p hpu hp3 (D_r / (p : ℝ)) hp_le_div
  have hhead_le :
      (∑ p ∈ (oddPrimesBelow u).filter (fun p => p < N₀),
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))) ≤
      C_FL * ((1 / 100 : ℝ) * buchstabWeightFalse s * oddEulerTotientProd u) := by
    have hpt : ∀ p ∈ (oddPrimesBelow u).filter (fun p => p < N₀),
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ)) ≤
          ((1 / (p.totient : ℝ)) * oddEulerTotientProd p) *
            (C_FL * (2 * Real.exp (-s) * Real.exp (-(t_head / 2)))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_u, hp_lt⟩
      have hp3 : 3 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_u).1).1
      have hlp_pos : 0 < Real.log (p : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_three hp3)
      have hlp_le : Real.log (p : ℝ) ≤ Real.log (N₀ : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hp_lt.le)
      have hratio_ge : t_head ≤ U_log / Real.log (p : ℝ) :=
        div_le_div_of_nonneg_left hU_log_pos.le hlp_pos hlp_le
      have hyp_eq : S / Real.log (p : ℝ) = s * (U_log / Real.log (p : ℝ)) := by
        dsimp [s]; field_simp [hU_log_pos.ne', hlp_pos.ne']
      have hyp_lo : s + 3 + t_head / 2 ≤ S / Real.log (p : ℝ) - 1 := by
        rw [hyp_eq]
        have hm1 := mul_le_mul_of_nonneg_left (ht_ge10.trans hratio_ge)
          (by linarith only [hs_ge2] : 0 ≤ s)
        have hm2 := mul_le_mul hs_ge2 hratio_ge
          (by linarith only [ht_ge10]) (by linarith only [hs_ge2])
        linarith only [hm1, hm2, hs_ge2, ht_ge10]
      have hw_le : buchstabWeightTrue (S / Real.log (p : ℝ) - 1) ≤
          2 * Real.exp (-s) * Real.exp (-(t_head / 2)) := by
        have h1 := buchstabWeight_exp_bounds.2 (by linarith only [hs_ge2, ht_ge10, hyp_lo] : 2 ≤ S / Real.log (p : ℝ) - 1)
        have h2 : Real.exp (-(S / Real.log (p : ℝ) - 1)) ≤
            Real.exp (-s - (t_head / 2)) := Real.exp_le_exp.mpr (by linarith only [hyp_lo])
        have hrw_e : Real.exp (-s - (t_head / 2)) =
            Real.exp (-s) * Real.exp (-(t_head / 2)) := by
          rw [← Real.exp_add]; rfl
        rw [hrw_e] at h2
        linarith only [h1, h2]
      calc (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))
          ≤ (1 / (p.totient : ℝ)) *
              (C_FL * buchstabWeightTrue (S / Real.log (p : ℝ) - 1) * oddEulerTotientProd p) :=
            mul_le_mul_of_nonneg_left (hih_p p hp_u) (by positivity)
        _ ≤ (1 / (p.totient : ℝ)) *
              (C_FL * (2 * Real.exp (-s) * Real.exp (-(t_head / 2))) * oddEulerTotientProd p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw_le hC_FL_pos.le) (oddEulerTotientProd_pos p).le
        _ = ((1 / (p.totient : ℝ)) * oddEulerTotientProd p) *
              (C_FL * (2 * Real.exp (-s) * Real.exp (-(t_head / 2)))) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]
    have h1 := mul_le_mul_of_nonneg_right hsum_head_V_le1
      (by positivity : 0 ≤ C_FL * (2 * Real.exp (-s) * Real.exp (-(t_head / 2))))
    rw [one_mul] at h1
    refine h1.trans ?_
    unfold buchstabWeightFalse
    calc C_FL * (2 * Real.exp (-s) * Real.exp (-(t_head / 2)))
        ≤ (C_FL * Real.exp (-s)) * (20 * Real.exp (-(t_head / 2))) := by
          have : 2 * Real.exp (-(t_head / 2)) ≤ 20 * Real.exp (-(t_head / 2)) := by
            linarith [Real.exp_pos (-(t_head / 2))]
          have hm := mul_le_mul_of_nonneg_left this
            (mul_nonneg hC_FL_pos.le (Real.exp_pos (-s)).le)
          linarith only [hm]
      _ ≤ (C_FL * Real.exp (-s)) * ((1 / 100 : ℝ) * oddEulerTotientProd u) :=
          mul_le_mul_of_nonneg_left hhead_exp_Vu
            (mul_nonneg hC_FL_pos.le (Real.exp_pos (-s)).le)
      _ = C_FL * ((1 / 100 : ℝ) * Real.exp (-s) * oddEulerTotientProd u) := by ring
  have htail_le :
      (∑ p ∈ (oddPrimesBelow u).filter (fun p => N₀ ≤ p),
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))) ≤
      C_FL * ((94 / 100 : ℝ) * buchstabWeightFalse s * oddEulerTotientProd u) := by
    have hu_sub : u - 1 + 1 = u := by omega
    have hN0_le_um1 : N₀ ≤ u - 1 := by omega
    set fA : ℕ → ℝ := fun m => buchstabWeightTrue (S / Real.log (m : ℝ) - 1)
    have hpt : ∀ p ∈ (oddPrimesBelow u).filter (fun p => N₀ ≤ p),
        (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ)) ≤
          C_FL * ((1 / (p.totient : ℝ)) * oddEulerTotientProd p * fA p) := by
      intro p hp
      have hp_u := (Finset.mem_filter.mp hp).1
      calc (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal true p (D_r / (p : ℝ))
          ≤ (1 / (p.totient : ℝ)) * (C_FL * fA p * oddEulerTotientProd p) :=
            mul_le_mul_of_nonneg_left (hih_p p hp_u) (by positivity)
        _ = C_FL * ((1 / (p.totient : ℝ)) * oddEulerTotientProd p * fA p) := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC_FL_pos.le
    conv_lhs => rw [← hu_sub]
    rw [sum_oddPrimes_Icc_weighted_eq_abel fA hN0_le_um1, hu_sub]
    have hVu_pos : 0 < oddEulerTotientProd u := oddEulerTotientProd_pos u
    set JA : ℕ → ℝ := fun m => buchstabAntiderivTrue s (S / Real.log (m : ℝ))
    have hstep_m : ∀ m ∈ Finset.Icc N₀ (u - 1),
        oddEulerTotientProd (m + 1) * (fA (m + 1) - fA m) ≤
          ((201 / 200 : ℝ) * oddEulerTotientProd u) * (JA (m + 1) - JA m) := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
      have hm1_gt1 : (1 : ℝ) < (m : ℝ) := by
        have : 3 ≤ m := hN₀_3.trans hm_lo
        exact_mod_cast (show 1 < m by omega)
      have hm_lt_succ : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      have hm1_le_u : m + 1 ≤ u := by omega
      have hy_b_ge : S / U_log ≤ S / Real.log ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hS_pos.le
          (Real.log_pos (lt_trans hm1_gt1 hm_lt_succ))
          (Real.log_le_log (by positivity) (by exact_mod_cast hm1_le_u))
      have hmert_m := (hmertens (by omega : N₀ ≤ m + 1) hm1_le_u).2
      have hc_le : oddEulerTotientProd (m + 1) / ((201 / 200 : ℝ) * oddEulerTotientProd u) ≤
          (U_log / Real.log ((m + 1 : ℕ) : ℝ)) ^ (1 + buchstabEpsM) := by
        rw [div_le_iff₀ (by positivity)]
        unfold buchstabEpsM
        have := (div_le_iff₀ hVu_pos).mp hmert_m
        linarith only [this]
      have hmvt := mvt_step_buchstabTrue hS_pos hU_log_pos hs_ge2 hm1_gt1 hm_lt_succ hy_b_ge hc_le
      dsimp only [] at hmvt
      have hmul := mul_le_mul_of_nonneg_left hmvt
        (by positivity : 0 ≤ (201 / 200 : ℝ) * oddEulerTotientProd u)
      have hcancel :
          ((201 / 200 : ℝ) * oddEulerTotientProd u) *
            ((oddEulerTotientProd (m + 1) / ((201 / 200 : ℝ) * oddEulerTotientProd u)) *
              (fA (m + 1) - fA m)) =
          oddEulerTotientProd (m + 1) * (fA (m + 1) - fA m) := by
        field_simp [hVu_pos.ne']
      dsimp [fA, JA, s] at hcancel ⊢
      rwa [hcancel] at hmul
    have hsum_m :
        (∑ m ∈ Finset.Icc N₀ (u - 1), oddEulerTotientProd (m + 1) * (fA (m + 1) - fA m)) ≤
          ((201 / 200 : ℝ) * oddEulerTotientProd u) * (JA u - JA N₀) := by
      refine (Finset.sum_le_sum hstep_m).trans ?_
      rw [← Finset.mul_sum, sum_Icc_succ_sub JA hN0_le_um1, hu_sub]
    have hN0_cancel :
        oddEulerTotientProd N₀ * fA N₀ ≤
          ((201 / 200 : ℝ) * oddEulerTotientProd u) * JA N₀ := by
      have hyN0_eq : S / Real.log (N₀ : ℝ) = s * t_head := by
        dsimp [s, t_head]; field_simp [hU_log_pos.ne', hlog_N₀_pos.ne']
      have hyN0_gt4 : 4 < S / Real.log (N₀ : ℝ) := by
        rw [hyN0_eq]
        have hm := mul_le_mul hs_ge2 ht_ge10 (by norm_num) (by linarith only [hs_ge2])
        linarith only [hm]
      have hfN0 : fA N₀ = (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (1 - S / Real.log (N₀ : ℝ))) := by
        dsimp [fA]
        rw [buchstabWeightTrue_eq_exp_of_ge_three (by linarith only [hyN0_gt4])]
        congr 2; congr 1; ring
      have hJAN0_ge : (t_head ^ (1 + buchstabEpsM)) * fA N₀ ≤ JA N₀ := by
        dsimp [JA]; unfold buchstabAntiderivTrue
        rw [hfN0]
        have hys : (S / Real.log (N₀ : ℝ)) / s = t_head := by
          rw [hyN0_eq, mul_div_cancel_left₀ _ (by linarith only [hs_ge2] : s ≠ 0)]
        have hfac_pos : 0 ≤ (23 / 20 : ℝ) * (Real.exp 1 / 3) := by positivity
        by_cases hs4 : 4 ≤ s
        · rw [ite_true_p50 hs4]; unfold buchstabAntiderivExp; rw [hys]
          have hnn : 0 ≤ ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
              (s / s) ^ buchstabEpsM *
              Real.exp (1 - s - (1 - buchstabEpsM) * (S / Real.log (N₀ : ℝ) - s)) := by
            have : 0 < 1 - buchstabEpsM := by unfold buchstabEpsM; norm_num
            have : 0 < 1 + buchstabEpsM := by unfold buchstabEpsM; norm_num
            positivity
          have hm := mul_le_mul_of_nonneg_left hnn hfac_pos
          have hbase : t_head ^ (1 + buchstabEpsM) *
              ((23 / 20 : ℝ) * (Real.exp 1 / 3 * Real.exp (1 - S / Real.log (N₀ : ℝ)))) =
            (23 / 20 : ℝ) * (Real.exp 1 / 3 *
              (t_head ^ (1 + buchstabEpsM) * Real.exp (1 - S / Real.log (N₀ : ℝ)))) := by ring
          rw [hbase]; linarith only [hm]
        · rw [ite_false_p50 hs4, ite_false_p50 (not_le.mpr hyN0_gt4)]
          unfold buchstabAntiderivExp; rw [hys]
          have hnn : 0 ≤ ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
              (4 / s) ^ buchstabEpsM *
              Real.exp (1 - 4 - (1 - buchstabEpsM) * (S / Real.log (N₀ : ℝ) - 4)) := by
            have : 0 < 1 - buchstabEpsM := by unfold buchstabEpsM; norm_num
            have : 0 < 1 + buchstabEpsM := by unfold buchstabEpsM; norm_num
            positivity
          have hm := mul_le_mul_of_nonneg_left hnn hfac_pos
          have hbase : t_head ^ (1 + buchstabEpsM) *
              ((23 / 20 : ℝ) * (Real.exp 1 / 3 * Real.exp (1 - S / Real.log (N₀ : ℝ)))) =
            (23 / 20 : ℝ) * (Real.exp 1 / 3 *
              (t_head ^ (1 + buchstabEpsM) * Real.exp (1 - S / Real.log (N₀ : ℝ)))) := by ring
          rw [hbase]; linarith only [hm]
      have hmert_N₀ := (div_le_iff₀ hVu_pos).mp (hmertens le_rfl hN₀_lt_u.le).2
      have hfN0_nn : 0 ≤ fA N₀ := (buchstabWeightTrue_pos (by linarith only [hyN0_gt4])).le
      calc oddEulerTotientProd N₀ * fA N₀
          ≤ ((201 / 200 : ℝ) * t_head ^ (1 + (1 / 500 : ℝ)) * oddEulerTotientProd u) * fA N₀ :=
            mul_le_mul_of_nonneg_right hmert_N₀ hfN0_nn
        _ = ((201 / 200 : ℝ) * oddEulerTotientProd u) * (t_head ^ (1 + buchstabEpsM) * fA N₀) := by
            unfold buchstabEpsM; ring
        _ ≤ ((201 / 200 : ℝ) * oddEulerTotientProd u) * JA N₀ :=
            mul_le_mul_of_nonneg_left hJAN0_ge (by positivity)
    have hJAu_eq : JA u = buchstabAntiderivTrue s s := by dsimp [JA, s, U_log]
    have hfAu_eq : fA u = buchstabWeightTrue (s - 1) := by dsimp [fA, s, U_log]
    have htop_bound := buchstab_false_top_bound hs_ge2
    rw [hJAu_eq] at hsum_m
    rw [hfAu_eq]
    have htop_Vu := mul_le_mul_of_nonneg_left htop_bound hVu_pos.le
    linarith only [hsum_m, hN0_cancel, htop_Vu]
  have hWU : 0 ≤ buchstabWeightFalse s * oddEulerTotientProd u :=
    mul_nonneg (buchstabWeightFalse_pos s).le (oddEulerTotientProd_pos u).le
  have h0 := mul_nonneg hC_FL_pos.le hWU
  linarith only [hhead_le, htail_le, h0]

/-- **Universal Pre-Sieve Relative-Error Fundamental Lemma (`exp(-(log D_pre / log u))` Decay at
Growing `u`, Addressing Early Draft Feedback #26, Risk 3 & Suggestion 3)**:
There exists an absolute constant `C_rel > 0` (independent of `u` and `D_pre`) such that for every
parity `b : Bool` and all `u, D_pre : ℕ` with `3 ≤ u` and `u ^ 2 ≤ D_pre`,
`|rosserPreSieveTotientSum b u D_pre - oddEulerTotientProd u| ≤
  C_rel * Real.exp (-(Real.log (D_pre : ℝ) / Real.log (u : ℝ))) * oddEulerTotientProd u`. -/
theorem exists_rosserPreSieveTotientSum_relError_le_exp_neg_ratio :
    ∃ C_rel : ℝ, 0 < C_rel ∧
      ∀ (b : Bool) (u D_pre : ℕ), 3 ≤ u → u ^ 2 ≤ D_pre →
        |rosserPreSieveTotientSum b u D_pre - oddEulerTotientProd u| ≤
          C_rel * Real.exp (-(Real.log (D_pre : ℝ) / Real.log (u : ℝ))) *
            oddEulerTotientProd u := by
  rcases exists_oddEulerTotientProd_mertens_ratio_bounds with ⟨N₀, hN₀_10k, hmertens⟩
  have hN₀_3 : 3 ≤ N₀ := by omega
  have hVN0_pos : 0 < oddEulerTotientProd N₀ := oddEulerTotientProd_pos N₀
  obtain ⟨K_head, hK_ge10, hK_bound⟩ :
      ∃ K_head : ℕ, 10 ≤ K_head ∧ (864000 : ℝ) / oddEulerTotientProd N₀ ≤ (K_head : ℝ) := by
    refine ⟨⌈(864000 : ℝ) / oddEulerTotientProd N₀⌉₊ + 10, by omega, ?_⟩
    have h1 := Nat.le_ceil ((864000 : ℝ) / oddEulerTotientProd N₀)
    push_cast; linarith
  obtain ⟨U₀, hU₀_pow, hU₀_N0_cube⟩ :
      ∃ U₀ : ℕ, N₀ ^ K_head ≤ U₀ ∧ (N₀ + 2) ^ 3 ≤ U₀ :=
    ⟨max (N₀ ^ K_head) ((N₀ + 2) ^ 3), le_max_left _ _, le_max_right _ _⟩
  have hVU0_pos : 0 < oddEulerTotientProd U₀ := oddEulerTotientProd_pos U₀
  obtain ⟨C_FL, hC_FL_20k, hC_FL_coarse⟩ :
      ∃ C_FL : ℝ, (20000 : ℝ) ≤ C_FL ∧
        10 * ((4 : ℝ) ^ U₀ * ((U₀ + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / oddEulerTotientProd U₀ ≤ C_FL :=
    ⟨max 20000 (10 * ((4 : ℝ) ^ U₀ * ((U₀ + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / oddEulerTotientProd U₀),
      le_max_left _ _, le_max_right _ _⟩
  have hC_FL_pos : 0 < C_FL := lt_of_lt_of_le (by norm_num) hC_FL_20k
  -- Prove the coupled real-level 1-step Buchstab contraction bound by strong induction on `u`:
  have hmain : ∀ u : ℕ, 3 ≤ u →
      (∀ D_r : ℝ, (u : ℝ) ^ (2 : ℕ) ≤ D_r →
        rosserPreSieveSignedErrorReal false u D_r ≤
          C_FL * buchstabWeightFalse (Real.log D_r / Real.log (u : ℝ)) *
            oddEulerTotientProd u) ∧
      (∀ D_r : ℝ, (u : ℝ) ≤ D_r →
        rosserPreSieveSignedErrorReal true u D_r ≤
          C_FL * buchstabWeightTrue (Real.log D_r / Real.log (u : ℝ)) *
            oddEulerTotientProd u) := by
    intro u
    induction u using Nat.strong_induction_on with
    | h u ih =>
      intro hu3
      have hu_r3 : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
      have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
      have hU_log_gt1 : 1 < Real.log (u : ℝ) := one_lt_log_of_ge_three hu3
      have hU_log_pos : 0 < Real.log (u : ℝ) := lt_trans zero_lt_one hU_log_gt1
      by_cases hu_small : u < U₀
      · -- Base regime `3 ≤ u < U₀`: immediate from `rosserPreSieveSignedErrorReal_le_coarse`!
        have hcoarse_base : ∀ D_r : ℝ, (u : ℝ) ≤ D_r →
            rosserPreSieveSignedErrorReal false u D_r ≤
              (C_FL / 10) * Real.exp (-(Real.log D_r / Real.log (u : ℝ))) *
                oddEulerTotientProd u ∧
            rosserPreSieveSignedErrorReal true u D_r ≤
              (C_FL / 10) * Real.exp (-(Real.log D_r / Real.log (u : ℝ))) *
                oddEulerTotientProd u := by
          intro D_r hDr_ge_u
          have hDr_pos : 0 < D_r := lt_of_lt_of_le hu_pos hDr_ge_u
          set s := Real.log D_r / Real.log (u : ℝ)
          have hs1 : 1 ≤ s := (one_le_div hU_log_pos).mpr (Real.log_le_log hu_pos hDr_ge_u)
          have hs_le_logD : s ≤ Real.log D_r := by
            have : s * 1 ≤ s * Real.log (u : ℝ) :=
              mul_le_mul_of_nonneg_left hU_log_gt1.le (by linarith)
            have hmul : s * Real.log (u : ℝ) = Real.log D_r := div_mul_cancel₀ _ hU_log_pos.ne'
            linarith
          have hinv_Dr : 1 / D_r ≤ Real.exp (-s) := by
            rw [← Real.exp_log hDr_pos, one_div, ← Real.exp_neg]
            exact Real.exp_le_exp.mpr (neg_le_neg hs_le_logD)
          have hBu_le : (4 : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (3 : ℕ) ≤
              (4 : ℝ) ^ U₀ * ((U₀ + 1 : ℕ) : ℝ) ^ (3 : ℕ) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hu_small.le)
              (pow_le_pow_left₀ (Nat.cast_nonneg _)
                (by exact_mod_cast (show u + 1 ≤ U₀ + 1 by omega)) 3)
              (by positivity) (by positivity)
          have hVu_ge : oddEulerTotientProd U₀ ≤ oddEulerTotientProd u :=
            oddEulerTotientProd_anti hu_small.le
          have hB_CFL : (4 : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (3 : ℕ) ≤
              (C_FL / 10) * oddEulerTotientProd u := by
            have h1 : (4 : ℝ) ^ U₀ * ((U₀ + 1 : ℕ) : ℝ) ^ (3 : ℕ) ≤
                (C_FL / 10) * oddEulerTotientProd U₀ := by
              have hm := mul_le_mul_of_nonneg_right hC_FL_coarse hVU0_pos.le
              rw [div_mul_cancel₀ _ hVU0_pos.ne'] at hm
              linarith
            exact hBu_le.trans (h1.trans (mul_le_mul_of_nonneg_left hVu_ge (by positivity)))
          have hbound_common :
              ((4 : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (3 : ℕ)) / D_r ≤
                (C_FL / 10) * Real.exp (-s) * oddEulerTotientProd u := by
            rw [div_eq_mul_one_div]
            calc ((4 : ℝ) ^ u * ((u + 1 : ℕ) : ℝ) ^ (3 : ℕ)) * (1 / D_r)
                ≤ ((C_FL / 10) * oddEulerTotientProd u) * Real.exp (-s) :=
                  mul_le_mul hB_CFL hinv_Dr (div_nonneg zero_le_one hDr_pos.le)
                    (mul_nonneg (div_nonneg hC_FL_pos.le (by norm_num)) (oddEulerTotientProd_pos u).le)
              _ = (C_FL / 10) * Real.exp (-s) * oddEulerTotientProd u := by ring
          exact ⟨(rosserPreSieveSignedErrorReal_le_coarse u hDr_pos false).trans hbound_common,
            (rosserPreSieveSignedErrorReal_le_coarse u hDr_pos true).trans hbound_common⟩
        refine ⟨fun D_r hDr => ?_, fun D_r hDr => ?_⟩
        · have hu_le_sq : (u : ℝ) ≤ (u : ℝ) ^ (2 : ℕ) := by nlinarith [hu_r3]
          have h := (hcoarse_base D_r (hu_le_sq.trans hDr)).1
          unfold buchstabWeightFalse
          have hVU : 0 ≤ Real.exp (-(Real.log D_r / Real.log (u : ℝ))) * oddEulerTotientProd u :=
            mul_nonneg (Real.exp_pos _).le (oddEulerTotientProd_pos u).le
          have h0 := mul_nonneg hC_FL_pos.le hVU
          linarith only [h, h0]
        · have h := (hcoarse_base D_r hDr).2
          have hs1 : 1 ≤ Real.log D_r / Real.log (u : ℝ) :=
            (one_le_div hU_log_pos).mpr (Real.log_le_log hu_pos hDr)
          have hw := buchstabWeight_exp_bounds.1 hs1
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C_FL / 10))
            (oddEulerTotientProd_pos u).le
          linarith [h, hm]
      · -- Main inductive step `U₀ ≤ u`:
        have hu_ge_U₀ : U₀ ≤ u := not_lt.mp hu_small
        have hN₀_lt_u : N₀ < u := by
          have hc : (N₀ + 2) ^ 3 ≤ u := hU₀_N0_cube.trans hu_ge_U₀
          have hle : N₀ + 2 ≤ (N₀ + 2) ^ 3 := by
            have h1 : 1 ≤ (N₀ + 2) ^ 2 := Nat.one_le_pow 2 (N₀ + 2) (by omega)
            calc N₀ + 2 = (N₀ + 2) * 1 := (mul_one _).symm
              _ ≤ (N₀ + 2) * (N₀ + 2) ^ 2 := Nat.mul_le_mul_left _ h1
              _ = (N₀ + 2) ^ 3 := by ring
          omega
        have hlog_N₀_gt1 : 1 < Real.log (N₀ : ℝ) := one_lt_log_of_ge_three hN₀_3
        have hlog_N₀_pos : 0 < Real.log (N₀ : ℝ) := lt_trans zero_lt_one hlog_N₀_gt1
        set U_log : ℝ := Real.log (u : ℝ)
        set t_head : ℝ := U_log / Real.log (N₀ : ℝ)
        have ht_ge_K : (K_head : ℝ) ≤ t_head := by
          rw [le_div_iff₀ hlog_N₀_pos]
          have hpow_r : ((N₀ : ℝ)) ^ K_head ≤ (u : ℝ) := by
            exact_mod_cast (hU₀_pow.trans hu_ge_U₀)
          have hlog_pow := Real.log_le_log (by positivity) hpow_r
          rwa [Real.log_pow] at hlog_pow
        have ht_ge10 : (10 : ℝ) ≤ t_head :=
          (by exact_mod_cast hK_ge10 : (10 : ℝ) ≤ (K_head : ℝ)).trans ht_ge_K
        -- Common small-head estimate (`p < N₀`, valid for both `b = false` and `b = true`):
        have hhead_exp_Vu : 20 * Real.exp (-(t_head / 2)) ≤ (1 / 100 : ℝ) * oddEulerTotientProd u := by
          have hVu_pos : 0 < oddEulerTotientProd u := oddEulerTotientProd_pos u
          have hmert_N₀ := (hmertens le_rfl hN₀_lt_u.le).2
          have hrp_le_sq : t_head ^ (1 + (1 / 500 : ℝ)) ≤ t_head ^ (2 : ℕ) := by
            rw [← Real.rpow_natCast t_head 2]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hV_inv : oddEulerTotientProd N₀ ≤ 2 * t_head ^ (2 : ℕ) * oddEulerTotientProd u := by
            have h1 := (div_le_iff₀ hVu_pos).mp hmert_N₀
            have h2 : (201 / 200 : ℝ) * t_head ^ (1 + (1 / 500 : ℝ)) ≤ 2 * t_head ^ (2 : ℕ) := by
              nlinarith [hrp_le_sq, sq_nonneg t_head]
            exact h1.trans (mul_le_mul_of_nonneg_right h2 hVu_pos.le)
          have hexp_cube : (t_head / 6) ^ (3 : ℕ) ≤ Real.exp (t_head / 2) := by
            have h1 : t_head / 6 ≤ Real.exp (t_head / 6) := by
              have := Real.add_one_le_exp (t_head / 6); linarith
            calc (t_head / 6) ^ (3 : ℕ) ≤ (Real.exp (t_head / 6)) ^ (3 : ℕ) :=
                  pow_le_pow_left₀ (by linarith) h1 3
              _ = Real.exp (t_head / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hexp_neg : Real.exp (-(t_head / 2)) ≤ 216 / t_head ^ (3 : ℕ) := by
            have ht_pos : 0 < t_head := by linarith
            rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos ht_pos 3)]
            have : (t_head / 6) ^ (3 : ℕ) = t_head ^ (3 : ℕ) / 216 := by ring
            rw [this] at hexp_cube
            linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 216)).mp hexp_cube]
          have ht_pos : 0 < t_head := by linarith
          have hK_pos : (0 : ℝ) < (K_head : ℝ) := by exact_mod_cast (show 0 < K_head by omega)
          calc 20 * Real.exp (-(t_head / 2))
              ≤ 20 * (216 / t_head ^ (3 : ℕ)) := mul_le_mul_of_nonneg_left hexp_neg (by norm_num)
            _ = (4320 / t_head) / t_head ^ (2 : ℕ) := by
                field_simp [ht_pos.ne']; ring
            _ ≤ (4320 / (K_head : ℝ)) / t_head ^ (2 : ℕ) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_left (by norm_num) hK_pos ht_ge_K
            _ ≤ (oddEulerTotientProd N₀ / 200) / t_head ^ (2 : ℕ) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                rw [div_le_div_iff₀ hK_pos (by norm_num)]
                have hm := (div_le_iff₀ hVN0_pos).mp hK_bound
                linarith
            _ ≤ ((2 * t_head ^ (2 : ℕ) * oddEulerTotientProd u) / 200) / t_head ^ (2 : ℕ) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                exact div_le_div_of_nonneg_right hV_inv (by norm_num)
            _ = (1 / 100 : ℝ) * oddEulerTotientProd u := by
                field_simp [ht_pos.ne']; ring
        have hsum_head_V_le1 :
            (∑ p ∈ (oddPrimesBelow u).filter (fun p => p < N₀),
              (1 / (p.totient : ℝ)) * oddEulerTotientProd p) ≤ 1 := by
          have hsub : (oddPrimesBelow u).filter (fun p => p < N₀) ⊆
              (oddPrimesBelow N₀).filter (fun p => 3 ≤ p) := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hp_u, hp_lt⟩
            rcases Finset.mem_filter.mp hp_u with ⟨hp_ico, hp_pr⟩
            have hp3 := (Finset.mem_Ico.mp hp_ico).1
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3, hp_lt⟩, hp_pr⟩, hp3⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (by positivity) (oddEulerTotientProd_pos _).le).trans ?_
          rw [sum_oddPrimes_Ico_div_totient_mul_eulerProd_eq_sub hN₀_3]
          linarith [oddEulerTotientProd_le_one 3, oddEulerTotientProd_pos N₀]
        refine ⟨fun D_r hDr_sq =>
          buchstab_case_false hN₀_3 hN₀_lt_u hC_FL_pos (fun _ _ hw hv => hmertens hw hv)
            ht_ge10 hhead_exp_Vu hsum_head_V_le1
            (fun p hpu hp3 D hD => (ih p hpu hp3).2 D hD) hDr_sq, ?_⟩
        · -- =====================================================================
          -- Case B: `b = true`, `(u : ℝ) ≤ D_r` (`s ≥ 1`)
          -- =====================================================================
          intro D_r hDr_u
          have hDr_pos : 0 < D_r := lt_of_lt_of_le hu_pos hDr_u
          set S : ℝ := Real.log D_r
          set s : ℝ := S / U_log
          have hs_ge1 : 1 ≤ s := (one_le_div hU_log_pos).mpr (Real.log_le_log hu_pos hDr_u)
          have hS_pos : 0 < S := by
            have := mul_pos (lt_of_lt_of_le zero_lt_one hs_ge1) hU_log_pos
            rwa [div_mul_cancel₀ _ hU_log_pos.ne'] at this
          rw [(rosserPreSieveSignedErrorReal_buchstab_identities u D_r).2.2.2]
          -- Apply `ih` to every `p ∈ oddPrimesBelow u` with `(p : ℝ)^3 ≤ D_r`:
          have hih_p : ∀ p ∈ (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r),
              rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ)) ≤
                C_FL * Real.exp (1 - S / Real.log (p : ℝ)) * oddEulerTotientProd p := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hp_u, hp_cube⟩
            rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hp_u).1 with ⟨hp3, hpu⟩
            have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
            have hp_sq_div : (p : ℝ) ^ (2 : ℕ) ≤ D_r / (p : ℝ) := by
              rw [le_div_iff₀ hp_pos]
              calc (p : ℝ) ^ (2 : ℕ) * (p : ℝ) = (p : ℝ) ^ (3 : ℕ) := by ring
                _ ≤ D_r := hp_cube
            have hlog_div : Real.log (D_r / (p : ℝ)) / Real.log (p : ℝ) =
                S / Real.log (p : ℝ) - 1 := by
              have hlp_pos : 0 < Real.log (p : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_three hp3)
              rw [Real.log_div hDr_pos.ne' hp_pos.ne', sub_div, div_self hlp_pos.ne']
            have h := (ih p hpu hp3).1 (D_r / (p : ℝ)) hp_sq_div
            unfold buchstabWeightFalse at h
            rw [hlog_div] at h
            have hneg : -(S / Real.log (p : ℝ) - 1) = 1 - S / Real.log (p : ℝ) := by ring
            rwa [hneg] at h
          -- Small-head bound (`p < N₀`, `(p : ℝ)^3 ≤ D_r`):
          have hhead_true :
              (∑ p ∈ ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                  (fun p => p < N₀),
                (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) ≤
              C_FL * ((1 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by
            have hpt : ∀ p ∈ ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                (fun p => p < N₀),
                (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ)) ≤
                  ((1 / (p.totient : ℝ)) * oddEulerTotientProd p) *
                    (C_FL * (20 * buchstabWeightTrue s * Real.exp (-(t_head / 2)))) := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp_f, hp_lt⟩
              have hp_u := (Finset.mem_filter.mp hp_f).1
              have hp3 : 3 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_u).1).1
              have hlp_pos : 0 < Real.log (p : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_three hp3)
              have hlp_le : Real.log (p : ℝ) ≤ Real.log (N₀ : ℝ) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hp_lt.le)
              have hratio_ge : t_head ≤ U_log / Real.log (p : ℝ) :=
                div_le_div_of_nonneg_left hU_log_pos.le hlp_pos hlp_le
              have hyp_eq : S / Real.log (p : ℝ) = s * (U_log / Real.log (p : ℝ)) := by
                dsimp [s]; field_simp [hU_log_pos.ne', hlp_pos.ne']
              have hyp_lo : s + 1 + t_head / 2 ≤ S / Real.log (p : ℝ) := by
                rw [hyp_eq]
                have hm1 := mul_le_mul_of_nonneg_left (ht_ge10.trans hratio_ge)
                  (by linarith only [hs_ge1] : 0 ≤ s)
                have hm2 := mul_le_mul hs_ge1 hratio_ge
                  (by linarith only [ht_ge10]) (by linarith only [hs_ge1])
                linarith only [hm1, hm2, hs_ge1, ht_ge10]
              have hexp_le : Real.exp (1 - S / Real.log (p : ℝ)) ≤
                  20 * buchstabWeightTrue s * Real.exp (-(t_head / 2)) := by
                have h1 : Real.exp (1 - S / Real.log (p : ℝ)) ≤ Real.exp (-s - (t_head / 2)) :=
                  Real.exp_le_exp.mpr (by linarith)
                have hrw_e : Real.exp (-s - (t_head / 2)) =
                    Real.exp (-s) * Real.exp (-(t_head / 2)) := by
                  rw [← Real.exp_add]; rfl
                rw [hrw_e] at h1
                have h2 := buchstabWeight_exp_bounds.1 hs_ge1
                have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(t_head / 2))).le
                have hw_pos := buchstabWeightTrue_pos (lt_of_lt_of_le zero_lt_one hs_ge1)
                linarith [h1, hm, mul_pos hw_pos (Real.exp_pos (-(t_head / 2)))]
              calc (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))
                  ≤ (1 / (p.totient : ℝ)) *
                      (C_FL * Real.exp (1 - S / Real.log (p : ℝ)) * oddEulerTotientProd p) :=
                    mul_le_mul_of_nonneg_left (hih_p p hp_f) (by positivity)
                _ ≤ (1 / (p.totient : ℝ)) *
                      (C_FL * (20 * buchstabWeightTrue s * Real.exp (-(t_head / 2))) *
                        oddEulerTotientProd p) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hexp_le hC_FL_pos.le) (oddEulerTotientProd_pos p).le
                _ = ((1 / (p.totient : ℝ)) * oddEulerTotientProd p) *
                      (C_FL * (20 * buchstabWeightTrue s * Real.exp (-(t_head / 2)))) := by ring
            refine (Finset.sum_le_sum hpt).trans ?_
            rw [← Finset.sum_mul]
            have hsub_head : ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                (fun p => p < N₀) ⊆ (oddPrimesBelow u).filter (fun p => p < N₀) := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp1).1, hp2⟩
            have hsum_sub := (Finset.sum_le_sum_of_subset_of_nonneg hsub_head fun _ _ _ =>
              mul_nonneg (by positivity) (oddEulerTotientProd_pos _).le).trans hsum_head_V_le1
            have hw_pos := buchstabWeightTrue_pos (lt_of_lt_of_le zero_lt_one hs_ge1)
            have h1 := mul_le_mul_of_nonneg_right hsum_sub
              (by positivity : 0 ≤ C_FL * (20 * buchstabWeightTrue s * Real.exp (-(t_head / 2))))
            rw [one_mul] at h1
            refine h1.trans ?_
            have hm := mul_le_mul_of_nonneg_left hhead_exp_Vu (mul_nonneg hC_FL_pos.le hw_pos.le)
            linarith [hm]
          -- Split Case B into Subcase B1 (`(u : ℝ)^3 ≤ D_r`, `s ≥ 3`) and Subcase B2 (`D_r < (u : ℝ)^3`, `1 ≤ s < 3`):
          by_cases hDr_cube : (u : ℝ) ^ (3 : ℕ) ≤ D_r
          · -- Subcase B1: `(u : ℝ)^3 ≤ D_r` (`s ≥ 3`):
            have hs_ge3 : 3 ≤ s := by
              dsimp [s, S, U_log]
              rw [le_div_iff₀ hU_log_pos]
              have hlog := Real.log_le_log (by positivity) hDr_cube
              rwa [Real.log_pow, Nat.cast_ofNat] at hlog
            have hfilt_all : (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r) =
                oddPrimesBelow u := by
              refine Finset.filter_true_of_mem fun p hp => ?_
              have hpu : p < u := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
              exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpu.le) 3).trans hDr_cube
            have hfilt_emp : (oddPrimesBelow u).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D_r)) = ∅ := by
              ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
              intro hp
              have hpu : p < u := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
              exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpu.le) 3).trans hDr_cube
            rw [hfilt_emp, Finset.sum_empty, add_zero]
            have hsplit_B1 :
                (∑ p ∈ (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) =
                (∑ p ∈ ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                    (fun p => p < N₀),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) +
                (∑ p ∈ (oddPrimesBelow u).filter (fun p => N₀ ≤ p),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) := by
              rw [← Finset.sum_filter_add_sum_filter_not
                ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)) (fun p => p < N₀)]
              congr 1; rw [hfilt_all]; congr 1; ext p; simp only [Finset.mem_filter, not_lt]
            rw [hsplit_B1]
            have htail_B1 :
                (∑ p ∈ (oddPrimesBelow u).filter (fun p => N₀ ≤ p),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) ≤
                C_FL * ((90 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by
              set fB : ℕ → ℝ := fun m => Real.exp (1 - S / Real.log (m : ℝ))
              have hu_sub : u - 1 + 1 = u := by omega
              have hN0_le_um1 : N₀ ≤ u - 1 := by omega
              have hpt : ∀ p ∈ (oddPrimesBelow u).filter (fun p => N₀ ≤ p),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ)) ≤
                    C_FL * ((1 / (p.totient : ℝ)) * oddEulerTotientProd p * fB p) := by
                intro p hp
                have hp_f : p ∈ (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r) := by
                  rw [hfilt_all]; exact (Finset.mem_filter.mp hp).1
                calc (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))
                    ≤ (1 / (p.totient : ℝ)) * (C_FL * fB p * oddEulerTotientProd p) :=
                      mul_le_mul_of_nonneg_left (hih_p p hp_f) (by positivity)
                  _ = C_FL * ((1 / (p.totient : ℝ)) * oddEulerTotientProd p * fB p) := by ring
              refine (Finset.sum_le_sum hpt).trans ?_
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ hC_FL_pos.le
              conv_lhs => rw [← hu_sub]
              rw [sum_oddPrimes_Icc_weighted_eq_abel fB hN0_le_um1, hu_sub]
              have hVu_pos : 0 < oddEulerTotientProd u := oddEulerTotientProd_pos u
              set JB : ℕ → ℝ := fun m => buchstabAntiderivExp s s (S / Real.log (m : ℝ))
              have hstep_m : ∀ m ∈ Finset.Icc N₀ (u - 1),
                  oddEulerTotientProd (m + 1) * (fB (m + 1) - fB m) ≤
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) * (JB (m + 1) - JB m) := by
                intro m hm
                rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
                have hm1_gt1 : (1 : ℝ) < (m : ℝ) := by
                  have : 3 ≤ m := hN₀_3.trans hm_lo
                  exact_mod_cast (show 1 < m by omega)
                have hm_lt_succ : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
                have hm1_le_u : m + 1 ≤ u := by omega
                have hy_b_ge : s ≤ S / Real.log ((m + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_left hS_pos.le
                    (Real.log_pos (lt_trans hm1_gt1 hm_lt_succ))
                    (Real.log_le_log (by positivity) (by exact_mod_cast hm1_le_u))
                have hmert_m := (hmertens (by omega : N₀ ≤ m + 1) hm1_le_u).2
                have hc_le : oddEulerTotientProd (m + 1) / ((201 / 200 : ℝ) * oddEulerTotientProd u) ≤
                    (U_log / Real.log ((m + 1 : ℕ) : ℝ)) ^ (1 + buchstabEpsM) := by
                  rw [div_le_iff₀ (by positivity)]
                  unfold buchstabEpsM
                  have := (div_le_iff₀ hVu_pos).mp hmert_m
                  linarith
                have hmvt := mvt_step_buchstabExp hS_pos hU_log_pos (by linarith : 1 ≤ s)
                  hm1_gt1 hm_lt_succ hy_b_ge hc_le
                dsimp only [] at hmvt
                have hmul := mul_le_mul_of_nonneg_left hmvt
                  (by positivity : 0 ≤ (201 / 200 : ℝ) * oddEulerTotientProd u)
                have hcancel :
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) *
                      ((oddEulerTotientProd (m + 1) / ((201 / 200 : ℝ) * oddEulerTotientProd u)) *
                        (fB (m + 1) - fB m)) =
                    oddEulerTotientProd (m + 1) * (fB (m + 1) - fB m) := by
                  field_simp [hVu_pos.ne']
                dsimp [fB, JB, s] at hcancel ⊢
                rwa [hcancel] at hmul
              have hsum_m :
                  (∑ m ∈ Finset.Icc N₀ (u - 1), oddEulerTotientProd (m + 1) * (fB (m + 1) - fB m)) ≤
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) * (JB u - JB N₀) := by
                refine (Finset.sum_le_sum hstep_m).trans ?_
                rw [← Finset.mul_sum, sum_Icc_succ_sub JB hN0_le_um1, hu_sub]
              have hN0_cancel :
                  oddEulerTotientProd N₀ * fB N₀ ≤
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) * JB N₀ := by
                have hyN0_eq : S / Real.log (N₀ : ℝ) = s * t_head := by
                  dsimp [s, t_head]; field_simp [hU_log_pos.ne', hlog_N₀_pos.ne']
                have hys : (S / Real.log (N₀ : ℝ)) / s = t_head := by
                  rw [hyN0_eq, mul_div_cancel_left₀ _ (by linarith : s ≠ 0)]
                have hJBN0_ge : t_head ^ (1 + buchstabEpsM) * fB N₀ ≤ JB N₀ := by
                  dsimp [JB, fB]; unfold buchstabAntiderivExp; rw [hys]
                  have hnn : 0 ≤ ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
                      (s / s) ^ buchstabEpsM *
                      Real.exp (1 - s - (1 - buchstabEpsM) * (S / Real.log (N₀ : ℝ) - s)) := by
                    have : 0 < 1 - buchstabEpsM := by unfold buchstabEpsM; norm_num
                    have : 0 < 1 + buchstabEpsM := by unfold buchstabEpsM; norm_num
                    positivity
                  linarith [hnn]
                have hmert_N₀ := (div_le_iff₀ hVu_pos).mp (hmertens le_rfl hN₀_lt_u.le).2
                calc oddEulerTotientProd N₀ * fB N₀
                    ≤ ((201 / 200 : ℝ) * t_head ^ (1 + (1 / 500 : ℝ)) * oddEulerTotientProd u) * fB N₀ :=
                      mul_le_mul_of_nonneg_right hmert_N₀ (Real.exp_pos _).le
                  _ = ((201 / 200 : ℝ) * oddEulerTotientProd u) * (t_head ^ (1 + buchstabEpsM) * fB N₀) := by
                      unfold buchstabEpsM; ring
                  _ ≤ ((201 / 200 : ℝ) * oddEulerTotientProd u) * JB N₀ :=
                      mul_le_mul_of_nonneg_left hJBN0_ge (by positivity)
              have hJBu_eq : JB u = (1 + 501 / (499 * s)) * Real.exp (1 - s) := by
                dsimp [JB, s, U_log]; unfold buchstabAntiderivExp buchstabEpsM
                have hss : (S / Real.log (u : ℝ)) / (S / Real.log (u : ℝ)) = 1 :=
                  div_self (by dsimp [s, U_log] at hs_ge3; linarith)
                rw [hss, Real.one_rpow, Real.one_rpow, sub_self, mul_zero, sub_zero]; ring
              have hfBu_eq : fB u = Real.exp (1 - s) := by dsimp [fB, s, U_log]
              have hws_eq : buchstabWeightTrue s =
                  (23 / 20 : ℝ) * ((Real.exp 1 / 3) * Real.exp (-s)) :=
                buchstabWeightTrue_eq_exp_of_ge_three hs_ge3
              have hexp_1s : Real.exp (1 - s) = (60 / 23 : ℝ) * buchstabWeightTrue s := by
                rw [hws_eq]
                have : Real.exp (1 - s) = Real.exp 1 * Real.exp (-s) := by
                  rw [← Real.exp_add]; rfl
                rw [this]; ring
              have hs_inv : 501 / (499 * s) ≤ 501 / (499 * 3) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hs_ge3])
              have htop_B1 :
                  (201 / 200 : ℝ) * JB u - fB u ≤ (90 / 100 : ℝ) * buchstabWeightTrue s := by
                rw [hJBu_eq, hfBu_eq, hexp_1s]
                have hw_pos := buchstabWeightTrue_pos (by linarith only [hs_ge3] : 0 < s)
                have hcoef : ((201 / 200 : ℝ) * (1 + 501 / (499 * s)) - 1) * (60 / 23) ≤ 90 / 100 := by
                  linarith only [hs_inv]
                have hm := mul_le_mul_of_nonneg_right hcoef hw_pos.le
                linarith only [hm]
              have htop_Vu := mul_le_mul_of_nonneg_left htop_B1 hVu_pos.le
              linarith only [hsum_m, hN0_cancel, htop_Vu]
            have hWU : 0 ≤ buchstabWeightTrue s * oddEulerTotientProd u :=
              mul_nonneg (buchstabWeightTrue_pos (by linarith)).le (oddEulerTotientProd_pos u).le
            have h0 := mul_nonneg hC_FL_pos.le hWU
            linarith only [hhead_true, htail_B1, h0]
          · -- Subcase B2: `D_r < (u : ℝ)^3` (`1 ≤ s < 3`):
            have hDr_lt_cube : D_r < (u : ℝ) ^ (3 : ℕ) := not_le.mp hDr_cube
            have hs_lt3 : s < 3 := by
              by_contra hge3
              have hs3 : 3 ≤ s := not_lt.mp hge3
              have h1 : 3 * U_log ≤ S := (le_div_iff₀ hU_log_pos).mp hs3
              have h2 : Real.log ((u : ℝ) ^ (3 : ℕ)) ≤ Real.log D_r := by
                rw [Real.log_pow, Nat.cast_ofNat]; exact h1
              have h3 := (Real.log_le_log_iff (by positivity) hDr_pos).mp h2
              linarith
            have hws_low : buchstabWeightTrue s = (23 / 20 : ℝ) * (Real.exp (-2) / s) := by
              unfold buchstabWeightTrue; rw [ite_true_p50 hs_lt3.le]
            set M_cut : ℕ := ⌊D_r ^ (1 / 3 : ℝ)⌋₊
            have hM_ge_N02 : N₀ + 2 ≤ M_cut := by
              refine Nat.le_floor ?_
              have h1 : (((N₀ + 2) ^ 3 : ℕ) : ℝ) ≤ D_r :=
                (by exact_mod_cast (hU₀_N0_cube.trans hu_ge_U₀) : (((N₀ + 2) ^ 3 : ℕ) : ℝ) ≤ (u : ℝ)).trans hDr_u
              have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
              have h3 : (((N₀ + 2) ^ 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) = ((N₀ + 2 : ℕ) : ℝ) := by
                push_cast
                rw [← Real.rpow_natCast ((N₀ : ℝ) + 2) 3, ← Real.rpow_mul (by positivity)]
                norm_num
              rwa [h3] at h2
            have hM_ge_10k : 10000 ≤ M_cut := by omega
            have hM_lt_u : M_cut < u := by
              have hfl : (M_cut : ℝ) ≤ D_r ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
              have hlt : D_r ^ (1 / 3 : ℝ) < (u : ℝ) := by
                have h2 := Real.rpow_lt_rpow hDr_pos.le hDr_lt_cube (by norm_num : (0 : ℝ) < 1 / 3)
                have h3 : ((u : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (u : ℝ) := by
                  rw [← Real.rpow_natCast (u : ℝ) 3, ← Real.rpow_mul hu_pos.le]
                  norm_num
                rwa [h3] at h2
              exact_mod_cast lt_of_le_of_lt hfl hlt
            have hcube_iff : ∀ p : ℕ, (p : ℝ) ^ (3 : ℕ) ≤ D_r ↔ p ≤ M_cut := by
              intro p
              constructor
              · intro hpc
                refine Nat.le_floor ?_
                have h1 := Real.rpow_le_rpow (by positivity) hpc (by norm_num : (0 : ℝ) ≤ 1 / 3)
                have h2 : ((p : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (p : ℝ) := by
                  rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p)]
                  norm_num
                rwa [h2] at h1
              · intro hpM
                have h1 : (p : ℝ) ≤ D_r ^ (1 / 3 : ℝ) :=
                  (by exact_mod_cast hpM : (p : ℝ) ≤ (M_cut : ℝ)).trans (Nat.floor_le (by positivity))
                calc (p : ℝ) ^ (3 : ℕ) ≤ (D_r ^ (1 / 3 : ℝ)) ^ (3 : ℕ) :=
                      pow_le_pow_left₀ (Nat.cast_nonneg p) h1 3
                  _ = D_r := by
                      rw [← Real.rpow_natCast (D_r ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hDr_pos.le]
                      norm_num
            -- `y_low = S / Real.log M_cut ∈ [3, 3003 / 1000]`:
            have hlogM_gt1 : 1 < Real.log (M_cut : ℝ) :=
              one_lt_log_of_ge_three (by omega : 3 ≤ M_cut)
            have hlogM_pos : 0 < Real.log (M_cut : ℝ) := lt_trans zero_lt_one hlogM_gt1
            set y_low : ℝ := S / Real.log (M_cut : ℝ)
            have hy_low_ge3 : 3 ≤ y_low := by
              dsimp [y_low]
              rw [le_div_iff₀ hlogM_pos]
              have h1 : (M_cut : ℝ) ≤ D_r ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
              have h2 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) h1
              rw [Real.log_rpow hDr_pos] at h2
              dsimp [S]; linarith
            have hy_low_hi : y_low ≤ 3003 / 1000 := by
              dsimp [y_low]
              rw [div_le_iff₀ hlogM_pos]
              have hfl : D_r ^ (1 / 3 : ℝ) < (M_cut : ℝ) + 1 := Nat.lt_floor_add_one _
              have hM_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr (by omega)
              have hrw : (M_cut : ℝ) + 1 = (M_cut : ℝ) * (1 + 1 / (M_cut : ℝ)) := by
                field_simp [hM_pos.ne']
              have hlog1 := Real.log_le_log (Real.rpow_pos_of_pos hDr_pos _) hfl.le
              rw [Real.log_rpow hDr_pos, hrw,
                Real.log_mul hM_pos.ne' (by positivity)] at hlog1
              have hlog2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (M_cut : ℝ))
              have hinv_M : 1 / (M_cut : ℝ) ≤ (1 / 1000 : ℝ) * Real.log (M_cut : ℝ) := by
                have h10k : (10000 : ℝ) ≤ (M_cut : ℝ) := by exact_mod_cast hM_ge_10k
                have h1 : 1 / (M_cut : ℝ) ≤ 1 / 10000 :=
                  div_le_div_of_nonneg_left zero_le_one (by norm_num) h10k
                linarith only [h1, hlogM_gt1]
              dsimp [S]; linarith only [hlog1, hlog2, hinv_M]
            -- Useful ratios and bounds at `M_cut`:
            have hVu_pos : 0 < oddEulerTotientProd u := oddEulerTotientProd_pos u
            have hys_ratio : U_log / Real.log (M_cut : ℝ) = y_low / s := by
              dsimp [y_low, s]; field_simp [hS_pos.ne', hU_log_pos.ne', hlogM_pos.ne']
            have hys_ge1 : 1 ≤ y_low / s :=
              (one_le_div (by linarith only [hs_ge1])).mpr (by linarith only [hs_lt3, hy_low_ge3])
            have hys_le4 : y_low / s ≤ 4 := by
              calc y_low / s ≤ (3003 / 1000 : ℝ) / 1 :=
                    div_le_div₀ (by norm_num) hy_low_hi zero_lt_one hs_ge1
                _ ≤ 4 := by norm_num
            have hys_rp_hi : (y_low / s) ^ buchstabEpsM ≤ (500 / 499 : ℝ) ^ (2 : ℕ) :=
              (Real.rpow_le_rpow (by linarith only [hys_ge1]) hys_le4 (by unfold buchstabEpsM; norm_num)).trans
                rpow_four_epsM_le
            have hys_rp_ge1 : 1 ≤ (y_low / s) ^ buchstabEpsM :=
              Real.one_le_rpow hys_ge1 (by unfold buchstabEpsM; norm_num)
            have hVM_le_5Vu : oddEulerTotientProd M_cut ≤ 5 * oddEulerTotientProd u := by
              have hmM := (div_le_iff₀ hVu_pos).mp
                (hmertens (by omega : N₀ ≤ M_cut) hM_lt_u.le).2
              rw [hys_ratio] at hmM
              have hrp_split : (y_low / s) ^ (1 + (1 / 500 : ℝ)) =
                  (y_low / s) * (y_low / s) ^ buchstabEpsM := by
                unfold buchstabEpsM
                have hpos : 0 < y_low / s := by linarith only [hys_ge1]
                calc (y_low / s) ^ (1 + (1 / 500 : ℝ))
                    = (y_low / s) ^ (1 : ℝ) * (y_low / s) ^ (1 / 500 : ℝ) :=
                      Real.rpow_add hpos 1 (1 / 500)
                  _ = (y_low / s) * (y_low / s) ^ (1 / 500 : ℝ) := by rw [Real.rpow_one]
              rw [hrp_split] at hmM
              have hprod4 : (201 / 200 : ℝ) * ((y_low / s) * (y_low / s) ^ buchstabEpsM) ≤ 5 := by
                have hm := mul_le_mul hys_le4 hys_rp_hi (by linarith only [hys_rp_ge1]) (by norm_num)
                linarith only [hm]
              exact hmM.trans (mul_le_mul_of_nonneg_right hprod4 hVu_pos.le)
            have hexp_m2_ge : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
              have h1 : Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) := by
                rw [← Real.exp_nat_mul]; norm_num
              have h2 : Real.exp 2 ≤ 8 := by
                rw [h1]
                exact (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_272_div_100 2).trans
                  (by norm_num)
              have h3 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
              have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-2)).le
              linarith only [h3, hm]
            have hws_ge : (1 / 25 : ℝ) ≤ buchstabWeightTrue s := by
              rw [hws_low]
              have h1 : Real.exp (-2) / 3 ≤ Real.exp (-2) / s :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith only [hs_ge1]) hs_lt3.le
              linarith only [h1, hexp_m2_ge]
            -- (B2.leaf) Leaf sum `¬ ((p : ℝ)^3 ≤ D_r)` (`M_cut + 1 ≤ p < u`):
            have hleaf_B2 :
                (∑ p ∈ (oddPrimesBelow u).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D_r)),
                  (1 / (p.totient : ℝ)) * oddEulerTotientProd p) ≤
                C_FL * ((1 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by
              have hsub_leaf :
                  (oddPrimesBelow u).filter (fun p : ℕ => ¬ ((p : ℝ) ^ (3 : ℕ) ≤ D_r)) ⊆
                    (oddPrimesBelow u).filter (fun p => M_cut + 1 ≤ p) := by
                intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hp_u, hnot⟩
                have hgt : ¬ p ≤ M_cut := fun hle => hnot ((hcube_iff p).mpr hle)
                exact Finset.mem_filter.mpr ⟨hp_u, by omega⟩
              have hsum1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub_leaf fun _ _ _ =>
                mul_nonneg (by positivity) (oddEulerTotientProd_pos _).le).trans_eq
                (sum_oddPrimes_Ico_div_totient_mul_eulerProd_eq_sub (by omega : M_cut + 1 ≤ u))
              have hle_5Vu : oddEulerTotientProd (M_cut + 1) - oddEulerTotientProd u ≤
                  5 * oddEulerTotientProd u := by
                have hanti := oddEulerTotientProd_anti (Nat.le_succ M_cut)
                linarith only [hanti, hVM_le_5Vu, hVu_pos]
              have h5_to_CFL : 5 * oddEulerTotientProd u ≤
                  C_FL * ((1 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by
                have h1 : (5 : ℝ) ≤ 125 * buchstabWeightTrue s := by linarith only [hws_ge]
                have h2 : (125 : ℝ) ≤ C_FL * (1 / 100) := by linarith only [hC_FL_20k]
                have h3 : (5 : ℝ) ≤ C_FL * ((1 / 100) * buchstabWeightTrue s) := by
                  have hm := mul_le_mul_of_nonneg_right h2 (by linarith only [hws_ge])
                  linarith only [h1, hm]
                have hm := mul_le_mul_of_nonneg_right h3 hVu_pos.le
                linarith only [hm]
              exact hsum1.trans (hle_5Vu.trans h5_to_CFL)
            -- Partition the recursive sum `(p : ℝ)^3 ≤ D_r` (`p ≤ M_cut`) into:
            -- (1) `p < N₀`, (2) `N₀ ≤ p ≤ M_cut - 1`, (3) `p = M_cut`:
            have hrec_split :
                (∑ p ∈ (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) =
                (∑ p ∈ ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                    (fun p => p < N₀),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) +
                (∑ p ∈ (oddPrimesBelow ((M_cut - 1) + 1)).filter (fun p => N₀ ≤ p),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) +
                (∑ p ∈ ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                    (fun p => p = M_cut),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) := by
              set T_all := (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)
              rw [← Finset.sum_filter_add_sum_filter_not T_all (fun p => p < N₀)]
              set T_ge := T_all.filter (fun p => ¬ p < N₀)
              rw [← Finset.sum_filter_add_sum_filter_not T_ge (fun p => p ≠ M_cut), add_assoc]
              congr 1; congr 1
              · congr 1; ext p
                have hmem_op : ∀ q b : ℕ, q ∈ oddPrimesBelow b ↔ (3 ≤ q ∧ q < b) ∧ Nat.Prime q :=
                  fun q b => by unfold oddPrimesBelow; simp only [Finset.mem_filter, Finset.mem_Ico]
                simp only [T_ge, T_all, Finset.mem_filter, hmem_op, hcube_iff]
                constructor
                · rintro ⟨⟨⟨⟨⟨hp3, _⟩, hp_pr⟩, hpM⟩, hge⟩, hne⟩
                  exact ⟨⟨⟨hp3, by omega⟩, hp_pr⟩, by omega⟩
                · rintro ⟨⟨⟨hp3, hp_lt⟩, hp_pr⟩, hge⟩
                  exact ⟨⟨⟨⟨⟨hp3, by omega⟩, hp_pr⟩, by omega⟩, by omega⟩, by omega⟩
              · congr 1; ext p
                simp only [T_ge, T_all, Finset.mem_filter]
                constructor
                · rintro ⟨⟨hp_f, hge⟩, hnot_ne⟩
                  exact ⟨hp_f, Classical.not_not.mp hnot_ne⟩
                · rintro ⟨hp_f, rfl⟩
                  exact ⟨⟨hp_f, by omega⟩, not_not.mpr rfl⟩
            rw [hrec_split]
            -- (B2.single) Bound single-prime `p = M_cut` piece:
            have hsingle_B2 :
                (∑ p ∈ ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                    (fun p => p = M_cut),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) ≤
                C_FL * ((1 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by
              set T_eq := ((oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r)).filter
                (fun p => p = M_cut)
              have hsub_sing : T_eq ⊆ {M_cut} := by
                intro p hp; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2
              by_cases hmem_M : M_cut ∈ T_eq
              · have hTeq : T_eq = {M_cut} :=
                  Finset.Subset.antisymm hsub_sing (Finset.singleton_subset_iff.mpr hmem_M)
                rw [hTeq, Finset.sum_singleton]
                have hp_f := (Finset.mem_filter.mp hmem_M).1
                have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_f).1).2
                have hih_M := hih_p M_cut hp_f
                have htot_ge : (5000 : ℝ) ≤ (M_cut.totient : ℝ) := by
                  rw [Nat.totient_prime hp_pr]
                  exact_mod_cast (show 5000 ≤ M_cut - 1 by omega)
                have hinv_tot : 1 / (M_cut.totient : ℝ) ≤ 1 / 5000 :=
                  div_le_div_of_nonneg_left zero_le_one (by norm_num) htot_ge
                have hexp_ylow : Real.exp (1 - S / Real.log (M_cut : ℝ)) ≤ Real.exp (-2) :=
                  Real.exp_le_exp.mpr (by dsimp [y_low] at hy_low_ge3; linarith)
                have hexp_to_ws : Real.exp (-2) ≤ 3 * buchstabWeightTrue s := by
                  rw [hws_low]
                  have h1 : Real.exp (-2) / 3 ≤ Real.exp (-2) / s :=
                    div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith) hs_lt3.le
                  linarith [h1, Real.exp_pos (-2)]
                calc (1 / (M_cut.totient : ℝ)) * rosserPreSieveSignedErrorReal false M_cut (D_r / (M_cut : ℝ))
                    ≤ (1 / 5000 : ℝ) * (C_FL * Real.exp (-2) * (5 * oddEulerTotientProd u)) := by
                      refine mul_le_mul hinv_tot ?_
                        (rosserPreSieveSignedErrorReal_buchstab_identities M_cut _).1 (by norm_num)
                      calc rosserPreSieveSignedErrorReal false M_cut (D_r / (M_cut : ℝ))
                          ≤ C_FL * Real.exp (1 - S / Real.log (M_cut : ℝ)) * oddEulerTotientProd M_cut := hih_M
                        _ ≤ (C_FL * Real.exp (-2)) * (5 * oddEulerTotientProd u) :=
                            mul_le_mul (mul_le_mul_of_nonneg_left hexp_ylow hC_FL_pos.le)
                              hVM_le_5Vu (oddEulerTotientProd_pos _).le (by positivity)
                  _ ≤ (1 / 5000 : ℝ) * (C_FL * (3 * buchstabWeightTrue s) * (5 * oddEulerTotientProd u)) := by
                      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                      exact mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hexp_to_ws hC_FL_pos.le) (by positivity)
                  _ = C_FL * ((3 / 1000 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by ring
                  _ ≤ C_FL * ((1 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by
                      have hwU : 0 ≤ buchstabWeightTrue s * oddEulerTotientProd u :=
                        mul_nonneg (by linarith [hws_ge]) hVu_pos.le
                      have h0 := mul_nonneg hC_FL_pos.le hwU
                      linarith only [h0]
              · have hTeq : T_eq = ∅ := by
                  ext p; simp only [Finset.notMem_empty, iff_false]
                  intro hp; exact hmem_M ((Finset.mem_singleton.mp (hsub_sing hp)) ▸ hp)
                rw [hTeq, Finset.sum_empty]
                have hwU : 0 ≤ buchstabWeightTrue s * oddEulerTotientProd u :=
                  mul_nonneg (by linarith [hws_ge]) hVu_pos.le
                positivity
            -- (B2.abel) Bound main Abel tail `N₀ ≤ p ≤ M_cut - 1`:
            have habel_B2 :
                (∑ p ∈ (oddPrimesBelow ((M_cut - 1) + 1)).filter (fun p => N₀ ≤ p),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))) ≤
                C_FL * ((94 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u) := by
              have hM_sub : (M_cut - 1) + 1 = M_cut := by omega
              have hN0_le_Mm1 : N₀ ≤ M_cut - 1 := by omega
              set fB : ℕ → ℝ := fun m => Real.exp (1 - S / Real.log (m : ℝ))
              have hpt : ∀ p ∈ (oddPrimesBelow ((M_cut - 1) + 1)).filter (fun p => N₀ ≤ p),
                  (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ)) ≤
                    C_FL * ((1 / (p.totient : ℝ)) * oddEulerTotientProd p * fB p) := by
                intro p hp
                rcases Finset.mem_filter.mp hp with ⟨hp_M, _⟩
                rcases Finset.mem_filter.mp hp_M with ⟨hp_ico, hp_pr⟩
                rcases Finset.mem_Ico.mp hp_ico with ⟨hp3, hp_lt_M⟩
                have hp_f : p ∈ (oddPrimesBelow u).filter (fun p : ℕ => (p : ℝ) ^ (3 : ℕ) ≤ D_r) :=
                  Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3, by omega⟩, hp_pr⟩,
                     (hcube_iff p).mpr (by omega)⟩
                calc (1 / (p.totient : ℝ)) * rosserPreSieveSignedErrorReal false p (D_r / (p : ℝ))
                    ≤ (1 / (p.totient : ℝ)) * (C_FL * fB p * oddEulerTotientProd p) :=
                      mul_le_mul_of_nonneg_left (hih_p p hp_f) (by positivity)
                  _ = C_FL * ((1 / (p.totient : ℝ)) * oddEulerTotientProd p * fB p) := by ring
              refine (Finset.sum_le_sum hpt).trans ?_
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ hC_FL_pos.le
              rw [sum_oddPrimes_Icc_weighted_eq_abel fB hN0_le_Mm1, hM_sub]
              set JB2 : ℕ → ℝ := fun m => buchstabAntiderivExp s y_low (S / Real.log (m : ℝ))
              have hstep_m : ∀ m ∈ Finset.Icc N₀ (M_cut - 1),
                  oddEulerTotientProd (m + 1) * (fB (m + 1) - fB m) ≤
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) * (JB2 (m + 1) - JB2 m) := by
                intro m hm
                rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
                have hm1_gt1 : (1 : ℝ) < (m : ℝ) := by
                  have : 3 ≤ m := hN₀_3.trans hm_lo
                  exact_mod_cast (show 1 < m by omega)
                have hm_lt_succ : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
                have hm1_le_M : m + 1 ≤ M_cut := by omega
                have hy_b_ge : y_low ≤ S / Real.log ((m + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_left hS_pos.le
                    (Real.log_pos (lt_trans hm1_gt1 hm_lt_succ))
                    (Real.log_le_log (by positivity) (by exact_mod_cast hm1_le_M))
                have hmert_m := (hmertens (by omega : N₀ ≤ m + 1) (by omega : m + 1 ≤ u)).2
                have hc_le : oddEulerTotientProd (m + 1) / ((201 / 200 : ℝ) * oddEulerTotientProd u) ≤
                    (U_log / Real.log ((m + 1 : ℕ) : ℝ)) ^ (1 + buchstabEpsM) := by
                  rw [div_le_iff₀ (by positivity)]
                  unfold buchstabEpsM
                  have := (div_le_iff₀ hVu_pos).mp hmert_m
                  linarith only [this]
                have hmvt := mvt_step_buchstabExp hS_pos hU_log_pos (by linarith only [hy_low_ge3] : 1 ≤ y_low)
                  hm1_gt1 hm_lt_succ hy_b_ge hc_le
                dsimp only [] at hmvt
                have hmul := mul_le_mul_of_nonneg_left hmvt
                  (by positivity : 0 ≤ (201 / 200 : ℝ) * oddEulerTotientProd u)
                have hcancel :
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) *
                      ((oddEulerTotientProd (m + 1) / ((201 / 200 : ℝ) * oddEulerTotientProd u)) *
                        (fB (m + 1) - fB m)) =
                    oddEulerTotientProd (m + 1) * (fB (m + 1) - fB m) := by
                  field_simp [hVu_pos.ne']
                dsimp [fB, JB2, s] at hcancel ⊢
                rwa [hcancel] at hmul
              have hsum_m :
                  (∑ m ∈ Finset.Icc N₀ (M_cut - 1), oddEulerTotientProd (m + 1) * (fB (m + 1) - fB m)) ≤
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) * (JB2 M_cut - JB2 N₀) := by
                refine (Finset.sum_le_sum hstep_m).trans ?_
                rw [← Finset.mul_sum, sum_Icc_succ_sub JB2 hN0_le_Mm1, hM_sub]
              have hN0_cancel :
                  oddEulerTotientProd N₀ * fB N₀ ≤
                    ((201 / 200 : ℝ) * oddEulerTotientProd u) * JB2 N₀ := by
                have hyN0_eq : S / Real.log (N₀ : ℝ) = s * t_head := by
                  dsimp [s, t_head]; field_simp [hU_log_pos.ne', hlog_N₀_pos.ne']
                have hys : (S / Real.log (N₀ : ℝ)) / s = t_head := by
                  rw [hyN0_eq, mul_div_cancel_left₀ _ (by linarith only [hs_ge1] : s ≠ 0)]
                have hJBN0_ge : t_head ^ (1 + buchstabEpsM) * fB N₀ ≤ JB2 N₀ := by
                  dsimp [JB2, fB]; unfold buchstabAntiderivExp; rw [hys]
                  have hnn : 0 ≤ ((1 + buchstabEpsM) / ((1 - buchstabEpsM) * s)) *
                      (y_low / s) ^ buchstabEpsM *
                      Real.exp (1 - y_low - (1 - buchstabEpsM) * (S / Real.log (N₀ : ℝ) - y_low)) := by
                    have : 0 < 1 - buchstabEpsM := by unfold buchstabEpsM; norm_num
                    have : 0 < 1 + buchstabEpsM := by unfold buchstabEpsM; norm_num
                    have : 0 ≤ y_low / s := by linarith only [hys_ge1]
                    positivity
                  linarith only [hnn]
                have hmert_N₀ := (div_le_iff₀ hVu_pos).mp (hmertens le_rfl hN₀_lt_u.le).2
                calc oddEulerTotientProd N₀ * fB N₀
                    ≤ ((201 / 200 : ℝ) * t_head ^ (1 + (1 / 500 : ℝ)) * oddEulerTotientProd u) * fB N₀ :=
                      mul_le_mul_of_nonneg_right hmert_N₀ (Real.exp_pos _).le
                  _ = ((201 / 200 : ℝ) * oddEulerTotientProd u) * (t_head ^ (1 + buchstabEpsM) * fB N₀) := by
                      unfold buchstabEpsM; ring
                  _ ≤ ((201 / 200 : ℝ) * oddEulerTotientProd u) * JB2 N₀ :=
                      mul_le_mul_of_nonneg_left hJBN0_ge (by positivity)
              -- Evaluate top endpoint `M_cut` using the lower Mertens bound on `oddEulerTotientProd M_cut`:
              have hVM_lo :
                  (200 / 201 : ℝ) * ((499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s)) *
                    oddEulerTotientProd u ≤ oddEulerTotientProd M_cut := by
                have hmM_lo := (le_div_iff₀ hVu_pos).mp
                  (hmertens (by omega : N₀ ≤ M_cut) hM_lt_u.le).1
                rw [hys_ratio] at hmM_lo
                have hpos_ys : 0 < y_low / s := by linarith only [hys_ge1]
                have hrp_sub : (y_low / s) ^ (1 - (1 / 500 : ℝ)) =
                    (y_low / s) / (y_low / s) ^ buchstabEpsM := by
                  unfold buchstabEpsM
                  rw [sub_eq_add_neg, Real.rpow_add hpos_ys, Real.rpow_one,
                    Real.rpow_neg hpos_ys.le, ← div_eq_mul_inv]
                rw [hrp_sub] at hmM_lo
                have hinv_ge : (499 / 500 : ℝ) ^ (2 : ℕ) ≤ 1 / (y_low / s) ^ buchstabEpsM := by
                  rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one hys_rp_ge1)]
                  have h1 := mul_le_mul_of_nonneg_left hys_rp_hi
                    (by norm_num : (0 : ℝ) ≤ (499 / 500 : ℝ) ^ (2 : ℕ))
                  have h2 : (499 / 500 : ℝ) ^ (2 : ℕ) * (500 / 499 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
                  linarith only [h1, h2]
                have hmul_ys : (499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s) ≤
                    (y_low / s) / (y_low / s) ^ buchstabEpsM := by
                  calc (499 / 500 : ℝ) ^ (2 : ℕ) * (y_low / s)
                      ≤ (1 / (y_low / s) ^ buchstabEpsM) * (y_low / s) :=
                        mul_le_mul_of_nonneg_right hinv_ge hpos_ys.le
                    _ = (y_low / s) / (y_low / s) ^ buchstabEpsM := by ring
                exact (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmul_ys (by norm_num)) hVu_pos.le).trans hmM_lo
              have htop_M :
                  ((201 / 200 : ℝ) * oddEulerTotientProd u) * JB2 M_cut -
                    oddEulerTotientProd M_cut * fB M_cut ≤
                  (94 / 100 : ℝ) * buchstabWeightTrue s * oddEulerTotientProd u :=
                buchstab_true_low_top_bound hs_ge1 hs_lt3 hy_low_ge3 hy_low_hi hVu_pos
                  hys_rp_hi hVM_lo
              linarith only [hsum_m, hN0_cancel, htop_M]
            have hWU : 0 ≤ buchstabWeightTrue s * oddEulerTotientProd u :=
              mul_nonneg (by linarith only [hws_ge]) hVu_pos.le
            have h0 := mul_nonneg hC_FL_pos.le hWU
            linarith only [hhead_true, habel_B2, hsingle_B2, hleaf_B2, h0]
  -- Convert `hmain` to `|rosserPreSieveTotientSum b u D_pre - oddEulerTotientProd u|`:
  refine ⟨2 * C_FL, by positivity, fun b u D_pre hu3 hD_sq => ?_⟩
  rw [rosserPreSieveTotientSum_eq_real]
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU_pos : 0 < Real.log (u : ℝ) := lt_trans zero_lt_one (one_lt_log_of_ge_three hu3)
  have hDr_sq : (u : ℝ) ^ (2 : ℕ) ≤ (D_pre : ℝ) := by exact_mod_cast hD_sq
  have hs_ge2 : 2 ≤ Real.log (D_pre : ℝ) / Real.log (u : ℝ) := by
    rw [le_div_iff₀ hU_pos]
    have hlog := Real.log_le_log (by positivity) hDr_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  rcases rosserPreSieveSignedErrorReal_buchstab_identities u (D_pre : ℝ) with ⟨hnn_f, hnn_t, _, _⟩
  cases b
  · unfold rosserPreSieveSignedErrorReal at hnn_f
    simp only [Bool.false_eq_true, ↓reduceIte] at hnn_f
    rw [abs_sub_comm, abs_of_nonneg hnn_f]
    have hf := (hmain u hu3).1 (D_pre : ℝ) hDr_sq
    unfold rosserPreSieveSignedErrorReal buchstabWeightFalse at hf
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    have hVU : 0 ≤ Real.exp (-(Real.log (D_pre : ℝ) / Real.log (u : ℝ))) * oddEulerTotientProd u :=
      mul_nonneg (Real.exp_pos _).le (oddEulerTotientProd_pos u).le
    linarith [hf, mul_nonneg hC_FL_pos.le hVU]
  · unfold rosserPreSieveSignedErrorReal at hnn_t
    simp only [↓reduceIte] at hnn_t
    rw [abs_of_nonneg hnn_t]
    have hu_le_Dr : (u : ℝ) ≤ (D_pre : ℝ) := by
      have hu3_r : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
      have : (u : ℝ) ≤ (u : ℝ) ^ (2 : ℕ) := by nlinarith
      exact this.trans hDr_sq
    have ht := (hmain u hu3).2 (D_pre : ℝ) hu_le_Dr
    unfold rosserPreSieveSignedErrorReal at ht
    simp only [↓reduceIte] at ht
    have hw_exp := buchstabWeight_exp_bounds.2 hs_ge2
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw_exp hC_FL_pos.le) (oddEulerTotientProd_pos u).le
    linarith [ht, hm]


/-- **Sharp Euler-Ratio Upper Bound on the Pure Geometric Parity Totient Sums**:
Whenever `3 ≤ G 0 ≤ G m₀`, the total totient weight `S_even + S_odd` across squarefree odd
`[G 0, G m₀)`-supported moduli up to `D_geom` satisfies
`S_even + S_odd ≤ oddEulerTotientProd (G 0) / oddEulerTotientProd (G m₀)` with constant `1`
(since `(1 + 1 / φ(q)) * (1 - 1 / φ(q)) = 1 - 1 / φ(q)^2 ≤ 1` for every odd prime `q`). -/
theorem iwaniecPureGeomParityTotientSum_add_le_eulerRatio
    {G : ℕ → ℕ} {M m₀ D_geom : ℕ}
    (hG0_3 : 3 ≤ G 0) (hG0_le : G 0 ≤ G m₀) :
    iwaniecPureGeomParityTotientSum 0 G M m₀ D_geom +
      iwaniecPureGeomParityTotientSum 1 G M m₀ D_geom ≤
    oddEulerTotientProd (G 0) / oddEulerTotientProd (G m₀) := by
  set sqfBand : ℕ → Finset ℕ := fun m =>
    (Finset.Icc 1 D_geom).filter fun d =>
      Squarefree d ∧ ∀ q : ℕ, Nat.Prime q → q ∣ d → G 0 ≤ q ∧ q < m
  -- Step 1: `S_even + S_odd ≤ ∑ d ∈ sqfBand (G m₀), 1 / φ(d)`:
  have hparity_le :
      iwaniecPureGeomParityTotientSum 0 G M m₀ D_geom +
        iwaniecPureGeomParityTotientSum 1 G M m₀ D_geom ≤
      ∑ d ∈ sqfBand (G m₀), 1 / (d.totient : ℝ) := by
    unfold iwaniecPureGeomParityTotientSum
    set T₀ := (Finset.Icc 1 D_geom).filter fun d =>
      d % 2 = 1 ∧ Squarefree d ∧
        (∀ q : ℕ, Nat.Prime q → q ∣ d → G 0 ≤ q ∧ q < G m₀) ∧
        InGeomEndpointRosser false G M D_geom d ∧ bigOmega d % 2 = 0
    set T₁ := (Finset.Icc 1 D_geom).filter fun d =>
      d % 2 = 1 ∧ Squarefree d ∧
        (∀ q : ℕ, Nat.Prime q → q ∣ d → G 0 ≤ q ∧ q < G m₀) ∧
        InGeomEndpointRosser false G M D_geom d ∧ bigOmega d % 2 = 1
    have hdisj : Disjoint T₀ T₁ := by
      refine Finset.disjoint_left.mpr fun d hd₀ hd₁ => ?_
      have h0 := (Finset.mem_filter.mp hd₀).2.2.2.2
      have h1 := (Finset.mem_filter.mp hd₁).2.2.2.2
      omega
    rw [← Finset.sum_union hdisj]
    have hsub : T₀ ∪ T₁ ⊆ sqfBand (G m₀) := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd₀ | hd₁
      · rcases Finset.mem_filter.mp hd₀ with ⟨hIcc, _, hsq, hpr, _, _⟩
        exact Finset.mem_filter.mpr ⟨hIcc, hsq, hpr⟩
      · rcases Finset.mem_filter.mp hd₁ with ⟨hIcc, _, hsq, hpr, _, _⟩
        exact Finset.mem_filter.mpr ⟨hIcc, hsq, hpr⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  -- Step 2: Induct on `k` (`m = G 0 + k`):
  have hind : ∀ k : ℕ,
      (∑ d ∈ sqfBand (G 0 + k), 1 / (d.totient : ℝ)) ≤
        oddEulerTotientProd (G 0) / oddEulerTotientProd (G 0 + k) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, div_self (oddEulerTotientProd_pos (G 0)).ne']
      have hsub1 : sqfBand (G 0) ⊆ {1} := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hIcc, _, hpr⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hIcc).1
        rcases eq_or_lt_of_le hd1 with rfl | hd2
        · exact Finset.mem_singleton_self 1
        · exfalso
          have hmf := hpr d.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd d)
          omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity).trans ?_
      simp
    | succ k ih =>
      set m : ℕ := G 0 + k
      have hm3 : 3 ≤ m := by omega
      change (∑ d ∈ sqfBand (m + 1), 1 / (d.totient : ℝ)) ≤
        oddEulerTotientProd (G 0) / oddEulerTotientProd (m + 1)
      by_cases hm_pr : Nat.Prime m
      · have hsub_not : (sqfBand (m + 1)).filter (fun d => ¬ m ∣ d) ⊆ sqfBand m := by
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hd_m1, hnot⟩
          rcases Finset.mem_filter.mp hd_m1 with ⟨hIcc, hsq, hpr⟩
          refine Finset.mem_filter.mpr ⟨hIcc, hsq, fun q hq hqd => ?_⟩
          rcases hpr q hq hqd with ⟨hlo, hhi⟩
          refine ⟨hlo, ?_⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hhi) with rfl | hlt
          · exact absurd hqd hnot
          · exact hlt
        have hsum_not :
            (∑ d ∈ (sqfBand (m + 1)).filter (fun d => ¬ m ∣ d), 1 / (d.totient : ℝ)) ≤
              ∑ r ∈ sqfBand m, 1 / (r.totient : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_not fun _ _ _ => by positivity
        have hsub_dvd : (sqfBand (m + 1)).filter (fun d => m ∣ d) ⊆
            (sqfBand m).image (fun r => m * r) := by
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hd_m1, hmd⟩
          rcases Finset.mem_filter.mp hd_m1 with ⟨hIcc, hsq, hpr⟩
          rcases Finset.mem_Icc.mp hIcc with ⟨hd1, hd_hi⟩
          set r : ℕ := d / m
          have hmr : m * r = d := Nat.mul_div_cancel' hmd
          have hr1 : 1 ≤ r := by
            by_contra hr0
            have h0 : r = 0 := Nat.eq_zero_of_not_pos hr0
            rw [h0, mul_zero] at hmr; omega
          have hr_le : r ≤ D_geom := by
            calc r ≤ m * r := Nat.le_mul_of_pos_left r (by omega)
              _ = d := hmr
              _ ≤ D_geom := hd_hi
          have hrd : r ∣ d := ⟨m, by rw [mul_comm, hmr]⟩
          have hr_sq : Squarefree r := hsq.squarefree_of_dvd hrd
          have hnot_mr : ¬ m ∣ r := by
            intro hmr_dvd
            rcases hmr_dvd with ⟨t, ht⟩
            have hunit : IsUnit m := hsq m ⟨t, by rw [← hmr, ht]; ring⟩
            have hm1 : m = 1 := Nat.isUnit_iff.mp hunit
            omega
          refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hr1, hr_le⟩, hr_sq, fun q hq hqr => ?_⟩, hmr⟩
          rcases hpr q hq (dvd_trans hqr hrd) with ⟨hlo, hhi⟩
          refine ⟨hlo, ?_⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hhi) with rfl | hlt
          · exact absurd hqr hnot_mr
          · exact hlt
        have hsum_dvd :
            (∑ d ∈ (sqfBand (m + 1)).filter (fun d => m ∣ d), 1 / (d.totient : ℝ)) ≤
              (1 / (m.totient : ℝ)) * ∑ r ∈ sqfBand m, 1 / (r.totient : ℝ) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_dvd fun _ _ _ => by positivity).trans ?_
          rw [Finset.sum_image (fun r₁ _ r₂ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h),
            Finset.mul_sum]
          refine le_of_eq (Finset.sum_congr rfl fun r hr => ?_)
          have hpr_r := (Finset.mem_filter.mp hr).2.2
          have hnot_mr : ¬ m ∣ r := fun hmr_d => Nat.lt_irrefl m (hpr_r m hm_pr hmr_d).2
          have hcop : Nat.Coprime m r := hm_pr.coprime_iff_not_dvd.mpr hnot_mr
          rw [Nat.totient_mul hcop, Nat.cast_mul]; ring
        have hstep_sum :
            (∑ d ∈ sqfBand (m + 1), 1 / (d.totient : ℝ)) ≤
              (1 + 1 / (m.totient : ℝ)) * ∑ r ∈ sqfBand m, 1 / (r.totient : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not (sqfBand (m + 1)) (fun d => m ∣ d)]
          linarith only [hsum_dvd, hsum_not]
        -- Relate `oddEulerTotientProd (m + 1)` to `oddEulerTotientProd m`:
        have hV_succ :
            oddEulerTotientProd (m + 1) =
              (1 - 1 / (m.totient : ℝ)) * oddEulerTotientProd m := by
          rcases (oddPrimesBelow_succ_eq m).1 ⟨hm3, hm_pr⟩ with ⟨hins, hnot_mem⟩
          unfold oddEulerTotientProd
          rw [hins, Finset.prod_insert hnot_mem]
        have htot_ge2 : (2 : ℝ) ≤ (m.totient : ℝ) := by
          rw [Nat.totient_prime hm_pr]
          exact_mod_cast (show 2 ≤ m - 1 by omega)
        have hfac_pos : 0 < 1 - 1 / (m.totient : ℝ) := by
          have : 1 / (m.totient : ℝ) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) htot_ge2
          linarith only [this]
        have hprod_le1 : (1 + 1 / (m.totient : ℝ)) * (1 - 1 / (m.totient : ℝ)) ≤ 1 := by
          have hsq_nn : 0 ≤ (1 / (m.totient : ℝ)) ^ (2 : ℕ) := sq_nonneg _
          nlinarith only [hsq_nn]
        have hfac_inv : 1 + 1 / (m.totient : ℝ) ≤ 1 / (1 - 1 / (m.totient : ℝ)) :=
          (le_div_iff₀ hfac_pos).mpr hprod_le1
        calc (∑ d ∈ sqfBand (m + 1), 1 / (d.totient : ℝ))
            ≤ (1 + 1 / (m.totient : ℝ)) * ∑ r ∈ sqfBand m, 1 / (r.totient : ℝ) := hstep_sum
          _ ≤ (1 / (1 - 1 / (m.totient : ℝ))) *
                (oddEulerTotientProd (G 0) / oddEulerTotientProd m) :=
              mul_le_mul hfac_inv ih
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = oddEulerTotientProd (G 0) / oddEulerTotientProd (m + 1) := by
              rw [hV_succ]; field_simp [hfac_pos.ne', (oddEulerTotientProd_pos m).ne']
      · have hsame_pr := (oddPrimesBelow_succ_eq m).2 (fun h => hm_pr h.2)
        have hsame_band : sqfBand (m + 1) = sqfBand m := by
          ext d
          dsimp [sqfBand]
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => and_congr_right fun _ =>
            ⟨fun h q hq hqd => ?_, fun h q hq hqd => ?_⟩
          · rcases h q hq hqd with ⟨hlo, hhi⟩
            refine ⟨hlo, ?_⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hhi) with rfl | hlt
            · exact absurd hq hm_pr
            · exact hlt
          · rcases h q hq hqd with ⟨hlo, hhi⟩
            exact ⟨hlo, Nat.lt_succ_of_lt hhi⟩
        rw [hsame_band]
        unfold oddEulerTotientProd at ih ⊢
        rw [hsame_pr]
        exact ih
  have hsub_eq : G 0 + (G m₀ - G 0) = G m₀ := Nat.add_sub_of_le hG0_le
  have hfinal := hind (G m₀ - G 0)
  rw [hsub_eq] at hfinal
  exact hparity_le.trans hfinal

private lemma mono_step_p50 {G : ℕ → ℕ} {M : ℕ}
    (hmono : ∀ k < M, G k ≤ G (k + 1)) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ M → G a ≤ G b := by
  intro a b hab hbM
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ hlt) (by omega)).trans (hmono b (by omega))

/-- **Asymptotic `O(ε_P^{-6} exp(-1 / (3 * ε_P)) * W)` Main-Term Bound for the Pre-Sieve
Multiplicative Defect (Addressing Early Draft Feedback #26, Risk 3 & Suggestion 3)**:
There exists an absolute constant `C_def > 0` (independent of `ε_P`, `m₀`, `K_geom`, and `N`) such
that on Pascadi's geometric mesh (`0 < ε_P ≤ 1 / 5000`), eventually as `N → ∞`:
1. The base main-term sum factors identically into
   `(oddEulerTotientProd (G 0) * (S_even - S_odd) - defect) * pascadiPrimeWindowCount z N`;
2. `0 ≤ defect * pascadiPrimeWindowCount z N`;
3. `defect * pascadiPrimeWindowCount z N ≤
     (C_def / ε_P ^ (6 : ℕ)) * Real.exp (- 1 / (3 * ε_P)) *
       twinSieveScale twinPrimeConstantC2 N`. -/
theorem exists_iwaniecBasePreSieveDefect_mainTerm_exp_bound :
    ∃ C_def : ℝ, 0 < C_def ∧
      ∀ {ε_P : ℝ} {m₀ K_geom : ℕ},
        1 ≤ K_geom → 0 < ε_P → ε_P ≤ 1 / 5000 →
        (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
        pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
        (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
        pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
        ∀ᶠ N : ℕ in Filter.atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D₀ := pascadiBaseLevel ε_P N
          let S_even := iwaniecPureGeomParityTotientSum 0 G M_top m₀ (D₀ / D_pre)
          let S_odd := iwaniecPureGeomParityTotientSum 1 G M_top m₀ (D₀ / D_pre)
          let defect :=
            (oddEulerTotientProd (G 0) - rosserPreSieveTotientSum false (G 0) D_pre) * S_even +
              (rosserPreSieveTotientSum true (G 0) D_pre - oddEulerTotientProd (G 0)) * S_odd
          (∑ d ∈ pascadiBaseSupport D₀,
            iwaniecBaseLowerWeight G M_top (G m₀) D_pre D₀ d * pascadiTotientMainTerm z N d) =
              (oddEulerTotientProd (G 0) * (S_even - S_odd) - defect) *
                pascadiPrimeWindowCount z N ∧
          0 ≤ defect * pascadiPrimeWindowCount z N ∧
          defect * pascadiPrimeWindowCount z N ≤
            (C_def / ε_P ^ (6 : ℕ)) * Real.exp (- 1 / (3 * ε_P)) *
              twinSieveScale twinPrimeConstantC2 N := by
  rcases exists_rosserPreSieveTotientSum_relError_le_exp_neg_ratio with ⟨C_rel, hC_rel_pos, hFL⟩
  rcases exists_oddEulerTotientProd_mertens_ratio_bounds with ⟨N₀_m, _, hmert⟩
  have hC₂_pos : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  refine ⟨(5 * C_rel) / twinPrimeConstantC2, by positivity, ?_⟩
  intro ε_P m₀ K_geom hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hr_e2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε_P ^ 2)) atTop atTop :=
    (tendsto_rpow_atTop (pow_pos hεP_pos 2)).comp tendsto_natCast_atTop_atTop
  have hr_e2_4 : Tendsto (fun N : ℕ => (N : ℝ) ^ ((ε_P ^ 2) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hr_e12 : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε_P / 12)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16,
    eventually_iwaniecGeomSlab_and_preSieve_levels_valid
      hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi,
    hr_e2.eventually_ge_atTop (max 4 (N₀_m : ℝ)),
    hr_e2_4.eventually_ge_atTop 2,
    hr_e12.eventually_ge_atTop 4,
    tendsto_primeCounting_mul_log_div.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))]
    with N hN16
      ⟨hG0_gt3, hG_mono, hDpre_1, hG0_sq, _, _, hD0_1, hD0_div_1, hGm0_sq, _⟩
      hNe2_big hNe2_quarter hNe12_4 hpnt_lt2
  dsimp only at hpnt_lt2 ⊢
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set G := iwaniecGeomSlabEndpoint ε_P N
  set M_top := m₀ + K_geom
  set D_pre := iwaniecPreSieveLevel ε_P N
  set D₀ := pascadiBaseLevel ε_P N
  set S_even := iwaniecPureGeomParityTotientSum 0 G M_top m₀ (D₀ / D_pre)
  set S_odd := iwaniecPureGeomParityTotientSum 1 G M_top m₀ (D₀ / D_pre)
  set defect :=
    (oddEulerTotientProd (G 0) - rosserPreSieveTotientSum false (G 0) D_pre) * S_even +
      (rosserPreSieveTotientSum true (G 0) D_pre - oddEulerTotientProd (G 0)) * S_odd
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN1
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hG0_3 : 3 ≤ G 0 := by omega
  have hG0_le_Gm0 : G 0 ≤ G m₀ := mono_step_p50 hG_mono (Nat.zero_le m₀) (by dsimp [M_top]; omega)
  rcases sum_iwaniecBaseLowerWeight_div_totient_eq_eulerProd_sub_defect
      hG_mono (by dsimp [M_top]; omega : m₀ ≤ M_top) hD0_1 hDpre_1 hG0_sq
      hD0_div_1 hGm0_sq zero_lt_one with ⟨hsum_eq, hdef_nn, _⟩
  have hwin_nn : 0 ≤ pascadiPrimeWindowCount z N := by
    unfold pascadiPrimeWindowCount; exact Nat.cast_nonneg _
  have hmain_fac :
      (∑ d ∈ pascadiBaseSupport D₀,
        iwaniecBaseLowerWeight G M_top (G m₀) D_pre D₀ d * pascadiTotientMainTerm z N d) =
      (oddEulerTotientProd (G 0) * (S_even - S_odd) - defect) * pascadiPrimeWindowCount z N := by
    have hpt : ∀ d ∈ pascadiBaseSupport D₀,
        iwaniecBaseLowerWeight G M_top (G m₀) D_pre D₀ d * pascadiTotientMainTerm z N d =
          (iwaniecBaseLowerWeight G M_top (G m₀) D_pre D₀ d / (d.totient : ℝ)) *
            pascadiPrimeWindowCount z N := by
      intro d _; unfold pascadiTotientMainTerm; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, hsum_eq]
  refine ⟨hmain_fac, mul_nonneg hdef_nn hwin_nn, ?_⟩
  -- Step 1: Bound `defect` via `exists_rosserPreSieveTotientSum_relError_le_exp_neg_ratio`:
  have hSe_nn : 0 ≤ S_even := iwaniecPureGeomParityTotientSum_nonneg 0 G M_top m₀ (D₀ / D_pre)
  have hSo_nn : 0 ≤ S_odd := iwaniecPureGeomParityTotientSum_nonneg 1 G M_top m₀ (D₀ / D_pre)
  have herr_f : oddEulerTotientProd (G 0) - rosserPreSieveTotientSum false (G 0) D_pre ≤
      C_rel * Real.exp (-(Real.log (D_pre : ℝ) / Real.log (G 0 : ℝ))) *
        oddEulerTotientProd (G 0) := by
    refine (le_trans ?_ (hFL false (G 0) D_pre hG0_3 hG0_sq))
    rw [abs_sub_comm]; exact le_abs_self _
  have herr_t : rosserPreSieveTotientSum true (G 0) D_pre - oddEulerTotientProd (G 0) ≤
      C_rel * Real.exp (-(Real.log (D_pre : ℝ) / Real.log (G 0 : ℝ))) *
        oddEulerTotientProd (G 0) :=
    (le_abs_self _).trans (hFL true (G 0) D_pre hG0_3 hG0_sq)
  have hdef_step1 :
      defect ≤ C_rel * Real.exp (-(Real.log (D_pre : ℝ) / Real.log (G 0 : ℝ))) *
        oddEulerTotientProd (G 0) * (S_even + S_odd) := by
    have hm1 := mul_le_mul_of_nonneg_right herr_f hSe_nn
    have hm2 := mul_le_mul_of_nonneg_right herr_t hSo_nn
    dsimp [defect]; linarith only [hm1, hm2]
  -- Step 2: Logarithm bounds on `G 0`, `D_pre`, and `G m₀`:
  have hG0_def : G 0 = ⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ + 1 := by
    dsimp [G]; unfold iwaniecGeomSlabEndpoint pascadiTheorem54Exp; simp
  have hG0_gt_rpow : (N : ℝ) ^ (ε_P ^ 2) < (G 0 : ℝ) := by
    rw [hG0_def]; push_cast; exact Nat.lt_floor_add_one _
  have hN0m_le_G0 : N₀_m ≤ G 0 := by
    have h1 : (N₀_m : ℝ) < (G 0 : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans hNe2_big) hG0_gt_rpow
    exact_mod_cast h1.le
  have hG0_le_rpow : (G 0 : ℝ) ≤ (N : ℝ) ^ ((5 / 4 : ℝ) * ε_P ^ 2) := by
    have hfl : ((⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (ε_P ^ 2) :=
      Nat.floor_le (by positivity)
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (ε_P ^ 2) := (le_max_left _ _).trans hNe2_big
    calc (G 0 : ℝ) = ((⌊(N : ℝ) ^ (ε_P ^ 2)⌋₊ : ℕ) : ℝ) + 1 := by rw [hG0_def]; push_cast; rfl
      _ ≤ 2 * (N : ℝ) ^ (ε_P ^ 2) := by linarith only [hfl, h4]
      _ ≤ (N : ℝ) ^ ((ε_P ^ 2) / 4) * (N : ℝ) ^ (ε_P ^ 2) :=
          mul_le_mul_of_nonneg_right hNe2_quarter (by positivity)
      _ = (N : ℝ) ^ ((5 / 4 : ℝ) * ε_P ^ 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hlogG0_lo : ε_P ^ 2 * Real.log (N : ℝ) ≤ Real.log (G 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) hG0_gt_rpow.le
    rwa [Real.log_rpow hN_pos] at h
  have hlogG0_hi : Real.log (G 0 : ℝ) ≤ (5 / 4 : ℝ) * ε_P ^ 2 * Real.log (N : ℝ) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hG0_le_rpow
    rw [Real.log_rpow hN_pos] at h; linarith only [h]
  have hlogG0_pos : 0 < Real.log (G 0 : ℝ) :=
    lt_of_lt_of_le (by positivity) hlogG0_lo
  have hDpre_ge_rpow : (N : ℝ) ^ ((5 / 12 : ℝ) * ε_P) ≤ (D_pre : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (ε_P / 2))
    change (N : ℝ) ^ (ε_P / 2) < (D_pre : ℝ) + 1 at hfl
    have hsp : (N : ℝ) ^ (ε_P / 2) =
        (N : ℝ) ^ (ε_P / 12) * (N : ℝ) ^ ((5 / 12 : ℝ) * ε_P) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ ((5 / 12 : ℝ) * ε_P) :=
      Real.one_le_rpow hN1.le (by positivity)
    have hm := mul_le_mul_of_nonneg_right hNe12_4 (by positivity : 0 ≤ (N : ℝ) ^ ((5 / 12 : ℝ) * ε_P))
    rw [← hsp] at hm
    linarith only [hfl, hm, hge1]
  have hlogDpre_lo : (5 / 12 : ℝ) * ε_P * Real.log (N : ℝ) ≤ Real.log (D_pre : ℝ) := by
    have h := Real.log_le_log (by positivity) hDpre_ge_rpow
    rw [Real.log_rpow hN_pos] at h; linarith only [h]
  have hratio_lo : 1 / (3 * ε_P) ≤ Real.log (D_pre : ℝ) / Real.log (G 0 : ℝ) := by
    have hden_pos : 0 < (5 / 4 : ℝ) * ε_P ^ 2 * Real.log (N : ℝ) := by positivity
    calc 1 / (3 * ε_P)
        = ((5 / 12 : ℝ) * ε_P * Real.log (N : ℝ)) /
            ((5 / 4 : ℝ) * ε_P ^ 2 * Real.log (N : ℝ)) := by
            field_simp [hεP_pos.ne', hlogN_pos.ne']; ring
      _ ≤ Real.log (D_pre : ℝ) / Real.log (G 0 : ℝ) :=
          div_le_div₀ (by positivity) hlogDpre_lo hlogG0_pos hlogG0_hi
  have hexp_decay :
      Real.exp (-(Real.log (D_pre : ℝ) / Real.log (G 0 : ℝ))) ≤
        Real.exp (- 1 / (3 * ε_P)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div]
    exact neg_le_neg hratio_lo
  -- Step 3: Bound `oddEulerTotientProd (G 0) * (S_even + S_odd)`:
  have hD0_le_N : D₀ ≤ N := by
    dsimp [D₀]; unfold pascadiBaseLevel
    have hexp_le1 : pascadiWellExp (1 / 7) - ε_P ≤ 1 := by
      have h58 := pascadiWellExp_le_five_eighths (1 / 7 : ℝ)
      linarith only [h58, hεP_pos]
    have hr_le : (N : ℝ) ^ (pascadiWellExp (1 / 7) - ε_P) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (pascadiWellExp (1 / 7) - ε_P) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1.le hexp_le1
        _ = (N : ℝ) := Real.rpow_one _
    have hfl_le : ((⌊(N : ℝ) ^ (pascadiWellExp (1 / 7) - ε_P)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
      (Nat.floor_le (by positivity)).trans hr_le
    exact_mod_cast hfl_le
  have hGm0_le_N : G m₀ ≤ N := by
    have h1 : G m₀ ≤ (G m₀) ^ 2 := by nlinarith
    exact ((h1.trans hGm0_sq).trans (Nat.div_le_self D₀ D_pre)).trans hD0_le_N
  have hlogGm0_hi : Real.log (G m₀ : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hGm0_le_N)
  have hS_sum := iwaniecPureGeomParityTotientSum_add_le_eulerRatio
    (M := M_top) (D_geom := D₀ / D_pre) hG0_3 hG0_le_Gm0
  have hmert_ratio := (hmert hN0m_le_G0 hG0_le_Gm0).2
  have hlog_ratio_ge1 : 1 ≤ Real.log (G m₀ : ℝ) / Real.log (G 0 : ℝ) :=
    (one_le_div hlogG0_pos).mpr
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hG0_le_Gm0))
  have hlog_ratio_hi : Real.log (G m₀ : ℝ) / Real.log (G 0 : ℝ) ≤ 1 / ε_P ^ 2 := by
    calc Real.log (G m₀ : ℝ) / Real.log (G 0 : ℝ)
        ≤ Real.log (N : ℝ) / (ε_P ^ 2 * Real.log (N : ℝ)) :=
          div_le_div₀ hlogN_pos.le hlogGm0_hi (by positivity) hlogG0_lo
      _ = 1 / ε_P ^ 2 := by field_simp [hlogN_pos.ne', hεP_pos.ne']
  have hrpow_e4 :
      (Real.log (G m₀ : ℝ) / Real.log (G 0 : ℝ)) ^ (1 + (1 / 500 : ℝ)) ≤
        1 / ε_P ^ (4 : ℕ) := by
    have h1 : (Real.log (G m₀ : ℝ) / Real.log (G 0 : ℝ)) ^ (1 + (1 / 500 : ℝ)) ≤
        (Real.log (G m₀ : ℝ) / Real.log (G 0 : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ratio_ge1 (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    refine h1.trans ?_
    calc (Real.log (G m₀ : ℝ) / Real.log (G 0 : ℝ)) ^ (2 : ℕ)
        ≤ (1 / ε_P ^ 2) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hlog_ratio_hi 2
      _ = 1 / ε_P ^ (4 : ℕ) := by ring
  have hS_hi : S_even + S_odd ≤ (201 / 200 : ℝ) * (1 / ε_P ^ (4 : ℕ)) :=
    hS_sum.trans (hmert_ratio.trans (mul_le_mul_of_nonneg_left hrpow_e4 (by norm_num)))
  have hVG0_hi : oddEulerTotientProd (G 0) ≤ 2 / (ε_P ^ 2 * Real.log (N : ℝ)) :=
    (oddEulerTotientProd_le_two_div_log (by omega : 2 ≤ G 0)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogG0_lo)
  -- Step 4: Bound `pascadiPrimeWindowCount z N ≤ 2 * (N : ℝ) / Real.log (N : ℝ)`:
  have hwin_hi : pascadiPrimeWindowCount z N ≤ 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hsub_ioc : (Finset.Ioc z N).filter Nat.Prime ⊆ (Finset.Ioc 0 N).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_left (Nat.zero_le z))
    have hcard_le : pascadiPrimeWindowCount z N ≤ (N.primeCounting : ℝ) := by
      unfold pascadiPrimeWindowCount
      have h1 : (((Finset.Ioc z N).filter Nat.Prime).card : ℝ) ≤
          (((Finset.Ioc 0 N).filter Nat.Prime).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub_ioc)
      rw [card_Ioc_filter_prime_eq_sub (Nat.zero_le N)] at h1
      have h0_nn : (0 : ℝ) ≤ ((0 : ℕ).primeCounting : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h0_nn]
    have hm := mul_le_mul_of_nonneg_left hpnt_lt2.le (div_nonneg hN_pos.le hlogN_pos.le)
    have hcancel : ((N : ℝ) / Real.log (N : ℝ)) *
        ((Real.log (N : ℝ) / (N : ℝ)) * (N.primeCounting : ℝ)) = (N.primeCounting : ℝ) := by
      field_simp [hN_pos.ne', hlogN_pos.ne']
    rw [hcancel] at hm
    linarith only [hcard_le, hm]
  -- Step 5: Assemble into `(C_def / ε_P ^ 6) * exp(-1 / (3 * ε_P)) * twinSieveScale C₂ N`:
  have hV_S_prod :
      oddEulerTotientProd (G 0) * (S_even + S_odd) ≤
        ((201 / 100 : ℝ) / ε_P ^ (6 : ℕ)) * (1 / Real.log (N : ℝ)) := by
    calc oddEulerTotientProd (G 0) * (S_even + S_odd)
        ≤ (2 / (ε_P ^ 2 * Real.log (N : ℝ))) * ((201 / 200 : ℝ) * (1 / ε_P ^ (4 : ℕ))) :=
          mul_le_mul hVG0_hi hS_hi (add_nonneg hSe_nn hSo_nn) (by positivity)
      _ = ((201 / 100 : ℝ) / ε_P ^ (6 : ℕ)) * (1 / Real.log (N : ℝ)) := by ring
  have hdef_hi :
      defect ≤ C_rel * Real.exp (- 1 / (3 * ε_P)) *
        (((201 / 100 : ℝ) / ε_P ^ (6 : ℕ)) * (1 / Real.log (N : ℝ))) := by
    calc defect
        ≤ (C_rel * Real.exp (-(Real.log (D_pre : ℝ) / Real.log (G 0 : ℝ)))) *
            (oddEulerTotientProd (G 0) * (S_even + S_odd)) := by
            linarith only [hdef_step1]
      _ ≤ (C_rel * Real.exp (- 1 / (3 * ε_P))) *
            (((201 / 100 : ℝ) / ε_P ^ (6 : ℕ)) * (1 / Real.log (N : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_decay hC_rel_pos.le) hV_S_prod
            (mul_nonneg (oddEulerTotientProd_pos _).le (add_nonneg hSe_nn hSo_nn)) (by positivity)
      _ = C_rel * Real.exp (- 1 / (3 * ε_P)) *
            (((201 / 100 : ℝ) / ε_P ^ (6 : ℕ)) * (1 / Real.log (N : ℝ))) := by ring
  have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
    unfold twinSieveScale; positivity
  calc defect * pascadiPrimeWindowCount z N
      ≤ (C_rel * Real.exp (- 1 / (3 * ε_P)) *
          (((201 / 100 : ℝ) / ε_P ^ (6 : ℕ)) * (1 / Real.log (N : ℝ)))) *
          (2 * ((N : ℝ) / Real.log (N : ℝ))) :=
        mul_le_mul hdef_hi hwin_hi hwin_nn (by positivity)
    _ = (((201 / 100 : ℝ) * C_rel / twinPrimeConstantC2) / ε_P ^ (6 : ℕ)) *
          Real.exp (- 1 / (3 * ε_P)) * twinSieveScale twinPrimeConstantC2 N := by
        unfold twinSieveScale
        field_simp [hC₂_pos.ne', hlogN_pos.ne', hεP_pos.ne']
    _ ≤ (((5 * C_rel) / twinPrimeConstantC2) / ε_P ^ (6 : ℕ)) *
          Real.exp (- 1 / (3 * ε_P)) * twinSieveScale twinPrimeConstantC2 N := by
        have hcoef : (201 / 100 : ℝ) * C_rel ≤ 5 * C_rel := by linarith only [hC_rel_pos]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right hcoef hC₂_pos.le) (by positivity))
            (Real.exp_pos _).le)
          hW_pos.le

/-- **Explicit Positive `ε_P` Threshold Discharging the Pre-Sieve Multiplicative Defect Strictly
Inside `(1 / 40000)` of `iwaniecFixedEpsAllowance ε_P` (Addressing Early Draft Feedback #26,
Risk 3 & Suggestion 3)**:
Since `(C_def / ε_P ^ 6) * exp(-1 / (3 * ε_P)) ≤ C_def * 24 ^ 8 * ε_P ^ 2 = o(ε_P)` as `ε_P → 0⁺`,
there exists an explicit positive threshold `0 < ε_def ≤ 1 / 5000` such that for every fixed
`0 < ε_P ≤ ε_def`, the pre-sieve main-term defect is eventually strictly less than
`(1 / 40000) * iwaniecFixedEpsAllowance ε_P * twinSieveScale twinPrimeConstantC2 N`. -/
theorem exists_epsP_threshold_iwaniecBasePreSieveDefect_lt_allowance :
    ∃ ε_def : ℝ, 0 < ε_def ∧ ε_def ≤ 1 / 5000 ∧
      ∀ {ε_P : ℝ} {m₀ K_geom : ℕ},
        1 ≤ K_geom → 0 < ε_P → ε_P ≤ ε_def →
        (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
        pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
        (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
        pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
        ∀ᶠ N : ℕ in Filter.atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D₀ := pascadiBaseLevel ε_P N
          let S_even := iwaniecPureGeomParityTotientSum 0 G M_top m₀ (D₀ / D_pre)
          let S_odd := iwaniecPureGeomParityTotientSum 1 G M_top m₀ (D₀ / D_pre)
          let defect :=
            (oddEulerTotientProd (G 0) - rosserPreSieveTotientSum false (G 0) D_pre) * S_even +
              (rosserPreSieveTotientSum true (G 0) D_pre - oddEulerTotientProd (G 0)) * S_odd
          defect * pascadiPrimeWindowCount z N <
            (1 / 40000 : ℝ) * iwaniecFixedEpsAllowance ε_P *
              twinSieveScale twinPrimeConstantC2 N := by
  rcases exists_iwaniecBasePreSieveDefect_mainTerm_exp_bound with ⟨C_def, hC_def_pos, hexp_bd⟩
  set ε_def : ℝ := min (1 / 5000 : ℝ) (1 / (10000 * C_def * (24 : ℝ) ^ (8 : ℕ) + 1))
  refine ⟨ε_def, lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro ε_P m₀ K_geom hK hεP_pos hεP_le hm₀_lo hm₀_hi hK_lo hK_hi
  have hεP_5k : ε_P ≤ 1 / 5000 := hεP_le.trans (min_le_left _ _)
  have hεP_small : ε_P ≤ 1 / (10000 * C_def * (24 : ℝ) ^ (8 : ℕ) + 1) :=
    hεP_le.trans (min_le_right _ _)
  -- Elementary `exp(x) ≥ (x / 8)^8` bound at `x = 1 / (3 * ε_P)`:
  have hexp_e8 : Real.exp (- 1 / (3 * ε_P)) ≤ (24 : ℝ) ^ (8 : ℕ) * ε_P ^ (8 : ℕ) := by
    have h1 : 1 / (24 * ε_P) ≤ Real.exp (1 / (24 * ε_P)) := by
      have := Real.add_one_le_exp (1 / (24 * ε_P))
      linarith only [this]
    have h2 : (1 / (24 * ε_P)) ^ (8 : ℕ) ≤ Real.exp (1 / (3 * ε_P)) := by
      calc (1 / (24 * ε_P)) ^ (8 : ℕ)
          ≤ (Real.exp (1 / (24 * ε_P))) ^ (8 : ℕ) :=
            pow_le_pow_left₀ (by positivity) h1 8
        _ = Real.exp (8 * (1 / (24 * ε_P))) := (Real.exp_nat_mul _ 8).symm
        _ = Real.exp (1 / (3 * ε_P)) := by congr 1; ring
    have h3 : Real.exp (- 1 / (3 * ε_P)) * Real.exp (1 / (3 * ε_P)) = 1 := by
      rw [← Real.exp_add]
      have h0 : - 1 / (3 * ε_P) + 1 / (3 * ε_P) = 0 := by ring
      rw [h0, Real.exp_zero]
    have hm := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (- 1 / (3 * ε_P))).le
    rw [h3] at hm
    have hrew : Real.exp (- 1 / (3 * ε_P)) * (1 / (24 * ε_P)) ^ (8 : ℕ) =
        Real.exp (- 1 / (3 * ε_P)) / ((24 : ℝ) ^ (8 : ℕ) * ε_P ^ (8 : ℕ)) := by ring
    rw [hrew] at hm
    exact (div_le_one (by positivity)).mp hm
  have hcoef_lt :
      (C_def / ε_P ^ (6 : ℕ)) * Real.exp (- 1 / (3 * ε_P)) <
        (1 / 40000 : ℝ) * iwaniecFixedEpsAllowance ε_P := by
    unfold iwaniecFixedEpsAllowance
    have h1 : (C_def / ε_P ^ (6 : ℕ)) * Real.exp (- 1 / (3 * ε_P)) ≤
        C_def * (24 : ℝ) ^ (8 : ℕ) * ε_P ^ (2 : ℕ) := by
      calc (C_def / ε_P ^ (6 : ℕ)) * Real.exp (- 1 / (3 * ε_P))
          ≤ (C_def / ε_P ^ (6 : ℕ)) * ((24 : ℝ) ^ (8 : ℕ) * ε_P ^ (8 : ℕ)) :=
            mul_le_mul_of_nonneg_left hexp_e8 (by positivity)
        _ = C_def * (24 : ℝ) ^ (8 : ℕ) * ε_P ^ (2 : ℕ) := by
            field_simp [hεP_pos.ne']
    have h2 : ε_P * (10000 * C_def * (24 : ℝ) ^ (8 : ℕ) + 1) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp hεP_small
    have h3 : C_def * (24 : ℝ) ^ (8 : ℕ) * ε_P ≤ 1 / 10000 := by
      nlinarith only [h2, hεP_pos]
    have hm := mul_le_mul_of_nonneg_right h3 hεP_pos.le
    nlinarith only [h1, hm, hεP_pos]
  filter_upwards [Filter.eventually_ge_atTop 16,
    hexp_bd hK hεP_pos hεP_5k hm₀_lo hm₀_hi hK_lo hK_hi] with N hN16 ⟨_, _, hbd⟩
  have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
    unfold twinSieveScale
    have hC₂ := twinPrimeConstantC2_pos
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    positivity
  exact lt_of_le_of_lt hbd (mul_lt_mul_of_pos_right hcoef_lt hW_pos)


/-! ### Part 3: Untruncated Support Identities (Eliminating External `D_cap`), Exact Pascadi Eq. (4.6)
`(1, 15, 40) * ε` Triple-Convolution Margins, and Section 5.2 Prime Triple-Convolution Master
Theorem at `θ_E = 39 / 200` -/

/-- **Cutoff-Free Untruncated Prime Discrepancy Sum
(Addressing Early Draft Feedback #26, Risk 2 & Suggestion 2)**:
Evaluates `∑_{q ≥ 1} w(q) * pascadiSingleModulusPrimeDiscrepancy D N q` without any external level
cap `D_cap` by summing over `Finset.Icc 1 N` (which coincides identically with `Finset.Icc 1 Q` for
every `Q ≥ N` whenever `w` is supported on `[1, N]`, including every Eq. (4.6) triple convolution
by `IsPascadiEq46TripleConvolution.eq_zero_of_gt`). -/
noncomputable def pascadiUntruncatedSignedDiscrepancy
    (D N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N, w q * pascadiSingleModulusPrimeDiscrepancy D N q

theorem pascadiUntruncatedSignedDiscrepancy_eq_Icc_of_ge
    {N Q : ℕ} (D : ℕ) (w : ℕ → ℝ)
    (hNQ : N ≤ Q) (hsupp : ∀ q : ℕ, N < q → w q = 0) :
    (∑ q ∈ Finset.Icc 1 Q, w q * pascadiSingleModulusPrimeDiscrepancy D N q) =
      pascadiUntruncatedSignedDiscrepancy D N w := by
  unfold pascadiUntruncatedSignedDiscrepancy
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNQ) fun q hqQ hnotN => ?_
  rcases Finset.mem_Icc.mp hqQ with ⟨hq1, _⟩
  have hgt : N < q := by
    by_contra hle
    exact hnotN (Finset.mem_Icc.mpr ⟨hq1, not_lt.mp hle⟩)
  rw [hsupp q hgt, zero_mul]

theorem pascadiFlatSignedDiscrepancy_eq_untruncated
    {D_cap N : ℕ} (D : ℕ) (w : ℕ → ℝ)
    (hcap : D_cap ≤ N) (hsupp : ∀ q : ℕ, D_cap < q → w q = 0) :
    pascadiFlatSignedDiscrepancy D_cap D N w =
      pascadiUntruncatedSignedDiscrepancy D N w := by
  unfold pascadiFlatSignedDiscrepancy pascadiUntruncatedSignedDiscrepancy
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hcap) fun q hqN hnotCap => ?_
  rcases Finset.mem_Icc.mp hqN with ⟨hq1, _⟩
  have hgt : D_cap < q := by
    by_contra hle
    exact hnotCap (Finset.mem_Icc.mpr ⟨hq1, not_lt.mp hle⟩)
  rw [hsupp q hgt, zero_mul]

/-- Every base slab piece `iwaniecBaseSlabPiece G M m₀ D_pre D₀ S` vanishes identically for all
`d > D₀` (confirming that `D₀` is the natural support bound of `iwaniecBaseSlabPiece`, not an
external truncation). -/
theorem iwaniecBaseSlabPiece_eq_zero_of_gt
    {G : ℕ → ℕ} {M m₀ D_pre D₀ d : ℕ} (S : Finset ℕ)
    (hmono : ∀ k < M, G k ≤ G (k + 1)) (hm₀_le : m₀ ≤ M)
    (hD₀ : 1 ≤ D₀) (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hD_geom : 1 ≤ D₀ / D_pre) (hP0_sq : (G m₀) ^ 2 ≤ D₀ / D_pre)
    (hgt : D₀ < d) :
    iwaniecBaseSlabPiece G M m₀ D_pre D₀ S d = 0 := by
  unfold iwaniecBaseSlabPiece
  split_ifs with h
  · refine iwaniecBaseLowerWeight_eq_zero_of_not_inPascadiDWellNat
      hmono hm₀_le hD_pre hG0_sq hD_geom hP0_sq fun hwell => ?_
    have hle := InPascadiDWellNat.le hD₀ hwell
    omega
  · rfl

/-- Every slab-uniform collar slab piece `iwaniecSlabUniformCollarSlabPiece G M m₀ j D_pre D_j S`
vanishes identically for all `d > D_j`. -/
theorem iwaniecSlabUniformCollarSlabPiece_eq_zero_of_gt
    {G : ℕ → ℕ} {M m₀ j D_pre D_j d : ℕ} (S : Finset ℕ)
    (hmono : ∀ k < M, G k ≤ G (k + 1)) (hmj_le : m₀ + j ≤ M)
    (hDj : 1 ≤ D_j) (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hgt : D_j < d) :
    iwaniecSlabUniformCollarSlabPiece G M m₀ j D_pre D_j S d = 0 := by
  unfold iwaniecSlabUniformCollarSlabPiece
  split_ifs with h
  · refine iwaniecSlabUniformCollarProductWeight_eq_zero_of_not_inPascadiDWellNat
      hmono (mono_step_p50 hmono (Nat.zero_le _) hmj_le) hD_pre hG0_sq fun hwell => ?_
    have hle := InPascadiDWellNat.le hDj hwell
    omega
  · rfl

/-- **Exact Pascadi Eq. (4.6) (`arXiv:2505.00653`, Proposition 4.4, p. 20) `1`-Bounded Triple
Dirichlet Convolution with Literal `(1, 15, 40) * ε` Exponent Margins
(Addressing Early Draft Feedback #26, Risk 2 & Suggestion 2)**:
`w = α₁ * α₂ * α₃` on `ℕ_{≥ 1}` where `|α_i| ≤ 1`, `α_i` is supported on `[1, Q_i]`, and
`Q₁ ≤ M / x ^ ε`, `M ^ 2 * Q₂ * Q₃ ^ 2 ≤ x ^ (1 - 15 * ε)`,
`M ^ 2 * Q₂ ^ 5 * Q₃ ^ 2 ≤ x ^ (2 - 40 * ε)`. -/
def IsPascadiEq46TripleConvolution (x M ε : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ (Q₁ Q₂ Q₃ : ℝ) (α₁ α₂ α₃ : ℕ → ℝ),
    1 ≤ Q₁ ∧ 1 ≤ Q₂ ∧ 1 ≤ Q₃ ∧
    Q₁ ≤ M / x ^ ε ∧
    M ^ 2 * Q₂ * Q₃ ^ 2 ≤ x ^ (1 - 15 * ε) ∧
    M ^ 2 * Q₂ ^ 5 * Q₃ ^ 2 ≤ x ^ (2 - 40 * ε) ∧
    (∀ n : ℕ, |α₁ n| ≤ 1 ∧ (n = 0 ∨ Q₁ < (n : ℝ) → α₁ n = 0)) ∧
    (∀ n : ℕ, |α₂ n| ≤ 1 ∧ (n = 0 ∨ Q₂ < (n : ℝ) → α₂ n = 0)) ∧
    (∀ n : ℕ, |α₃ n| ≤ 1 ∧ (n = 0 ∨ Q₃ < (n : ℝ) → α₃ n = 0)) ∧
    ∀ n : ℕ, 1 ≤ n →
      w n = ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ (n / d₁).divisors,
        α₁ d₁ * α₂ d₂ * α₃ ((n / d₁) / d₂)

/-- Every uniform-`δ` triple convolution `IsOneBoundedPascadiTripleConvolution x M (40 * ε) w`
satisfies Pascadi's literal Eq. (4.6) `(1, 15, 40) * ε` margins `IsPascadiEq46TripleConvolution x M ε w`,
and the Type II scale intervals `[x^(2 * (40 * ε)), x^(1/3 + 40 * ε)]` and
`[x^(80 * ε), x^(1/3 + 40 * ε)]` coincide identically. -/
theorem IsOneBoundedPascadiTripleConvolution.toEq46
    {x M ε : ℝ} {w : ℕ → ℝ}
    (hx1 : 1 ≤ x) (hε_pos : 0 < ε)
    (htrip : IsOneBoundedPascadiTripleConvolution x M (40 * ε) w) :
    IsPascadiEq46TripleConvolution x M ε w := by
  rcases htrip with
    ⟨Q₁, Q₂, Q₃, α₁, α₂, α₃, hQ₁1, hQ₂1, hQ₃1, hQ₁, hM₂₃a, hM₂₃b, hα₁, hα₂, hα₃, hw⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ M / x ^ (40 * ε) := le_trans zero_le_one (hQ₁1.trans hQ₁)
    exact (div_nonneg_iff.mp h1).resolve_right (fun h => by
      linarith [Real.rpow_pos_of_pos hx_pos (40 * ε), h.2]) |>.1
  have hQ₁' : Q₁ ≤ M / x ^ ε :=
    hQ₁.trans (div_le_div_of_nonneg_left hM_nn (Real.rpow_pos_of_pos hx_pos ε)
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_pos])))
  have hM₂₃a' : M ^ 2 * Q₂ * Q₃ ^ 2 ≤ x ^ (1 - 15 * ε) :=
    hM₂₃a.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_pos]))
  exact ⟨Q₁, Q₂, Q₃, α₁, α₂, α₃, hQ₁1, hQ₂1, hQ₃1, hQ₁', hM₂₃a', hM₂₃b, hα₁, hα₂, hα₃, hw⟩

/-- Every Eq. (4.6) triple convolution `IsPascadiEq46TripleConvolution x M ε w` at any scale
`M ≥ x ^ (80 * ε)` (`x ≥ 1`, `ε > 0`) vanishes identically for all `n : ℕ` with `x < (n : ℝ)`
(because `Q₁ * Q₂ * Q₃ ≤ x ^ (1 - 96 * ε) ≤ x`). -/
theorem IsPascadiEq46TripleConvolution.eq_zero_of_gt
    {x M ε : ℝ} {w : ℕ → ℝ} {n : ℕ}
    (hx1 : 1 ≤ x) (hε_pos : 0 < ε) (hM_lo : x ^ (80 * ε) ≤ M)
    (htrip : IsPascadiEq46TripleConvolution x M ε w)
    (hgt : x < (n : ℝ)) :
    w n = 0 := by
  rcases htrip with
    ⟨Q₁, Q₂, Q₃, α₁, α₂, α₃, hQ₁1, hQ₂1, hQ₃1, hQ₁, hM₂₃a, _, hα₁, hα₂, hα₃, hw⟩
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt hx1 hgt
    exact_mod_cast this.le
  rw [hw n hn1]
  refine Finset.sum_eq_zero fun d₁ hd₁ => Finset.sum_eq_zero fun d₂ hd₂ => ?_
  by_contra hnz
  have h1_nz : α₁ d₁ ≠ 0 := fun h => hnz (by rw [h, zero_mul, zero_mul])
  have h2_nz : α₂ d₂ ≠ 0 := fun h => hnz (by rw [h, mul_zero, zero_mul])
  set d₃ : ℕ := (n / d₁) / d₂
  have h3_nz : α₃ d₃ ≠ 0 := by
    intro h
    apply hnz
    dsimp [d₃] at h
    rw [h, mul_zero]
  have hd₁_le : (d₁ : ℝ) ≤ Q₁ := not_lt.mp fun h => h1_nz ((hα₁ d₁).2 (Or.inr h))
  have hd₂_le : (d₂ : ℝ) ≤ Q₂ := not_lt.mp fun h => h2_nz ((hα₂ d₂).2 (Or.inr h))
  have hd₃_le : (d₃ : ℝ) ≤ Q₃ := not_lt.mp fun h => h3_nz ((hα₃ d₃).2 (Or.inr h))
  have hd₁_dvd : d₁ ∣ n := (Nat.mem_divisors.mp hd₁).1
  have hd₂_dvd : d₂ ∣ (n / d₁) := (Nat.mem_divisors.mp hd₂).1
  have hmul_n : d₁ * (d₂ * d₃) = n := by
    dsimp [d₃]
    rw [Nat.mul_div_cancel' hd₂_dvd, Nat.mul_div_cancel' hd₁_dvd]
  have hn_le_Q : (n : ℝ) ≤ Q₁ * (Q₂ * Q₃) := by
    rw [← hmul_n]; push_cast
    exact mul_le_mul hd₁_le
      (mul_le_mul hd₂_le hd₃_le (Nat.cast_nonneg _) (le_trans zero_le_one hQ₂1))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (le_trans zero_le_one hQ₁1)
  have hM_ge1 : 1 ≤ M := (Real.one_le_rpow hx1 (by positivity)).trans hM_lo
  have hxε_ge1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε_pos.le
  have hQ₁_xε : Q₁ * x ^ ε ≤ M := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hxε_ge1)).mp hQ₁
  have hQ_prod_nn : 0 ≤ Q₁ * (Q₂ * Q₃) := by positivity
  have hQ₂₃_nn : 0 ≤ M * (Q₂ * Q₃) := by positivity
  have hMx_ge1 : 1 ≤ M * x ^ ε := one_le_mul_of_one_le_of_one_le hM_ge1 hxε_ge1
  have hQ₃_sq : Q₃ ≤ Q₃ ^ 2 := by nlinarith only [hQ₃1]
  have hx_15 : x ^ (1 - 15 * ε) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_pos] : 1 - 15 * ε ≤ 1)).trans_eq
      (Real.rpow_one x)
  have hQ_le_x : Q₁ * (Q₂ * Q₃) ≤ x := by
    calc Q₁ * (Q₂ * Q₃)
        ≤ (M * x ^ ε) * (Q₁ * (Q₂ * Q₃)) := le_mul_of_one_le_left hQ_prod_nn hMx_ge1
      _ = (Q₁ * x ^ ε) * (M * (Q₂ * Q₃)) := by ring
      _ ≤ M * (M * (Q₂ * Q₃)) := mul_le_mul_of_nonneg_right hQ₁_xε hQ₂₃_nn
      _ = (M ^ 2 * Q₂) * Q₃ := by ring
      _ ≤ (M ^ 2 * Q₂) * Q₃ ^ 2 :=
          mul_le_mul_of_nonneg_left hQ₃_sq (mul_nonneg (sq_nonneg M) (le_trans zero_le_one hQ₂1))
      _ = M ^ 2 * Q₂ * Q₃ ^ 2 := by ring
      _ ≤ x ^ (1 - 15 * ε) := hM₂₃a
      _ ≤ x := hx_15
  linarith only [hgt, hn_le_Q, hQ_le_x]

/-- **Pascadi Section 5.2 / Eq. (4.6) Cutoff-Free Prime Triple-Convolution Equidistribution
Hypothesis (`arXiv:2505.00653`, Proposition 4.4 Eq. (4.6) & Section 5.2 / Theorem 5.4,
Addressing Early Draft Feedback #26, Risk 2 & Suggestion 2)**:
Transparently represents the Section 5.2 prime-indicator (Heath-Brown) lift of Pascadi's smooth
dispersion estimate Eq. (4.6) with literal `(1, 15, 40) * ε` margins across Type II scales
`M_scale ∈ [N ^ (80 * ε), N ^ (1 / 3 + 40 * ε)]`, evaluated directly on the **cutoff-free** sum
`pascadiUntruncatedSignedDiscrepancy` with zero external `D_cap` truncation parameter. -/
def PascadiSection52UntruncatedPrimeTripleEquidistribution (ε : ℝ) : Prop :=
  ∀ (w : ℕ → ℕ → ℝ),
    (∀ᶠ N : ℕ in Filter.atTop,
      ∀ M_scale : ℝ,
        (N : ℝ) ^ (80 * ε) ≤ M_scale → M_scale ≤ (N : ℝ) ^ ((1 / 3 : ℝ) + 40 * ε) →
        IsPascadiEq46TripleConvolution (N : ℝ) M_scale ε (w N)) →
    Tendsto
      (fun N : ℕ =>
        |pascadiUntruncatedSignedDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N (w N)| /
          twinSieveScale twinPrimeConstantC2 N)
      atTop (𝓝 0)

/-- **`θ_E = 39 / 200` Sub-BV Bilinear Master Theorem Wired Directly to Cutoff-Free
`PascadiSection52UntruncatedPrimeTripleEquidistribution (ε_P / 960)`
(Addressing Early Draft Feedback #26, Risk 2 & Suggestion 2)**:
Replaces `PascadiProp44TripleConvolutionEquidistribution (ε_P / 24)` (and its external `D_cap`
parameter) by the cutoff-free `PascadiSection52UntruncatedPrimeTripleEquidistribution (ε_P / 960)`
matching Pascadi Eq. (4.6)'s literal `(1, 15, 40) * ε` margins across
`M_scale ∈ [N ^ (80 * ε), N ^ (1 / 3 + 40 * ε)]`, using `iwaniecBaseSlabPiece_eq_zero_of_gt` and
`iwaniecSlabUniformCollarSlabPiece_eq_zero_of_gt` to identify `pascadiFlatSignedDiscrepancy` with
`pascadiUntruncatedSignedDiscrepancy` without artificial truncation. -/
theorem twinPrimeConjecture_at_39_200_of_untruncatedSection52PrimeTripleEquidistribution_collisionRem_preSievedDensity_motohashi116_and_quotientVariance
    {C_BV C_ms C_var C_conv ε_P : ℝ}
    (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (_hCvar : 0 ≤ C_var) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d → ∀ K ∈ Finset.Ioc A X,
      |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)),
        M_BV X d) ≤ C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (hpbv49 : Tendsto
      (fun N : ℕ =>
        (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N d|) /
        twinSieveScale twinPrimeConstantC2 N)
      atTop (𝓝 0))
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (hpasc_sec52 : PascadiSection52UntruncatedPrimeTripleEquidistribution (ε_P / 960))
    (hregime :
      ∀ (m₀ K_geom : ℕ), 0 < m₀ → 1 ≤ K_geom →
      (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
      pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
      (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
      pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
      ∃ E_iwaniec_main : ℕ → ℝ,
        Tendsto (fun N : ℕ => |E_iwaniec_main N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) ∧
        ∃ᶠ N : ℕ in atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let E₀ := R_scale (39 / 200) N
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let P := fun j => G (m₀ + j)
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D₀ := pascadiBaseLevel ε_P N
          let D_col := pascadiGeomCollarLevel ε_P m₀ N
          ((iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
              iwaniecFixedEpsAllowance ε_P) *
            twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
            ((∑ d ∈ pascadiBaseSupport D₀,
                iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
              ∑ j ∈ Finset.range K_geom,
                ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
                  ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                    iwaniecSlabUniformCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
                      (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
          (|pascadiFlatSignedDiscrepancy D₀ z N
              (iwaniecBaseCollisionPiece G M_top m₀ D_pre D₀)| +
            ∑ j ∈ Finset.range K_geom,
              |pascadiFlatSignedDiscrepancy (D_col j) z N
                (iwaniecSlabUniformCollarCollisionPiece G M_top (P j) (P (j + 1)) D_pre (D_col j))|) ≤
            (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ∧
          weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
            C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
          (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
            bilinearR12DyadicQuotientNormalizedPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
              C_var * (N : ℝ) ^ 2 /
                ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
          -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
            centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) :
    TwinPrimeConjecture := by
  rcases exists_pascadiTheorem54_geometric_collar_indices hεP_pos
    (hεP_hi.trans (by norm_num : (1 / 5000 : ℝ) ≤ 1 / 100)) with
    ⟨m₀, K_geom, hm₀_pos, hK, hm₀_lo, hm₀_hi, hK_lo, hK_hi⟩
  rcases hregime m₀ K_geom hm₀_pos hK hm₀_lo hm₀_hi hK_lo hK_hi with
    ⟨E_iwaniec_main, hoW_main, hfreq⟩
  have hC₂ : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr_gap_R : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  have hnet_pos := iwaniecPreSievedSubBV484NetBudget_gt_pos
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hev_valid := eventually_iwaniecGeomSlab_and_preSieve_levels_valid
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hev_decomp := eventually_iwaniecSlabUniform_flatDecomp_subBV49_and_tripleConvolutions
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have h40_eq : 40 * (ε_P / 960) = ε_P / 24 := by ring
  have h80_eq : 80 * (ε_P / 960) = 2 * (ε_P / 24) := by ring
  -- Discharge the finite `N`-independent sum of large base slab pieces via `hpasc_sec52`:
  have hoW_large_base :
      Tendsto
        (fun N : ℕ =>
          ∑ S ∈ largeBaseSlabSets ε_P m₀,
            |pascadiFlatSignedDiscrepancy (pascadiBaseLevel ε_P N)
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
              (iwaniecBaseSlabPiece (iwaniecGeomSlabEndpoint ε_P N) (m₀ + K_geom) m₀
                (iwaniecPreSieveLevel ε_P N) (pascadiBaseLevel ε_P N) S)| /
            twinSieveScale twinPrimeConstantC2 N)
        atTop (𝓝 0) := by
    have hpiece : ∀ S ∈ largeBaseSlabSets ε_P m₀,
        Tendsto
          (fun N : ℕ =>
            |pascadiFlatSignedDiscrepancy (pascadiBaseLevel ε_P N)
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
              (iwaniecBaseSlabPiece (iwaniecGeomSlabEndpoint ε_P N) (m₀ + K_geom) m₀
                (iwaniecPreSieveLevel ε_P N) (pascadiBaseLevel ε_P N) S)| /
            twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) := by
      intro S hS
      have hut := hpasc_sec52
        (fun N => iwaniecBaseSlabPiece (iwaniecGeomSlabEndpoint ε_P N) (m₀ + K_geom) m₀
          (iwaniecPreSieveLevel ε_P N) (pascadiBaseLevel ε_P N) S)
        (by
          filter_upwards [Filter.eventually_ge_atTop 1, hev_decomp] with N hN1 hN M_scale hlo hhi
          rw [h80_eq] at hlo
          rw [h40_eq] at hhi
          exact IsOneBoundedPascadiTripleConvolution.toEq46
            (Nat.one_le_cast.mpr hN1) (by positivity)
            (h40_eq.symm ▸ (hN.2.2.2.2.2 M_scale hlo hhi).1 S hS))
      refine hut.congr' ?_
      filter_upwards [hev_valid, hev_decomp] with N
        ⟨_, hG_mono, hDpre_1, hG0_sq, _, _, hD0_1, hD0_div_1, hGm0_sq, _⟩ hdec
      rw [pascadiFlatSignedDiscrepancy_eq_untruncated _ _ hdec.1
        (fun q hq => iwaniecBaseSlabPiece_eq_zero_of_gt S hG_mono (by omega)
          hD0_1 hDpre_1 hG0_sq hD0_div_1 hGm0_sq hq)]
    simpa using tendsto_finsetSum (largeBaseSlabSets ε_P m₀) hpiece
  -- Discharge the finite `N`-independent sum of collar slab pieces via `hpasc_sec52`:
  have hoW_collars :
      Tendsto
        (fun N : ℕ =>
          ∑ j ∈ Finset.range K_geom,
            ∑ S ∈ (Finset.range (m₀ + j)).powerset,
              |pascadiFlatSignedDiscrepancy (pascadiGeomCollarLevel ε_P m₀ N j)
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
                (iwaniecSlabUniformCollarSlabPiece (iwaniecGeomSlabEndpoint ε_P N)
                  (m₀ + K_geom) m₀ j (iwaniecPreSieveLevel ε_P N)
                  (pascadiGeomCollarLevel ε_P m₀ N j) S)| /
              twinSieveScale twinPrimeConstantC2 N)
        atTop (𝓝 0) := by
    have hinner : ∀ j ∈ Finset.range K_geom,
        Tendsto
          (fun N : ℕ =>
            ∑ S ∈ (Finset.range (m₀ + j)).powerset,
              |pascadiFlatSignedDiscrepancy (pascadiGeomCollarLevel ε_P m₀ N j)
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
                (iwaniecSlabUniformCollarSlabPiece (iwaniecGeomSlabEndpoint ε_P N)
                  (m₀ + K_geom) m₀ j (iwaniecPreSieveLevel ε_P N)
                  (pascadiGeomCollarLevel ε_P m₀ N j) S)| /
              twinSieveScale twinPrimeConstantC2 N)
          atTop (𝓝 0) := fun j hj => by
      have hj_lt : j < K_geom := Finset.mem_range.mp hj
      have hpiece : ∀ S ∈ (Finset.range (m₀ + j)).powerset,
          Tendsto
            (fun N : ℕ =>
              |pascadiFlatSignedDiscrepancy (pascadiGeomCollarLevel ε_P m₀ N j)
                ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
                (iwaniecSlabUniformCollarSlabPiece (iwaniecGeomSlabEndpoint ε_P N)
                  (m₀ + K_geom) m₀ j (iwaniecPreSieveLevel ε_P N)
                  (pascadiGeomCollarLevel ε_P m₀ N j) S)| /
              twinSieveScale twinPrimeConstantC2 N)
            atTop (𝓝 0) := by
        intro S hS
        have hut := hpasc_sec52
          (fun N => iwaniecSlabUniformCollarSlabPiece (iwaniecGeomSlabEndpoint ε_P N)
            (m₀ + K_geom) m₀ j (iwaniecPreSieveLevel ε_P N)
            (pascadiGeomCollarLevel ε_P m₀ N j) S)
          (by
            filter_upwards [Filter.eventually_ge_atTop 1, hev_decomp] with N hN1 hN M_scale hlo hhi
            rw [h80_eq] at hlo
            rw [h40_eq] at hhi
            exact IsOneBoundedPascadiTripleConvolution.toEq46
              (Nat.one_le_cast.mpr hN1) (by positivity)
              (h40_eq.symm ▸ (hN.2.2.2.2.2 M_scale hlo hhi).2 j hj S hS))
        refine hut.congr' ?_
        filter_upwards [hev_valid, hev_decomp] with N
          ⟨_, hG_mono, hDpre_1, hG0_sq, _, _, _, _, _, hcol_lvl⟩ hdec
        rw [pascadiFlatSignedDiscrepancy_eq_untruncated _ _ (hdec.2.1 j hj).1
          (fun q hq => iwaniecSlabUniformCollarSlabPiece_eq_zero_of_gt S hG_mono (by omega)
            (hcol_lvl j hj).1 hDpre_1 hG0_sq hq)]
      simpa using tendsto_finsetSum (Finset.range (m₀ + j)).powerset hpiece
    simpa using tendsto_finsetSum (Finset.range K_geom) hinner
  have hev1 := hoW_main.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev2_base := hoW_large_base.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000))
  have hev2_col := hoW_collars.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4000))
  have hev3 := hpbv49.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := twinPrimeConstantC2)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev_all : ∀ᶠ N : ℕ in atTop,
      (let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
       let E₀ := R_scale (39 / 200) N
       let G := iwaniecGeomSlabEndpoint ε_P N
       let M_top := m₀ + K_geom
       let P := fun j => G (m₀ + j)
       let D_pre := iwaniecPreSieveLevel ε_P N
       let D₀ := pascadiBaseLevel ε_P N
       let D_col := pascadiGeomCollarLevel ε_P m₀ N
       ((iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
           iwaniecFixedEpsAllowance ε_P) *
         twinSieveScale twinPrimeConstantC2 N - E_iwaniec_main N) ≤
         ((∑ d ∈ pascadiBaseSupport D₀,
             iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀ d * pascadiTotientMainTerm z N d) -
           ∑ j ∈ Finset.range K_geom,
             ∑ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
               ∑ c ∈ pascadiQuotientSupport (D_col j) p₁,
                 iwaniecSlabUniformCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
                   (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
       (|pascadiFlatSignedDiscrepancy D₀ z N
           (iwaniecBaseCollisionPiece G M_top m₀ D_pre D₀)| +
         ∑ j ∈ Finset.range K_geom,
           |pascadiFlatSignedDiscrepancy (D_col j) z N
             (iwaniecSlabUniformCollarCollisionPiece G M_top (P j) (P (j + 1)) D_pre (D_col j))|) ≤
         (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ∧
       weightedLongInnerTwoPointSqSum39_200 z E₀ N ≤
         C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
       (∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
         bilinearR12DyadicQuotientNormalizedPrimeVariance twinPrimeConstantC2 z E₀ z N k ≤
           C_var * (N : ℝ) ^ 2 /
             ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
       -(1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
         centeredRegimeIZeroSliceDiscrepancy twinPrimeConstantC2 z E₀ z N) →
      (2 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          2 * ((siftedTriprimeShifts ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) -
          ((∑ p ∈ siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            liouvilleSign (p + 2) : ℤ) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      hev_valid,
      hev_decomp,
      (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
      hr_gap_R.eventually_ge_atTop 4,
      eventually_selbergTriprimeMainTerm_le_at_twinPrimeConstantC2,
      eventually_triprimeShortPrimeUncovered_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num),
      eventually_triprimeSubTopBoxes_triples_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn,
      eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiConvolutionBV
        hCconv hmoto116,
      eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
        (C₂ := twinPrimeConstantC2) (C_M2 := 2 * Real.sqrt C_conv) (ε₀ := (1 / 2000 : ℝ))
        1 (by norm_num : 41 ≤ 42) hC₂ (by positivity) (by norm_num),
      eventually_dyadicPrimeVariance_two_way_transfer_at_39_200 hC₂,
      eventually_abs_centeredBilinearR12Discrepancy_lt_of_dyadicPrimeVariance
        (C₂ := twinPrimeConstantC2) (C_var := 2 * C_var + 1) (ε₀ := (1 / 4000 : ℝ))
        hC₂ (by positivity) (by norm_num),
      eventually_sum_siftedTwinCandidates_liouville_le_neg_82_div_1000_of_centeredBilinearR12_le
        hC₂ hCBV hCms M_BV hM_nn hM_ap hbv49,
      hev1, hev2_base, hev2_col, hev3]
      with N hN16
        ⟨_, hG_mono, hDpre_1, hG0_sq, hGm0_3, hz_le_PK, hD0_1, hD0_div_1, hGm0_sq, _⟩
        ⟨_, hcol_valid, hbase_flat, hcol_flat, hsmall_bv, _⟩
        hz3 hr_gap_4 hsw_main htri_unc htri_sub hbv_pr hbv_boxes
        hvar_xfer hdyad_imp hliouv_imp ho1 ho2_b ho2_c ho3
    rintro ⟨hiw_main, hcol_rem, hw2sq, hqvarN, hregI0_lo⟩
    dsimp only at ho1 ho2_b ho2_c ho3 hsw_main hbv_pr hvar_xfer hdyad_imp hliouv_imp
    dsimp only at hiw_main hcol_rem hw2sq hqvarN hregI0_lo hbase_flat hcol_flat hsmall_bv ⊢
    set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    set G := iwaniecGeomSlabEndpoint ε_P N
    set D_pre := iwaniecPreSieveLevel ε_P N
    set D₀ := pascadiBaseLevel ε_P N
    set D_col := pascadiGeomCollarLevel ε_P m₀ N
    set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
    set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
      unfold twinSieveScale
      have : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      positivity
    have hsieve := siftedTwinCandidates_ge_of_pascadiGeom_iwaniecSlabUniformWeights
      (D := z) (N := N) G hG_mono (by omega : 2 ≤ z) hD0_1 hDpre_1 hG0_sq hD0_div_1
      hGm0_sq hGm0_3 hz_le_PK D_col (fun j hj => (hcol_valid j hj).2)
    dsimp only at hsieve
    have hbase_abs :
        |pascadiBaseSignedDiscrepancy D₀ z N
          (iwaniecBaseLowerWeight G (m₀ + K_geom) (G (m₀ + 0)) D_pre D₀)| ≤
        |pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseCollisionPiece G (m₀ + K_geom) m₀ D_pre D₀)| +
        (∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun q => q % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy z N q|) +
        ∑ S ∈ largeBaseSlabSets ε_P m₀,
          |pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S)| := by
      rw [hbase_flat]
      have h1 := abs_add_le
        (pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseCollisionPiece G (m₀ + K_geom) m₀ D_pre D₀) +
          ∑ S ∈ smallBaseSlabSets ε_P m₀,
            pascadiFlatSignedDiscrepancy D₀ z N
              (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
        (∑ S ∈ largeBaseSlabSets ε_P m₀,
          pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
      have h2 := abs_add_le
        (pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseCollisionPiece G (m₀ + K_geom) m₀ D_pre D₀))
        (∑ S ∈ smallBaseSlabSets ε_P m₀,
          pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
      have h3 := Finset.abs_sum_le_sum_abs
        (fun S => pascadiFlatSignedDiscrepancy D₀ z N
          (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S))
        (largeBaseSlabSets ε_P m₀)
      linarith only [h1, h2, h3, hsmall_bv]
    have hcol_abs :
        (∑ j ∈ Finset.range K_geom,
          |pascadiProductSignedIntervalDiscrepancy (D_col j) (G (m₀ + j)) (G (m₀ + (j + 1))) z N
            (iwaniecSlabUniformCollarProductWeight G (m₀ + K_geom)
              (G (m₀ + j)) (G (m₀ + (j + 1))) D_pre (D_col j))|) ≤
        (∑ j ∈ Finset.range K_geom,
          |pascadiFlatSignedDiscrepancy (D_col j) z N
            (iwaniecSlabUniformCollarCollisionPiece G (m₀ + K_geom)
              (G (m₀ + j)) (G (m₀ + (j + 1))) D_pre (D_col j))|) +
        (∑ j ∈ Finset.range K_geom,
          ∑ S ∈ (Finset.range (m₀ + j)).powerset,
            |pascadiFlatSignedDiscrepancy (D_col j) z N
              (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [hcol_flat j hj]
      have h1 := abs_add_le
        (pascadiFlatSignedDiscrepancy (D_col j) z N
          (iwaniecSlabUniformCollarCollisionPiece G (m₀ + K_geom)
            (G (m₀ + j)) (G (m₀ + (j + 1))) D_pre (D_col j)))
        (∑ S ∈ (Finset.range (m₀ + j)).powerset,
          pascadiFlatSignedDiscrepancy (D_col j) z N
            (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S))
      have h2 := Finset.abs_sum_le_sum_abs
        (fun S => pascadiFlatSignedDiscrepancy (D_col j) z N
          (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S))
        ((Finset.range (m₀ + j)).powerset)
      linarith only [h1, h2]
    have hb_large_base :
        (∑ S ∈ largeBaseSlabSets ε_P m₀,
          |pascadiFlatSignedDiscrepancy D₀ z N
            (iwaniecBaseSlabPiece G (m₀ + K_geom) m₀ D_pre D₀ S)|) ≤
        (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      rw [← Finset.sum_div] at ho2_b
      exact ((div_lt_iff₀ hW_pos).mp ho2_b).le
    have hb_collars :
        (∑ j ∈ Finset.range K_geom,
          ∑ S ∈ (Finset.range (m₀ + j)).powerset,
            |pascadiFlatSignedDiscrepancy (D_col j) z N
              (iwaniecSlabUniformCollarSlabPiece G (m₀ + K_geom) m₀ j D_pre (D_col j) S)|) ≤
        (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      simp_rw [← Finset.sum_div] at ho2_c
      exact ((div_lt_iff₀ hW_pos).mp ho2_c).le
    have hb_sub :
        (∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun q => q % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy z N q|) ≤
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      ((div_lt_iff₀ hW_pos).mp ho3).le
    have hR1 : 1 ≤ R_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 2425 / 10000))
    have hDs1 : 1 ≤ D_sw :=
      Nat.le_floor (by simpa using Real.one_le_rpow hN1_r (by norm_num : (0 : ℝ) ≤ 485 / 1000))
    have hRD : R_sw ^ 2 ≤ D_sw := by
      refine Nat.le_floor ?_
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      calc ((R_sw ^ 2 : ℕ) : ℝ) = (R_sw : ℝ) ^ 2 := by push_cast; ring
        _ ≤ ((N : ℝ) ^ (2425 / 10000 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hflR 2
        _ = (N : ℝ) ^ (485 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (2425 / 10000 : ℝ)) 2,
              ← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hRz : R_sw < z := by
      have hflR : (R_sw : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) := Nat.floor_le (by positivity)
      have hflz := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hsp : (N : ℝ) ^ (27 / 100 : ℝ) =
          (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      have hr_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2425 / 10000 : ℝ) :=
        Real.one_le_rpow hN1_r (by norm_num)
      have hgap : (R_sw : ℝ) + 2 ≤ (N : ℝ) ^ (27 / 100 : ℝ) := by
        rw [hsp]
        have hmul4 : 4 * (N : ℝ) ^ (2425 / 10000 : ℝ) ≤
            (N : ℝ) ^ (275 / 10000 : ℝ) * (N : ℝ) ^ (2425 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_right hr_gap_4 (Real.rpow_nonneg hN_pos.le _)
        linarith only [hflR, hr_ge1, hmul4]
      have hlt_r : (R_sw : ℝ) < (z : ℝ) := by dsimp [z] at hflz ⊢; linarith only [hgap, hflz]
      exact_mod_cast hlt_r
    have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
      (z := z) (D := z) (N := N) (by omega : 1 ≤ z) hDs1
      (selbergTriprimeLambda R_sw)
      (sum_Icc_selbergTriprimeLambda_nonneg hRD)
      (fun p hp hzp =>
        sum_Icc_selbergTriprimeLambda_ge_one_of_prime_gt hR1 hRD p hp (lt_trans hRz hzp))
    have hsw_rem :
        |(∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d *
              ∑ b ∈ triprimeTopBandBoxes z z N, triprimeShortPrimeDiscrepancy z N b d)| ≤
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hbox_le : ∀ b ∈ triprimeTopBandBoxes z z N,
          |∑ d ∈ Finset.Icc 1 D_sw,
            selbergTriprimeLambda R_sw d * triprimeShortPrimeDiscrepancy z N b d| ≤
          maynardIIBoxPolylogBound (2 * Real.sqrt C_conv) 42 N b :=
        fun b hb => (Finset.abs_sum_le_sum_abs _ _).trans (hbv_pr b hb)
      refine (Finset.sum_le_sum hbox_le).trans ?_
      push_cast at hbv_boxes
      linarith only [hbv_boxes]
    have hT_hi :
        ((siftedTriprimeShifts z z N).card : ℝ) ≤
          (2 / (484 / 1000 : ℝ)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale twinPrimeConstantC2 N +
          (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      have hrem1 := (le_abs_self _).trans hsw_rem
      dsimp [Dfn, z] at htri_sub ⊢
      linarith only [hT_dec, htri_unc, htri_sub, hsw_main, hrem1]
    have hvarN : ∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z (R_scale (39 / 200) N) N),
        bilinearR12DyadicPrimeVariance twinPrimeConstantC2 z (R_scale (39 / 200) N) z N k ≤
          (2 * C_var + 1) * (N : ℝ) ^ 2 /
            ((((2 ^ k * R_scale (39 / 200) N : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11) :=
      fun k hk => (hvar_xfer k hk).1 C_var (hqvarN k hk)
    have hbilin_hi :
        centeredBilinearR12Discrepancy twinPrimeConstantC2 z (R_scale (39 / 200) N) z N ≤
          (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans (hdyad_imp hvarN).le
    have hliouv := hliouv_imp ⟨hw2sq, hbilin_hi, hregI0_lo⟩
    have hb1 : E_iwaniec_main N ≤ (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans ((div_lt_iff₀ hW_pos).mp ho1).le
    have hnet_w :
        (11 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N <
          (iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
              iwaniecFixedEpsAllowance ε_P) * twinSieveScale twinPrimeConstantC2 N -
            4 * ((1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N) +
            (82 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N -
            2 * ((2 / (484 / 1000 : ℝ)) *
              (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
              twinSieveScale twinPrimeConstantC2 N) := by
      have hm := mul_lt_mul_of_pos_right hnet_pos hW_pos
      linarith [hm]
    linarith only [hsieve, hbase_abs, hcol_abs, hb_large_base, hb_collars, hb_sub,
      hcol_rem, hiw_main, hT_hi, hliouv, hb1, hnet_w, hW_pos]
  exact (hfreq.and_eventually hev_all).mono fun N ⟨hcond, himp⟩ => himp hcond

end TruthMines.TwinPrimeParityBarrier
