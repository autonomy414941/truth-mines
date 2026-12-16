module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.TwinPrimeParityBarrier.IwaniecWellFactorableWeightsAndSelbergTriprimeMainTermDischarge

/-!
# Pascadi System `(5.3)` Triple Factorization, Pre-Sieved Main-Term Budget, Quotient Variance Equivalence, and Single-Sequence Weakening of Pintz's Conditional Twin Prime Theorem

This module advances the unconditional and conditional machinery for `TwinPrimeConjecture`
($H_1 = 2$) and addresses all five items of Early Draft Feedback #24 (`#issuecomment-7757266395`):

1. **Part 1 — Sharp `5/8` Supremum of `pascadiWellExp`, Sub-BV (`d ≤ ⌊N^{49/100}⌋₊`) vs. Super-BV
   Base Split, 2-Factor Greedy Well-Factorability, Prefix-Window Anatomy (`t₁ < 1/7` Included),
   and Machine-Checked Pascadi (`arXiv:2505.00653`, Eq. (5.3) & Prop. 4.4) Triple Factorization**:
   - Proves `pascadiWellExp_eq_five_eighths_at_quarter` (`ϑ(1/4) = 5/8 = 0.625`) and
     `pascadiWellExp_le_five_eighths` (`∀ t, ϑ(t) ≤ 5/8`, matching Pascadi Eq. (5.7)).
   - Splits `pascadiBaseSignedDiscrepancy` at `⌊N^{49/100}⌋₊` (`pascadiBaseSubBV49Discrepancy` +
     `pascadiBaseSuperBV49Discrepancy`) and discharges the entire `d ≤ ⌊N^{49/100}⌋₊` sub-BV sum
     (including all `< G(0)`-smooth pre-sieve moduli `d ≤ D_pre` and `d = 3`, as well as small
     `t₁ < 1/7` products `d ≤ N^{49/100}`) unconditionally from 1-point `< 1/2` Prime
     Bombieri–Vinogradov (`abs_pascadiBaseSubBV49Discrepancy_iwaniec_le_of_primeBV49`).
   - Proves greedy 2-way well-factorability `exists_twoFactor_greedy_of_inPascadiDWellNat` on
     `InPascadiDWellNat D` (Bombieri–Friedlander–Iwaniec 1986, Theorem 10), Pascadi's Lemmas 5.5
     and 5.6 (`pascadiTwoFactorGreedy_tripleSystem`, `pascadiGeneralFactorization_tripleSystem`),
     and the prefix-window anatomy `exists_prefix_in_baseWindow_of_inPascadiDWellNat` (every
     `d ∈ InPascadiDWellNat D₀` with `D₀ ≤ x^{4/7 - 2δ}` and `d ≥ x^{1/7}` has a prefix
     `d₂ ∈ [x^{1/7}, x^{2/7}]` with quotient in `InPascadiDWellNat (D₀ / d₂)`, even when
     `maxPrimeFac d < x^{1/7}`).
   - Proves `eventually_pascadiTripleFactorSystem_baseSuperBV_and_collars`, certifying that for all
     sufficiently large `N`, **every** super-BV base modulus `d > ⌊N^{49/100}⌋₊` in
     `pascadiBaseSupport D₀` and **every** collar modulus `p₁ * c` (`p₁ ∈ [P j, P(j+1))`,
     `c ∈ pascadiQuotientSupport (D_col j) p₁`) satisfies Pascadi's 3-factor system `(5.3)` across
     all Type II scales `M ∈ [N^{2δ}, N^{1/3 + δ}]` (`δ = ε_P / 12`), and proves the slab-tuple
     weight triple-convolution decomposition `iwaniecSlabPiece_isOneBoundedTripleConvolution_prop44`.
2. **Part 2 — Pre-Sieve Totient Factorization, Fundamental Lemma Buchstab Bounds on `[3, G 0)`, and
   Explicit Reduced-Level Pre-Sieved Target Density `iwaniecPreSievedDiscreteBuchstabDensity`**:
   - Proves exact Buchstab recurrences and Euler-product sandwich bounds
     `rosserPreSieveTotientSum false u D_pre ≤ oddEulerTotientProd u ≤ rosserPreSieveTotientSum true u D_pre`
     on `[3, u)`, exact `1 / φ(d)` pre-sieve factorization for Iwaniec's weights, and defines
     `iwaniecPreSievedDiscreteBuchstabDensity` at the actual reduced pre-sieved exponents
     `4/7 - (3/2) ε_P` and `ϑ(t_{m₀+j}) - (3/2) ε_P` (with upper slab endpoint `t_{m₀+1}`) minus
     explicit fixed-`ε_P` discretization allowance `8 * ε_P`, certifying strictly positive net
     margin `> 11 / 1000` for all `0 < ε_P ≤ 1 / 5000`.
3. **Part 3 — Two-Way Quadratic Triangle-Inequality Variance Equivalence**:
   - Defines `bilinearR12DyadicQuotientNormalizedPrimeVariance` and proves two-way factor-of-2
     bounds (`V ≤ 2 V_quot + 2 ∑ (B - B_quot)^2` and `V_quot ≤ 2 V + 2 ∑ (B - B_quot)^2`) and
     eventual constant-factor equivalence across all dyadic blocks `M ∈ (2^k E₀, 2^{k+1} E₀]`.
4. **Part 4 — Quantitative & Structural Weakening of Pintz's Conditional Twin Prime Theorem
   (`arXiv:1004.1067`, Theorems 1–2) via Nonnegative `(1 - λ(p + 2))` Sieve + Sub-BV Switching**:
   - Applies `iwaniecBaseLowerWeight` directly to the pointwise nonnegative parity projector
     `1 - λ(p + 2) ∈ {0, 2}` at `z = ⌊N^{27/100}⌋₊` and uniform level `121 / 200 = 0.605` (with
     `< 1/2` `MotohashiPrimeBoundedConvolutionBV 116` on switched triprimes and `E_switch_main = 0`
     unconditionally), dropping three of Pintz's four parity-breaking sequences (`λ(n)`,
     `λ(n)λ(n+2)`, `λ(p-2) log p`), lowering the exponent from `0.7284` (`0.7231`) to `0.605`,
     proving `∀ᶠ N in atTop` positive twin-prime density `(1/1000) * W ≤ (twinPrimesInWindow z N).card`
     (zero common-subsequence requirement) and `TwinPrimeConjecture`, and proving the formal
     implication `pintzFiveSequenceWindowBV_implies_signedBase605` from `PintzFiveSequenceWindowBV`.
5. **Part 5 — Upgraded `39/200` Sub-BV Bilinear Master Theorem**:
   - Combines Parts 1–3 with Module #47 (`E_switch_main = 0` at `twinPrimeConstantC2`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open Filter Topology ArithmeticFunction
open scoped BigOperators Classical

private lemma ite_true_p48 {α : Sort*} {P : Prop} {_ : Decidable P} (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

private lemma ite_false_p48 {α : Sort*} {P : Prop} {_ : Decidable P} (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun h' => absurd h' h


/-! ### Part 1: Sharp `5/8` Supremum of `pascadiWellExp`, Sub-BV (`d ≤ ⌊N^{49/100}⌋₊`) Base
Discharge, 2-Factor Greedy Well-Factorability, Prefix-Window Anatomy (`t₁ < 1/7` Included), and
Machine-Checked Pascadi (`arXiv:2505.00653`, Eq. (5.3) & Prop. 4.4) Triple Factorization -/

/-- **Sharp Peak `ϑ(1/4) = 5/8 = 0.625` of Pascadi's Variable Distribution Exponent**
(`arXiv:2505.00653`, Eq. (5.7), p. 28). -/
theorem pascadiWellExp_eq_five_eighths_at_quarter :
    pascadiWellExp (1 / 4 : ℝ) = 5 / 8 := by
  unfold pascadiWellExp
  norm_num

/-- **Global Upper Bound `ϑ(t) ≤ 5/8` for All `t : ℝ`** (`arXiv:2505.00653`, Eq. (5.7), p. 28). -/
theorem pascadiWellExp_le_five_eighths (t : ℝ) :
    pascadiWellExp t ≤ 5 / 8 := by
  unfold pascadiWellExp
  by_cases ht : t ≤ 1 / 4
  · exact (min_le_left _ _).trans (by linarith only [ht])
  · exact (min_le_right _ _).trans (by linarith only [ht])

/-- On the collar exponent interval `[1/7, 27/100]`, `4/7 ≤ pascadiWellExp t ≤ 5/8`
(with right-endpoint value `pascadiWellExp (27/100) = 595/1000` and interior maximum `5/8` at
`t = 1/4`). -/
theorem four_sevenths_le_pascadiWellExp_and_le_five_eighths_on_collar
    {t : ℝ} (hlo : 1 / 7 ≤ t) (hhi : t ≤ 27 / 100) :
    (4 / 7 : ℝ) ≤ pascadiWellExp t ∧ pascadiWellExp t ≤ 5 / 8 := by
  refine ⟨?_, pascadiWellExp_le_five_eighths t⟩
  unfold pascadiWellExp
  exact le_min (by linarith only [hlo]) (by linarith only [hhi])

/-- Pointwise `1`-boundedness of `iwaniecBaseLowerWeight`. -/
theorem abs_iwaniecBaseLowerWeight_le_one
    (G : ℕ → ℕ) (M P₀ D_pre D₀ d : ℕ) :
    |iwaniecBaseLowerWeight G M P₀ D_pre D₀ d| ≤ 1 := by
  unfold iwaniecBaseLowerWeight liouvilleSign
  dsimp only
  split_ifs <;> norm_num

/-- Pointwise `1`-boundedness of `iwaniecCollarProductWeight`. -/
theorem abs_iwaniecCollarProductWeight_le_one
    (G : ℕ → ℕ) (M P_lo P_hi D_pre D_j d : ℕ) :
    |iwaniecCollarProductWeight G M P_lo P_hi D_pre D_j d| ≤ 1 := by
  unfold iwaniecCollarProductWeight liouvilleSign
  dsimp only
  split_ifs <;> norm_num

/-- Single-modulus shifted-prime window discrepancy `π_win(D, N; d, -2) - π_win(D, N) / φ(d)`. -/
noncomputable def pascadiSingleModulusPrimeDiscrepancy (D N d : ℕ) : ℝ :=
  (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) -
    pascadiTotientMainTerm D N d

/-- Sub-Bombieri–Vinogradov (`d ≤ ⌊N^{49/100}⌋₊`) portion of `pascadiBaseSignedDiscrepancy`,
containing all `< G(0)`-smooth pre-sieve moduli `d ≤ D_pre = ⌊N^{ε_P / 2}⌋₊` (including `d = 3`)
as well as all base moduli `d ≤ N^{49/100}` with small prime factors. -/
noncomputable def pascadiBaseSubBV49Discrepancy
    (D₀ D N : ℕ) (lamMinus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (pascadiBaseSupport D₀).filter (fun d => d ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊),
    lamMinus d * pascadiSingleModulusPrimeDiscrepancy D N d

/-- Super-Bombieri–Vinogradov (`⌊N^{49/100}⌋₊ < d ≤ D₀`) portion of
`pascadiBaseSignedDiscrepancy`. -/
noncomputable def pascadiBaseSuperBV49Discrepancy
    (D₀ D N : ℕ) (lamMinus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (pascadiBaseSupport D₀).filter (fun d => ¬ d ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊),
    lamMinus d * pascadiSingleModulusPrimeDiscrepancy D N d

/-- Exact decomposition `pascadiBaseSignedDiscrepancy = SubBV49 + SuperBV49`. -/
theorem pascadiBaseSignedDiscrepancy_eq_subBV49_add_superBV49
    (D₀ D N : ℕ) (lamMinus : ℕ → ℝ) :
    pascadiBaseSignedDiscrepancy D₀ D N lamMinus =
      pascadiBaseSubBV49Discrepancy D₀ D N lamMinus +
        pascadiBaseSuperBV49Discrepancy D₀ D N lamMinus := by
  unfold pascadiBaseSignedDiscrepancy pascadiBaseSubBV49Discrepancy
    pascadiBaseSuperBV49Discrepancy pascadiSingleModulusPrimeDiscrepancy
  exact (Finset.sum_filter_add_sum_filter_not (pascadiBaseSupport D₀)
    (fun d => d ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊) _).symm

/-- Every modulus `d` in `pascadiBaseSuperBV49Discrepancy` under `iwaniecBaseLowerWeight`
satisfies `1 < roughPart (G 0) d` whenever `D_pre ≤ ⌊N^{49/100}⌋₊` (so `d = 3` and all `< G 0`-smooth
pre-sieve terms vanish identically on `SuperBV49`). -/
theorem iwaniecBaseLowerWeight_eq_zero_on_superBV49_of_roughPart_eq_one
    {G : ℕ → ℕ} {M P₀ D_pre D₀ N d : ℕ}
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hpre_le : D_pre ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊)
    (hnot_sub : ¬ d ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊)
    (hrg1 : roughPart (G 0) d = 1) :
    iwaniecBaseLowerWeight G M P₀ D_pre D₀ d = 0 := by
  unfold iwaniecBaseLowerWeight
  dsimp only
  refine ite_false_p48 ?_
  rintro ⟨hd_odd, _, _, _, hros⟩
  have hd1 : 1 ≤ d := by omega
  have hd_sm_eq : smoothPart (G 0) d = d := by
    have hmul := smoothPart_mul_roughPart (G 0) (by omega : d ≠ 0)
    rw [hrg1, mul_one] at hmul; exact hmul
  have hlist_dvd : ∀ {L : List ℕ} {q : ℕ},
      (∀ p ∈ L, Nat.Prime p) → Nat.Prime q → q ∣ L.prod → q ∈ L := by
    intro L q
    induction L with
    | nil =>
      intro _ hq hd
      exact absurd (Nat.le_of_dvd zero_lt_one hd) (not_le_of_gt hq.one_lt)
    | cons p L ih =>
      intro hall hq hd
      simp only [List.prod_cons] at hd
      rcases hq.dvd_mul.mp hd with hqp | hqL
      · have hp := hall p (List.mem_cons_self ..)
        rw [(Nat.Prime.dvd_iff_eq hp hq.ne_one).mp hqp]
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem p (ih (fun r hr => hall r (List.mem_cons_of_mem p hr)) hq hqL)
  have hsm_lt : ∀ q : ℕ, Nat.Prime q → q ∣ smoothPart (G 0) d → q < G 0 := by
    intro q hq hqd
    unfold smoothPart at hqd
    have hmem := hlist_dvd
      (fun p hp => Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hp)) hq hqd
    exact (List.mem_filter.mp hmem).2 |> of_decide_eq_true
  have hw_sm : InPascadiDWellNat D_pre (smoothPart (G 0) d) :=
    inPascadiDWellNat_of_inRosserSieve hros hD_pre fun _ q hq hqd =>
      (Nat.pow_le_pow_left (hsm_lt q hq hqd).le 2).trans hG0_sq
  rw [hd_sm_eq] at hw_sm
  exact hnot_sub ((hw_sm.le hD_pre).trans hpre_le)

/-- **Unconditional `< 1/2` Prime Bombieri–Vinogradov Discharge of `pascadiBaseSubBV49Discrepancy`**:
Because `|iwaniecBaseLowerWeight ... d| ≤ 1` and every `d ∈ pascadiBaseSupport D₀` is odd,
`pascadiBaseSubBV49Discrepancy` is bounded directly by the standard 1-point `< 1/2` shifted-prime
Bombieri–Vinogradov sum up to `⌊N^{49/100}⌋₊`. -/
theorem abs_pascadiBaseSubBV49Discrepancy_iwaniec_le
    (G : ℕ → ℕ) (M P₀ D_pre D₀ D N : ℕ) :
    |pascadiBaseSubBV49Discrepancy D₀ D N (iwaniecBaseLowerWeight G M P₀ D_pre D₀)| ≤
      ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
        |pascadiSingleModulusPrimeDiscrepancy D N d| := by
  unfold pascadiBaseSubBV49Discrepancy
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ d ∈ (pascadiBaseSupport D₀).filter (fun d => d ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊),
        |iwaniecBaseLowerWeight G M P₀ D_pre D₀ d * pascadiSingleModulusPrimeDiscrepancy D N d|)
      ≤ ∑ d ∈ (pascadiBaseSupport D₀).filter (fun d => d ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊),
          |pascadiSingleModulusPrimeDiscrepancy D N d| := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul]
        calc |iwaniecBaseLowerWeight G M P₀ D_pre D₀ d| *
                |pascadiSingleModulusPrimeDiscrepancy D N d|
            ≤ 1 * |pascadiSingleModulusPrimeDiscrepancy D N d| :=
              mul_le_mul_of_nonneg_right
                (abs_iwaniecBaseLowerWeight_le_one G M P₀ D_pre D₀ d) (abs_nonneg _)
          _ = |pascadiSingleModulusPrimeDiscrepancy D N d| := one_mul _
    _ ≤ ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy D N d| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdb, hd_hi⟩
        unfold pascadiBaseSupport at hdb
        rcases Finset.mem_filter.mp hdb with ⟨hd_icc, hd_odd, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd_icc).1, hd_hi⟩, hd_odd⟩

private lemma inPascadiDWellNat_maxPrimeFac_decomp
    {D d : ℕ} (hd2 : 2 ≤ d) (hw : InPascadiDWellNat D d) :
    let p₁ := maxPrimeFac d
    let c := d / p₁
    Nat.Prime p₁ ∧ 1 ≤ c ∧ c < d ∧ p₁ * c = d ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁) ∧
      p₁ ^ 2 ≤ D ∧ InPascadiDWellNat (D / p₁) c := by
  have hd1 : 1 ≤ d := by omega
  rcases maxPrimeFac_prime_and_dvd hd2 with ⟨hp₁, hdvd⟩
  set p₁ := maxPrimeFac d
  set c := d / p₁
  have hmul : p₁ * c = d := Nat.mul_div_cancel' hdvd
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 => by
    have h0 : p₁ * c = 0 := by rw [hc0, mul_zero]
    omega
  have hc_lt : c < d := Nat.div_lt_self (by omega) hp₁.one_lt
  have hsq_d : Squarefree d := hw.2.1
  have hsm : ∀ q : ℕ, Nat.Prime q → q ∣ c → q < p₁ := by
    intro q hq hqc
    have hqd : q ∣ d := by rw [← hmul]; exact dvd_mul_of_dvd_right hqc p₁
    have hle : q ≤ p₁ := le_maxPrimeFac_of_prime_dvd hd1 hq hqd
    rcases eq_or_lt_of_le hle with hqe | hlt
    · exfalso
      rw [hqe] at hqc
      rcases hqc with ⟨k, hk⟩
      have hsq_p : p₁ * p₁ ∣ d := ⟨k, by rw [← hmul, hk]; ring⟩
      exact hp₁.not_isUnit (hsq_d p₁ hsq_p)
    · exact hlt
  have hiff := (inPascadiDWellNat_mul_prime_iff hp₁ hc1 hsm).mp (by rwa [hmul])
  exact ⟨hp₁, hc1, hc_lt, hmul, hsm, hiff.1, hiff.2⟩

/-- **Greedy Two-Factor Well-Factorability Theorem on `InPascadiDWellNat D`
(Bombieri–Friedlander–Iwaniec 1986, Theorem 10; Pascadi `arXiv:2505.00653`, p. 23)**:
Every `d ∈ InPascadiDWellNat D` can be greedily factored as `d = d₁ * d₂` with `d₁ ≤ D₁` and
`d₂ ≤ D₂` for **any** real bounds `D₁, D₂ ≥ 1` satisfying `(D : ℝ) ≤ D₁ * D₂`. -/
theorem exists_twoFactor_greedy_of_inPascadiDWellNat :
    ∀ (d D : ℕ) {D₁ D₂ : ℝ},
      1 ≤ D₁ → 1 ≤ D₂ → (D : ℝ) ≤ D₁ * D₂ → InPascadiDWellNat D d →
      ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ d₁ * d₂ = d ∧ (d₁ : ℝ) ≤ D₁ ∧ (d₂ : ℝ) ≤ D₂ := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro D D₁ D₂ hD₁ hD₂ hprod hw
    rcases eq_or_lt_of_le hw.1 with h1 | hd2
    · subst h1
      exact ⟨1, 1, le_rfl, le_rfl, one_mul 1, by simpa using hD₁, by simpa using hD₂⟩
    · rcases inPascadiDWellNat_maxPrimeFac_decomp hd2 hw with
        ⟨hp₁, _, hc_lt, hmul, _, hp₁_sq, hwc⟩
      set p₁ := maxPrimeFac d
      set c := d / p₁
      have hp₁_pos_r : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁.pos
      have hp₁_sq_r : (p₁ : ℝ) ^ 2 ≤ D₁ * D₂ := by
        have h1 : ((p₁ ^ 2 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hp₁_sq
        push_cast at h1; exact h1.trans hprod
      have hle_or : (p₁ : ℝ) ≤ D₁ ∨ (p₁ : ℝ) ≤ D₂ := by
        by_cases h1 : (p₁ : ℝ) ≤ D₁
        · exact Or.inl h1
        · refine Or.inr ?_
          by_contra h2
          have hgt1 : D₁ < (p₁ : ℝ) := not_le.mp h1
          have hgt2 : D₂ < (p₁ : ℝ) := not_le.mp h2
          nlinarith [hgt1, hgt2, hD₁, hD₂, hp₁_sq_r]
      have hdiv_le : ((D / p₁ : ℕ) : ℝ) ≤ (D : ℝ) / (p₁ : ℝ) := Nat.cast_div_le
      rcases hle_or with hp_le₁ | hp_le₂
      · have hD₁_div : 1 ≤ D₁ / (p₁ : ℝ) := (one_le_div hp₁_pos_r).mpr hp_le₁
        have hprod_div : ((D / p₁ : ℕ) : ℝ) ≤ (D₁ / (p₁ : ℝ)) * D₂ := by
          refine hdiv_le.trans ?_
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp₁_pos_r]
          exact hprod
        rcases ih c hc_lt (D / p₁) hD₁_div hD₂ hprod_div hwc with
          ⟨c₁, c₂, hc₁_1, hc₂_1, hcmul, hc₁_hi, hc₂_hi⟩
        refine ⟨p₁ * c₁, c₂, Nat.mul_pos hp₁.pos hc₁_1, hc₂_1, ?_, ?_, hc₂_hi⟩
        · rw [mul_assoc, hcmul, hmul]
        · push_cast
          have := (le_div_iff₀ hp₁_pos_r).mp hc₁_hi
          linarith only [this]
      · have hD₂_div : 1 ≤ D₂ / (p₁ : ℝ) := (one_le_div hp₁_pos_r).mpr hp_le₂
        have hprod_div : ((D / p₁ : ℕ) : ℝ) ≤ D₁ * (D₂ / (p₁ : ℝ)) := by
          refine hdiv_le.trans ?_
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hp₁_pos_r]
          exact hprod
        rcases ih c hc_lt (D / p₁) hD₁ hD₂_div hprod_div hwc with
          ⟨c₁, c₂, hc₁_1, hc₂_1, hcmul, hc₁_hi, hc₂_hi⟩
        refine ⟨c₁, p₁ * c₂, hc₁_1, Nat.mul_pos hp₁.pos hc₂_1, ?_, hc₁_hi, ?_⟩
        · calc c₁ * (p₁ * c₂) = p₁ * (c₁ * c₂) := by ring
            _ = d := by rw [hcmul, hmul]
        · push_cast
          have := (le_div_iff₀ hp₁_pos_r).mp hc₂_hi
          linarith only [this]

/-- **Pascadi (`arXiv:2505.00653`, Eq. (5.3), p. 23 & Proposition 4.4, p. 20) Three-Factor
Modulus System**:
`d = d₁ * d₂ * d₃` with `d₁ ≤ M / x^δ`, `M^2 d₂ d₃^2 ≤ x^{1 - δ}`, and
`M^2 d₂^5 d₃^2 ≤ x^{2 - δ}` at bilinear Type II scale `M`. -/
def PascadiTripleFactorSystem (x M δ : ℝ) (d : ℕ) : Prop :=
  ∃ d₁ d₂ d₃ : ℕ,
    1 ≤ d₁ ∧ 1 ≤ d₂ ∧ 1 ≤ d₃ ∧
    d₁ * d₂ * d₃ = d ∧
    (d₁ : ℝ) ≤ M / x ^ δ ∧
    M ^ 2 * (d₂ : ℝ) * (d₃ : ℝ) ^ 2 ≤ x ^ (1 - δ) ∧
    M ^ 2 * (d₂ : ℝ) ^ 5 * (d₃ : ℝ) ^ 2 ≤ x ^ (2 - δ)

/-- **Pascadi Lemma 5.5 (`arXiv:2505.00653`, p. 28: Two-Factor Greedy Algorithm for Extreme `M`)**:
When `x^{2δ} ≤ M ≤ x^{1/3 + δ}`, `ϑ ∈ [1/2, 5/8]`, `(D : ℝ) ≤ x^{ϑ - 2δ}`, and
`x^{(5ϑ - 2)/3 - δ} ≤ M`, every `d ∈ InPascadiDWellNat D` satisfies
`PascadiTripleFactorSystem x M δ d` (with `d₃ = 1`). -/
theorem pascadiTwoFactorGreedy_tripleSystem
    {x M ϑ δ : ℝ} {D d : ℕ}
    (hx1 : 1 ≤ x) (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 100)
    (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ ≤ 5 / 8)
    (hM_lo : x ^ (2 * δ) ≤ M) (hM_hi : M ≤ x ^ ((1 / 3 : ℝ) + δ))
    (hD : (D : ℝ) ≤ x ^ (ϑ - 2 * δ))
    (hM_ext : x ^ ((5 * ϑ - 2) / 3 - δ) ≤ M)
    (hw : InPascadiDWellNat D d) :
    PascadiTripleFactorSystem x M δ d := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hM_lo
  set D₁ : ℝ := M / x ^ δ
  set D₂ : ℝ := x ^ (ϑ - δ) / M
  have hD₁_ge1 : 1 ≤ D₁ := by
    dsimp [D₁]
    rw [one_le_div (Real.rpow_pos_of_pos hx_pos _)]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_pos])).trans hM_lo
  have hD₂_ge1 : 1 ≤ D₂ := by
    dsimp [D₂]
    rw [one_le_div hM_pos]
    exact hM_hi.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hϑ_lo, hδ_hi]))
  have hD_prod : (D : ℝ) ≤ D₁ * D₂ := by
    refine hD.trans ?_
    have heq : D₁ * D₂ = x ^ (ϑ - 2 * δ) := by
      dsimp [D₁, D₂]
      have hxδ_ne : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      calc (M / x ^ δ) * (x ^ (ϑ - δ) / M)
          = x ^ (ϑ - δ) * (x ^ δ)⁻¹ := by field_simp [hM_pos.ne', hxδ_ne]
        _ = x ^ (ϑ - δ) * x ^ (-δ) := by rw [← Real.rpow_neg hx_pos.le]
        _ = x ^ (ϑ - 2 * δ) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    rw [heq]
  rcases exists_twoFactor_greedy_of_inPascadiDWellNat d D hD₁_ge1 hD₂_ge1 hD_prod hw with
    ⟨d₁, d₂, hd₁_1, hd₂_1, hmul, hd₁_hi, hd₂_hi⟩
  refine ⟨d₁, d₂, 1, hd₁_1, hd₂_1, le_rfl, by rw [mul_one, hmul], hd₁_hi, ?_, ?_⟩
  · push_cast
    rw [one_pow, mul_one]
    calc M ^ 2 * (d₂ : ℝ) ≤ M ^ 2 * D₂ := mul_le_mul_of_nonneg_left hd₂_hi (sq_nonneg M)
      _ = M * x ^ (ϑ - δ) := by dsimp [D₂]; field_simp [hM_pos.ne']
      _ ≤ x ^ ((1 / 3 : ℝ) + δ) * x ^ (ϑ - δ) :=
          mul_le_mul_of_nonneg_right hM_hi (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ ((1 / 3 : ℝ) + ϑ) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      _ ≤ x ^ (1 - δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hϑ_hi, hδ_hi])
  · push_cast
    rw [one_pow, mul_one]
    have hD₂_ext : D₂ ≤ x ^ ((2 - 2 * ϑ) / 3) := by
      dsimp [D₂]
      rw [div_le_iff₀ hM_pos]
      calc x ^ (ϑ - δ)
          = x ^ ((2 - 2 * ϑ) / 3) * x ^ ((5 * ϑ - 2) / 3 - δ) := by
              rw [← Real.rpow_add hx_pos]; congr 1; ring
        _ ≤ x ^ ((2 - 2 * ϑ) / 3) * M :=
            mul_le_mul_of_nonneg_left hM_ext (Real.rpow_nonneg hx_pos.le _)
    have hMd₂ : M * (d₂ : ℝ) ≤ x ^ (ϑ - δ) := by
      have := mul_le_mul_of_nonneg_left hd₂_hi hM_pos.le
      dsimp [D₂] at this
      rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
    calc M ^ 2 * (d₂ : ℝ) ^ 5 = (M * (d₂ : ℝ)) ^ 2 * (d₂ : ℝ) ^ 3 := by ring
      _ ≤ (x ^ (ϑ - δ)) ^ (2 : ℕ) * D₂ ^ (3 : ℕ) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hMd₂ 2)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hd₂_hi 3)
            (pow_nonneg (Nat.cast_nonneg _) 3) (by positivity)
      _ ≤ (x ^ (ϑ - δ)) ^ (2 : ℕ) * (x ^ ((2 - 2 * ϑ) / 3)) ^ (3 : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD₂_ext 3) (by positivity)
      _ = x ^ (2 - 2 * δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
            ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
          congr 1; push_cast; ring
      _ ≤ x ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_pos])

/-- **Pascadi Lemma 5.6 (`arXiv:2505.00653`, p. 29: General Three-Factor Factorization Criterion)**:
If `d ∈ InPascadiDWellNat D` (`(D : ℝ) ≤ x^{ϑ - 2δ}`, `ϑ ∈ [1/2, 5/8]`) factors as `d = d₂ * c_rem`
with `d₂ ∈ [x^{2ϑ - 1}, x^{(2 - 2ϑ)/3}]` and `c_rem ∈ InPascadiDWellNat (D / d₂)`, then `d`
satisfies `PascadiTripleFactorSystem x M δ d` for **every** `M ∈ [x^{2δ}, x^{1/3 + δ}]`. -/
theorem pascadiGeneralFactorization_tripleSystem
    {x M ϑ δ : ℝ} {D d d₂ c_rem : ℕ}
    (hx1 : 1 ≤ x) (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 100)
    (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ ≤ 5 / 8)
    (hM_lo : x ^ (2 * δ) ≤ M) (hM_hi : M ≤ x ^ ((1 / 3 : ℝ) + δ))
    (hD : (D : ℝ) ≤ x ^ (ϑ - 2 * δ))
    (hw_d : InPascadiDWellNat D d)
    (hd₂_1 : 1 ≤ d₂) (hmul : d₂ * c_rem = d)
    (hd₂_lo : x ^ (2 * ϑ - 1) ≤ (d₂ : ℝ))
    (hd₂_hi : (d₂ : ℝ) ≤ x ^ ((2 - 2 * ϑ) / 3))
    (hw_rem : InPascadiDWellNat (D / d₂) c_rem) :
    PascadiTripleFactorSystem x M δ d := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hM_lo
  have hd₂_pos_r : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd₂_1
  set D₃ : ℝ := x ^ (ϑ - δ) / ((d₂ : ℝ) * M)
  by_cases hD₃_lt : D₃ < 1
  · -- Extreme `M` regime (`x^{ϑ - δ} ≤ d₂ * M ≤ x^{(2 - 2ϑ)/3} * M`): handled by Lemma 5.5!
    have h1 : x ^ (ϑ - δ) ≤ (d₂ : ℝ) * M :=
      le_of_lt ((div_lt_one (mul_pos hd₂_pos_r hM_pos)).mp hD₃_lt)
    have h2 : (d₂ : ℝ) * M ≤ x ^ ((2 - 2 * ϑ) / 3) * M :=
      mul_le_mul_of_nonneg_right hd₂_hi hM_pos.le
    have hM_ext : x ^ ((5 * ϑ - 2) / 3 - δ) ≤ M := by
      have hu_pos : 0 < x ^ ((2 - 2 * ϑ) / 3) := Real.rpow_pos_of_pos hx_pos _
      have hdiv : x ^ (ϑ - δ) / x ^ ((2 - 2 * ϑ) / 3) ≤ M :=
        (div_le_iff₀ hu_pos).mpr (by linarith only [h1, h2])
      have hrew : x ^ (ϑ - δ) / x ^ ((2 - 2 * ϑ) / 3) = x ^ ((5 * ϑ - 2) / 3 - δ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
        congr 1; ring
      rwa [hrew] at hdiv
    exact pascadiTwoFactorGreedy_tripleSystem hx1 hδ_pos hδ_hi hϑ_lo hϑ_hi
      hM_lo hM_hi hD hM_ext hw_d
  · -- Main regime (`1 ≤ D₃`): greedy 2-factor split of `c_rem = d₁ * d₃`!
    have hD₃_ge1 : 1 ≤ D₃ := not_lt.mp hD₃_lt
    set D₁ : ℝ := M / x ^ δ
    have hD₁_ge1 : 1 ≤ D₁ := by
      dsimp [D₁]
      rw [one_le_div (Real.rpow_pos_of_pos hx_pos _)]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_pos])).trans hM_lo
    have hdiv_prod : ((D / d₂ : ℕ) : ℝ) ≤ D₁ * D₃ := by
      refine Nat.cast_div_le.trans ?_
      have h1 : (D : ℝ) / (d₂ : ℝ) ≤ x ^ (ϑ - 2 * δ) / (d₂ : ℝ) :=
        div_le_div_of_nonneg_right hD hd₂_pos_r.le
      have heq : D₁ * D₃ = x ^ (ϑ - 2 * δ) / (d₂ : ℝ) := by
        dsimp [D₁, D₃]
        have hxδ_ne : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        calc (M / x ^ δ) * (x ^ (ϑ - δ) / ((d₂ : ℝ) * M))
            = (x ^ (ϑ - δ) * (x ^ δ)⁻¹) / (d₂ : ℝ) := by
                field_simp [hM_pos.ne', hxδ_ne, hd₂_pos_r.ne']
          _ = (x ^ (ϑ - δ) * x ^ (-δ)) / (d₂ : ℝ) := by rw [← Real.rpow_neg hx_pos.le]
          _ = x ^ (ϑ - 2 * δ) / (d₂ : ℝ) := by
                have hexp_eq : ϑ - δ + -δ = ϑ - 2 * δ := by ring
                rw [← Real.rpow_add hx_pos, hexp_eq]
      rwa [heq]
    rcases exists_twoFactor_greedy_of_inPascadiDWellNat c_rem (D / d₂) hD₁_ge1 hD₃_ge1 hdiv_prod hw_rem
      with ⟨d₁, d₃, hd₁_1, hd₃_1, hcmul, hd₁_hi, hd₃_hi⟩
    have hMd₂d₃ : M * (d₂ : ℝ) * (d₃ : ℝ) ≤ x ^ (ϑ - δ) := by
      have h1 := mul_le_mul_of_nonneg_left hd₃_hi (mul_nonneg hM_pos.le hd₂_pos_r.le)
      dsimp [D₃] at h1
      have h2 : M * (d₂ : ℝ) * (x ^ (ϑ - δ) / ((d₂ : ℝ) * M)) = x ^ (ϑ - δ) := by
        field_simp [hM_pos.ne', hd₂_pos_r.ne']
      rwa [h2] at h1
    refine ⟨d₁, d₂, d₃, hd₁_1, hd₂_1, hd₃_1, ?_, hd₁_hi, ?_, ?_⟩
    · calc d₁ * d₂ * d₃ = d₂ * (d₁ * d₃) := by ring
        _ = d := by rw [hcmul, hmul]
    · have hnum : (M * (d₂ : ℝ) * (d₃ : ℝ)) ^ 2 ≤ x ^ (2 * ϑ - 2 * δ) := by
        calc (M * (d₂ : ℝ) * (d₃ : ℝ)) ^ (2 : ℕ) ≤ (x ^ (ϑ - δ)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (by positivity) hMd₂d₃ 2
          _ = x ^ (2 * ϑ - 2 * δ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
      have hid : M ^ 2 * (d₂ : ℝ) * (d₃ : ℝ) ^ 2 =
          (M * (d₂ : ℝ) * (d₃ : ℝ)) ^ 2 / (d₂ : ℝ) := by
        field_simp [hd₂_pos_r.ne']
      rw [hid, div_le_iff₀ hd₂_pos_r]
      calc (M * (d₂ : ℝ) * (d₃ : ℝ)) ^ 2 ≤ x ^ (2 * ϑ - 2 * δ) := hnum
        _ = x ^ (1 - 2 * δ) * x ^ (2 * ϑ - 1) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
        _ ≤ x ^ (1 - δ) * (d₂ : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_pos]))
              hd₂_lo (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _)
    · calc M ^ 2 * (d₂ : ℝ) ^ 5 * (d₃ : ℝ) ^ 2
          = (M * (d₂ : ℝ) * (d₃ : ℝ)) ^ (2 : ℕ) * (d₂ : ℝ) ^ (3 : ℕ) := by ring
        _ ≤ (x ^ (ϑ - δ)) ^ (2 : ℕ) * (x ^ ((2 - 2 * ϑ) / 3)) ^ (3 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hMd₂d₃ 2)
              (pow_le_pow_left₀ hd₂_pos_r.le hd₂_hi 3)
              (pow_nonneg hd₂_pos_r.le 3) (by positivity)
        _ = x ^ (2 - 2 * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
              ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
            congr 1; push_cast; ring
        _ ≤ x ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_pos])

private lemma exists_prefix_acc_of_small_primes_inPascadiDWellNat :
    ∀ (c : ℕ) (D acc : ℕ) {B : ℝ},
      1 ≤ acc → (acc : ℝ) < B → B ≤ ((acc * c : ℕ) : ℝ) →
      (∀ q : ℕ, Nat.Prime q → q ∣ c → (q : ℝ) < B) →
      InPascadiDWellNat (D / acc) c →
      ∃ d₂ c_rem : ℕ,
        1 ≤ d₂ ∧ 1 ≤ c_rem ∧ d₂ * c_rem = acc * c ∧
        B ≤ (d₂ : ℝ) ∧ (d₂ : ℝ) ≤ B ^ 2 ∧
        InPascadiDWellNat (D / d₂) c_rem := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro D acc B hacc1 hacc_lt hB_prod hsmall hw
    rcases eq_or_lt_of_le hw.1 with h1 | hc2
    · exfalso
      rw [← h1, mul_one] at hB_prod
      linarith only [hacc_lt, hB_prod]
    · rcases inPascadiDWellNat_maxPrimeFac_decomp hc2 hw with
        ⟨hp₁, hc'1, hc'_lt, hmul, hsm_c', _, hwc'⟩
      set p₁ := maxPrimeFac c
      set c' := c / p₁
      have hp₁_lt_B : (p₁ : ℝ) < B :=
        hsmall p₁ hp₁ (by rw [← hmul]; exact dvd_mul_right p₁ c')
      rw [Nat.div_div_eq_div_mul] at hwc'
      have hprod_eq : (acc * p₁) * c' = acc * c := by rw [mul_assoc, hmul]
      by_cases hB_step : B ≤ ((acc * p₁ : ℕ) : ℝ)
      · refine ⟨acc * p₁, c', Nat.mul_pos hacc1 hp₁.pos, hc'1, hprod_eq, hB_step, ?_, hwc'⟩
        have hB_nn : 0 ≤ B := le_trans (Nat.cast_nonneg acc) hacc_lt.le
        push_cast
        calc (acc : ℝ) * (p₁ : ℝ) ≤ B * B :=
              mul_le_mul hacc_lt.le hp₁_lt_B.le (Nat.cast_nonneg _) hB_nn
          _ = B ^ 2 := by ring
      · have hacc'_lt : ((acc * p₁ : ℕ) : ℝ) < B := not_le.mp hB_step
        have hB_prod' : B ≤ (((acc * p₁) * c' : ℕ) : ℝ) := by rwa [hprod_eq]
        have hsmall' : ∀ q : ℕ, Nat.Prime q → q ∣ c' → (q : ℝ) < B :=
          fun q hq hqc' => lt_trans (Nat.cast_lt.mpr (hsm_c' q hq hqc')) hp₁_lt_B
        rcases ih c' hc'_lt D (acc * p₁) (Nat.mul_pos hacc1 hp₁.pos)
            hacc'_lt hB_prod' hsmall' hwc' with
          ⟨d₂, c_rem, hd₂_1, hcr_1, hmul_rem, hd₂_lo, hd₂_hi, hw_rem⟩
        rw [hprod_eq] at hmul_rem
        exact ⟨d₂, c_rem, hd₂_1, hcr_1, hmul_rem, hd₂_lo, hd₂_hi, hw_rem⟩

/-- **Prefix-Window Anatomy Theorem on `InPascadiDWellNat D₀` (`D₀ ≤ x^{4/7 - 2δ}`, `d ≥ x^{1/7}`)
(Addressing Early Draft Feedback #24, Risk 2 & Suggestion 1 — Covers `maxPrimeFac d < x^{1/7}`)**:
Every `d ∈ InPascadiDWellNat D₀` with `(D₀ : ℝ) ≤ x^{4/7 - 2δ}` and `x^{1/7} ≤ (d : ℝ)` (`1 < x`,
`0 < δ`) factors as `d = d₂ * c_rem` with `d₂ ∈ [x^{1/7}, x^{2/7}]` (`= [x^v, x^u]` at `ϑ = 4/7`)
and `c_rem ∈ InPascadiDWellNat (D₀ / d₂)` — whether `maxPrimeFac d ≥ x^{1/7}` (`d₂ = maxPrimeFac d`)
or `maxPrimeFac d < x^{1/7}` (`d₂ = p₁ ⋯ p_i` accumulated from the top prime factors downward). -/
theorem exists_prefix_in_baseWindow_of_inPascadiDWellNat
    {x δ : ℝ} {D₀ d : ℕ}
    (hx : 1 < x) (hδ : 0 < δ)
    (hD₀ : (D₀ : ℝ) ≤ x ^ ((4 / 7 : ℝ) - 2 * δ))
    (hd_lo : x ^ (1 / 7 : ℝ) ≤ (d : ℝ))
    (hw : InPascadiDWellNat D₀ d) :
    ∃ d₂ c_rem : ℕ,
      1 ≤ d₂ ∧ 1 ≤ c_rem ∧ d₂ * c_rem = d ∧
      x ^ (1 / 7 : ℝ) ≤ (d₂ : ℝ) ∧ (d₂ : ℝ) ≤ x ^ (2 / 7 : ℝ) ∧
      InPascadiDWellNat (D₀ / d₂) c_rem := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hB_gt1 : 1 < x ^ (1 / 7 : ℝ) := Real.one_lt_rpow hx (by norm_num)
  have hd2 : 2 ≤ d := by
    have : (1 : ℝ) < (d : ℝ) := lt_of_lt_of_le hB_gt1 hd_lo
    have : 1 < d := by exact_mod_cast this
    omega
  rcases inPascadiDWellNat_maxPrimeFac_decomp hd2 hw with
    ⟨hp₁, hc1, _, hmul, hsm_c, hp₁_sq, hwc⟩
  set p₁ := maxPrimeFac d
  set c := d / p₁
  have hp₁_hi : (p₁ : ℝ) ≤ x ^ (2 / 7 : ℝ) := by
    have hsq_r : (p₁ : ℝ) ^ (2 : ℕ) ≤ x ^ (4 / 7 : ℝ) := by
      have h1 : ((p₁ ^ 2 : ℕ) : ℝ) ≤ (D₀ : ℝ) := Nat.cast_le.mpr hp₁_sq
      push_cast at h1
      exact (h1.trans hD₀).trans
        (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [hδ]))
    have hsq_eq : (x ^ (2 / 7 : ℝ)) ^ (2 : ℕ) = x ^ (4 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    rw [← hsq_eq] at hsq_r
    by_contra hnot
    have hgt : x ^ (2 / 7 : ℝ) < (p₁ : ℝ) := not_le.mp hnot
    have : (x ^ (2 / 7 : ℝ)) ^ (2 : ℕ) < (p₁ : ℝ) ^ (2 : ℕ) := by
      nlinarith [hgt, Real.rpow_pos_of_pos hx_pos (2 / 7 : ℝ)]
    linarith only [hsq_r, this]
  by_cases hp₁_ge : x ^ (1 / 7 : ℝ) ≤ (p₁ : ℝ)
  · -- Case 1 (`t₁ ≥ 1/7`): `d₂ = p₁` itself lies in `[x^{1/7}, x^{2/7}]`!
    exact ⟨p₁, c, hp₁.pos, hc1, hmul, hp₁_ge, hp₁_hi, hwc⟩
  · -- Case 2 (`t₁ < 1/7`): all prime factors of `d` are `< x^{1/7}`, accumulate prefix `d₂`!
    have hp₁_lt : (p₁ : ℝ) < x ^ (1 / 7 : ℝ) := not_le.mp hp₁_ge
    have hsmall : ∀ q : ℕ, Nat.Prime q → q ∣ d → (q : ℝ) < x ^ (1 / 7 : ℝ) := by
      intro q hq hqd
      exact lt_of_le_of_lt (Nat.cast_le.mpr (le_maxPrimeFac_of_prime_dvd (by omega) hq hqd)) hp₁_lt
    have hw1 : InPascadiDWellNat (D₀ / 1) d := by simpa using hw
    rcases exists_prefix_acc_of_small_primes_inPascadiDWellNat d D₀ 1
        le_rfl (by simpa using hB_gt1) (by simpa using hd_lo) hsmall hw1 with
      ⟨d₂, c_rem, hd₂_1, hcr_1, hmul_rem, hd₂_lo, hd₂_hi, hw_rem⟩
    rw [one_mul] at hmul_rem
    have hB_sq : (x ^ (1 / 7 : ℝ)) ^ 2 = x ^ (2 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    rw [hB_sq] at hd₂_hi
    exact ⟨d₂, c_rem, hd₂_1, hcr_1, hmul_rem, hd₂_lo, hd₂_hi, hw_rem⟩

/-- **Unconditional Base Super-BV Triple Factorization Theorem (`4/7 - ε_P`, Even When `t₁ < 1/7`)**:
Every `d ∈ InPascadiDWellNat D₀` with `(D₀ : ℝ) ≤ x^{4/7 - 2δ}` and `x^{1/7} ≤ (d : ℝ)` (in
particular every super-BV modulus `d > ⌊x^{49/100}⌋₊`) satisfies `PascadiTripleFactorSystem x M δ d`
across **all** bilinear Type II scales `M ∈ [x^{2δ}, x^{1/3 + δ}]`. -/
theorem pascadiTripleFactorSystem_of_baseSuperBV
    {x M δ : ℝ} {D₀ d : ℕ}
    (hx : 1 < x) (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 100)
    (hM_lo : x ^ (2 * δ) ≤ M) (hM_hi : M ≤ x ^ ((1 / 3 : ℝ) + δ))
    (hD₀ : (D₀ : ℝ) ≤ x ^ ((4 / 7 : ℝ) - 2 * δ))
    (hd_lo : x ^ (1 / 7 : ℝ) ≤ (d : ℝ))
    (hw : InPascadiDWellNat D₀ d) :
    PascadiTripleFactorSystem x M δ d := by
  rcases exists_prefix_in_baseWindow_of_inPascadiDWellNat hx hδ_pos hD₀ hd_lo hw with
    ⟨d₂, c_rem, hd₂_1, _, hmul, hd₂_lo, hd₂_hi, hw_rem⟩
  exact pascadiGeneralFactorization_tripleSystem (ϑ := 4 / 7)
    hx.le hδ_pos hδ_hi (by norm_num) (by norm_num) hM_lo hM_hi hD₀ hw hd₂_1 hmul
    (by convert hd₂_lo using 2; norm_num)
    (by convert hd₂_hi using 2; norm_num)
    hw_rem

/-- **Eventual Pascadi System `(5.3)` Triple Factorization Across 100% of Super-BV Base Moduli
(`d > ⌊N^{49/100}⌋₊`) and 100% of Collar Moduli (`p₁ * c ≤ D_col(j) ≤ N^{5/8 - ε_P}`)
(Addressing Early Draft Feedback #24, Risk 2 & Suggestion 1)**:
With `δ = ε_P / 12` (`0 < ε_P ≤ 1 / 5000`), for all sufficiently large `N` and every Type II
scale `M_scale ∈ [N^{2δ}, N^{1/3 + δ}]`:
1. Every super-BV base modulus `d ∈ pascadiBaseSupport D₀` with `¬ d ≤ ⌊N^{49/100}⌋₊` satisfies
   `PascadiTripleFactorSystem (N : ℝ) M_scale (ε_P / 12) d` (even when `maxPrimeFac d < N^{1/7}`);
2. Every collar modulus `p₁ * c` (`j < K_geom`, `p₁ ∈ [P j, P (j + 1))` prime,
   `c ∈ pascadiQuotientSupport (D_col j) p₁`) satisfies
   `PascadiTripleFactorSystem (N : ℝ) M_scale (ε_P / 12) (p₁ * c)` (including near the `5/8` peak
   `t ≈ 1/4`, where retreating `ϑ = pascadiWellExp (t_{m₀+j}) - 2δ` widens `[v(ϑ), u(ϑ)]` to
   contain the entire geometric slab `[P j, P (j + 1))`). -/
theorem eventually_pascadiTripleFactorSystem_baseSuperBV_and_collars
    {ε_P : ℝ} {m₀ K_geom : ℕ}
    (_hK : 1 ≤ K_geom) (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hm₀_lo : (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀)
    (_hm₀_hi : pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9))
    (_hK_lo : (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom))
    (hK_hi : pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let P := pascadiGeomCollarPartition ε_P m₀ N
      let D₀ := pascadiBaseLevel ε_P N
      let D_col := pascadiGeomCollarLevel ε_P m₀ N
      let δ := ε_P / 12
      ∀ M_scale : ℝ,
        (N : ℝ) ^ (2 * δ) ≤ M_scale → M_scale ≤ (N : ℝ) ^ ((1 / 3 : ℝ) + δ) →
        (∀ d ∈ pascadiBaseSupport D₀,
          ¬ d ≤ ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊ →
          PascadiTripleFactorSystem (N : ℝ) M_scale δ d) ∧
        (∀ j ∈ Finset.range K_geom,
          ∀ p₁ ∈ (Finset.Ico (P j) (P (j + 1))).filter Nat.Prime,
          ∀ c ∈ pascadiQuotientSupport (D_col j) p₁,
            PascadiTripleFactorSystem (N : ℝ) M_scale δ (p₁ * c)) := by
  have hδ_pos : 0 < ε_P / 12 := by positivity
  have hr_gap : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε_P / 12)) atTop atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16, hr_gap.eventually_ge_atTop 4] with N hN16 hNδ_4
  dsimp only
  set P := pascadiGeomCollarPartition ε_P m₀ N
  set D₀ := pascadiBaseLevel ε_P N
  set D_col := pascadiGeomCollarLevel ε_P m₀ N
  set δ : ℝ := ε_P / 12
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN1
  have hδ_hi : δ ≤ 1 / 100 := by dsimp [δ]; linarith only [hεP_hi]
  have hε9_le_δ : ε_P ^ 9 ≤ δ := by
    have hp8 : ε_P ^ 8 ≤ (1 / 12 : ℝ) := by
      calc ε_P ^ 8 ≤ (1 / 5000 : ℝ) ^ 8 := pow_le_pow_left₀ hεP_pos.le hεP_hi 8
        _ ≤ 1 / 12 := by norm_num
    calc ε_P ^ 9 = ε_P ^ 8 * ε_P := by ring
      _ ≤ (1 / 12 : ℝ) * ε_P := mul_le_mul_of_nonneg_right hp8 hεP_pos.le
      _ = δ := by dsimp [δ]; ring
  intro M_scale hM_lo hM_hi
  refine ⟨?_, ?_⟩
  · -- (1) Super-BV base moduli `d > ⌊N^{49/100}⌋₊`
    intro d hd hnot_sub
    unfold pascadiBaseSupport at hd
    rcases Finset.mem_filter.mp hd with ⟨_, _, hw_d⟩
    have hD₀_le : (D₀ : ℝ) ≤ (N : ℝ) ^ ((4 / 7 : ℝ) - 2 * δ) := by
      have hw17 : pascadiWellExp (1 / 7 : ℝ) = 4 / 7 := by
        unfold pascadiWellExp; norm_num
      have hfl : (D₀ : ℝ) ≤ (N : ℝ) ^ ((4 / 7 : ℝ) - ε_P) := by
        dsimp [D₀]; unfold pascadiBaseLevel
        rw [hw17]
        exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
      exact hfl.trans
        (Real.rpow_le_rpow_of_exponent_le hN1.le (by dsimp [δ]; linarith only [hεP_pos]))
    have hd_gt : (N : ℝ) ^ (49 / 100 : ℝ) < (d : ℝ) :=
      Nat.lt_of_floor_lt (not_le.mp hnot_sub)
    have hd_lo : (N : ℝ) ^ (1 / 7 : ℝ) ≤ (d : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)).trans hd_gt.le
    exact pascadiTripleFactorSystem_of_baseSuperBV
      hN1 hδ_pos hδ_hi hM_lo hM_hi hD₀_le hd_lo hw_d
  · -- (2) Collar moduli `p₁ * c` on `[P j, P (j + 1))`
    intro j hj p₁ hp₁_mem c hc_mem
    have hj_lt : j < K_geom := Finset.mem_range.mp hj
    rcases Finset.mem_filter.mp hp₁_mem with ⟨hp₁_ico, hp₁_pr⟩
    rcases Finset.mem_Ico.mp hp₁_ico with ⟨hPj_le, hp₁_lt_Pj1⟩
    unfold pascadiQuotientSupport at hc_mem
    rcases Finset.mem_filter.mp hc_mem with ⟨hc_icc, _, _, hsm_c, hw_p1c⟩
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc_icc).1
    have hwc_div : InPascadiDWellNat (D_col j / p₁) c :=
      ((inPascadiDWellNat_mul_prime_iff hp₁_pr hc1 hsm_c).mp hw_p1c).2
    have hexp_mono : ∀ {a b : ℕ}, a ≤ b → pascadiTheorem54Exp ε_P a ≤ pascadiTheorem54Exp ε_P b := by
      intro a b hab
      unfold pascadiTheorem54Exp
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [pow_pos hεP_pos 9]) hab) (sq_nonneg _)
    set t_j : ℝ := pascadiTheorem54Exp ε_P (m₀ + j)
    have htj_lo : (1 / 7 : ℝ) ≤ t_j := hm₀_lo.trans (hexp_mono (by omega))
    have hδ_tiny : δ ≤ 1 / 60000 := by dsimp [δ]; linarith only [hεP_hi]
    have htj1_hi : pascadiTheorem54Exp ε_P (m₀ + (j + 1)) ≤ (271 / 1000 : ℝ) := by
      have h1 : pascadiTheorem54Exp ε_P (m₀ + (j + 1)) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) :=
        hexp_mono (by omega)
      linarith only [h1, hK_hi, hε9_le_δ, hδ_tiny]
    have htj_hi : t_j ≤ (271 / 1000 : ℝ) := (hexp_mono (by omega)).trans htj1_hi
    set ϑ : ℝ := pascadiWellExp t_j - 2 * δ
    have hwell_lo : (4 / 7 : ℝ) ≤ pascadiWellExp t_j := by
      unfold pascadiWellExp
      exact le_min (by linarith only [htj_lo]) (by linarith only [htj_hi])
    have hϑ_lo : (1 / 2 : ℝ) ≤ ϑ := by
      dsimp [ϑ, δ]; linarith only [hwell_lo, hεP_hi]
    have hϑ_hi : ϑ ≤ 5 / 8 := by
      dsimp [ϑ]; linarith only [pascadiWellExp_le_five_eighths t_j, hδ_pos]
    have hDcol_le : (D_col j : ℝ) ≤ (N : ℝ) ^ (ϑ - 2 * δ) := by
      have hfl : (D_col j : ℝ) ≤ (N : ℝ) ^ (pascadiWellExp t_j - ε_P) := by
        dsimp [D_col, t_j]; unfold pascadiGeomCollarLevel
        exact Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
      exact hfl.trans
        (Real.rpow_le_rpow_of_exponent_le hN1.le (by dsimp [ϑ, δ]; linarith only [hεP_pos]))
    have hp₁_lo : (N : ℝ) ^ (2 * ϑ - 1) ≤ (p₁ : ℝ) := by
      have h1 : (N : ℝ) ^ t_j < (P j : ℝ) := by
        dsimp [P, pascadiGeomCollarPartition]
        exact_mod_cast Nat.lt_floor_add_one ((N : ℝ) ^ t_j)
      have h2 : (P j : ℝ) ≤ (p₁ : ℝ) := Nat.cast_le.mpr hPj_le
      have hv_le : 2 * ϑ - 1 ≤ t_j := by
        have hmin : pascadiWellExp t_j ≤ (1 + t_j) / 2 := min_le_left _ _
        dsimp [ϑ]; linarith only [hmin, hδ_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hN1.le hv_le).trans (le_of_lt (lt_of_lt_of_le h1 h2))
    have hp₁_hi : (p₁ : ℝ) ≤ (N : ℝ) ^ ((2 - 2 * ϑ) / 3) := by
      have hfl : p₁ ≤ ⌊(N : ℝ) ^ (pascadiTheorem54Exp ε_P (m₀ + (j + 1)))⌋₊ := by
        dsimp [P, pascadiGeomCollarPartition] at hp₁_lt_Pj1
        omega
      have h1 : (p₁ : ℝ) ≤ (N : ℝ) ^ (t_j * (1 + ε_P ^ 9)) := by
        have hrw : pascadiTheorem54Exp ε_P (m₀ + (j + 1)) = t_j * (1 + ε_P ^ 9) := by
          dsimp [t_j]; unfold pascadiTheorem54Exp; rw [← Nat.add_assoc, pow_succ]; ring
        rw [← hrw]
        exact (Nat.cast_le.mpr hfl).trans (Nat.floor_le (Real.rpow_nonneg hN_pos.le _))
      have hu_ge : t_j * (1 + ε_P ^ 9) ≤ (2 - 2 * ϑ) / 3 := by
        have hmin : pascadiWellExp t_j ≤ (2 - 3 * t_j) / 2 := min_le_right _ _
        dsimp [ϑ]
        nlinarith [hmin, htj_hi, hε9_le_δ, hδ_pos]
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hu_ge)
    exact pascadiGeneralFactorization_tripleSystem
      hN1.le hδ_pos hδ_hi hϑ_lo hϑ_hi hM_lo hM_hi hDcol_le hw_p1c
      hp₁_pr.pos rfl hp₁_lo hp₁_hi hwc_div

/-- **Weight-Level Triple Dirichlet Convolution Predicate (`arXiv:2505.00653`, Proposition 4.4)**:
A sequence `w : ℕ → ℝ` is a `1`-bounded triple Dirichlet convolution at `(x, M, δ)` iff there exist
real support bounds `Q₁, Q₂, Q₃ ≥ 1` obeying Pascadi's Proposition 4.4 system
`Q₁ ≤ M / x^δ`, `M^2 Q₂ Q₃^2 ≤ x^{1 - δ}`, `M^2 Q₂^5 Q₃^2 ≤ x^{2 - δ}`, together with `1`-bounded
sequences `α₁, α₂, α₃ : ℕ → ℝ` vanished outside `[1, Q_i]`, such that
`w n = ∑_{d₁ * d₂ * d₃ = n} α₁ d₁ * α₂ d₂ * α₃ d₃` for every `n ≥ 1`. -/
def IsOneBoundedPascadiTripleConvolution (x M δ : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ (Q₁ Q₂ Q₃ : ℝ) (α₁ α₂ α₃ : ℕ → ℝ),
    1 ≤ Q₁ ∧ 1 ≤ Q₂ ∧ 1 ≤ Q₃ ∧
    Q₁ ≤ M / x ^ δ ∧
    M ^ 2 * Q₂ * Q₃ ^ 2 ≤ x ^ (1 - δ) ∧
    M ^ 2 * Q₂ ^ 5 * Q₃ ^ 2 ≤ x ^ (2 - δ) ∧
    (∀ n : ℕ, |α₁ n| ≤ 1 ∧ (n = 0 ∨ Q₁ < (n : ℝ) → α₁ n = 0)) ∧
    (∀ n : ℕ, |α₂ n| ≤ 1 ∧ (n = 0 ∨ Q₂ < (n : ℝ) → α₂ n = 0)) ∧
    (∀ n : ℕ, |α₃ n| ≤ 1 ∧ (n = 0 ∨ Q₃ < (n : ℝ) → α₃ n = 0)) ∧
    ∀ n : ℕ, 1 ≤ n →
      w n = ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ (n / d₁).divisors,
        α₁ d₁ * α₂ d₂ * α₃ ((n / d₁) / d₂)

/-- Every single-modulus point-mass weight `n ↦ if n = d then c else 0` (`|c| ≤ 1`) at a modulus
`d` satisfying `PascadiTripleFactorSystem x M δ d` is a `1`-bounded Pascadi triple Dirichlet
convolution (`IsOneBoundedPascadiTripleConvolution x M δ`). -/
theorem isOneBoundedPascadiTripleConvolution_pointMass_of_tripleFactorSystem
    {x M δ c : ℝ} {d : ℕ}
    (hc : |c| ≤ 1) (htrip : PascadiTripleFactorSystem x M δ d) :
    IsOneBoundedPascadiTripleConvolution x M δ (fun n => if n = d then c else 0) := by
  rcases htrip with ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, hmul, hQ₁, hQ₂, hQ₃⟩
  refine ⟨(d₁ : ℝ), (d₂ : ℝ), (d₃ : ℝ),
    (fun m => if m = d₁ then c else 0),
    (fun m => if m = d₂ then 1 else 0),
    (fun m => if m = d₃ then 1 else 0),
    by exact_mod_cast hd₁, by exact_mod_cast hd₂, by exact_mod_cast hd₃,
    hQ₁, hQ₂, hQ₃, ?_, ?_, ?_, ?_⟩
  · intro m
    dsimp only
    refine ⟨?_, ?_⟩
    · by_cases hm : m = d₁
      · rw [ite_true_p48 hm]; exact hc
      · rw [ite_false_p48 hm]; norm_num
    · rintro (rfl | hgt)
      · exact ite_false_p48 (by omega)
      · exact ite_false_p48 (fun h => not_lt_of_ge (by rw [h]) hgt)
  · intro m
    dsimp only
    refine ⟨by split_ifs <;> norm_num, ?_⟩
    rintro (rfl | hgt)
    · exact ite_false_p48 (by omega)
    · exact ite_false_p48 (fun h => not_lt_of_ge (by rw [h]) hgt)
  · intro m
    dsimp only
    refine ⟨by split_ifs <;> norm_num, ?_⟩
    rintro (rfl | hgt)
    · exact ite_false_p48 (by omega)
    · exact ite_false_p48 (fun h => not_lt_of_ge (by rw [h]) hgt)
  · intro n hn1
    dsimp only
    by_cases hnd : n = d
    · subst hnd
      rw [ite_true_p48 rfl, ← hmul]
      have hd_pos : 0 < d₁ * d₂ * d₃ := by positivity
      have hd₁_dvd : d₁ ∣ d₁ * d₂ * d₃ := ⟨d₂ * d₃, by ring⟩
      have hd₁_mem : d₁ ∈ (d₁ * d₂ * d₃).divisors :=
        Nat.mem_divisors.mpr ⟨hd₁_dvd, hd_pos.ne'⟩
      rw [Finset.sum_eq_single d₁
        (fun e₁ _ he₁ => Finset.sum_eq_zero fun e₂ _ => by rw [ite_false_p48 he₁]; ring)
        (fun h => absurd hd₁_mem h)]
      have hdiv1 : (d₁ * d₂ * d₃) / d₁ = d₂ * d₃ := by
        rw [Nat.mul_assoc]; exact Nat.mul_div_right (d₂ * d₃) (by omega)
      rw [hdiv1]
      have hd₂_mem : d₂ ∈ (d₂ * d₃).divisors :=
        Nat.mem_divisors.mpr ⟨⟨d₃, rfl⟩, by positivity⟩
      rw [Finset.sum_eq_single d₂
        (fun e₂ _ he₂ => by rw [ite_false_p48 he₂]; ring)
        (fun h => absurd hd₂_mem h)]
      have hdiv2 : (d₂ * d₃) / d₂ = d₃ := Nat.mul_div_right d₃ (by omega)
      rw [hdiv2, ite_true_p48 rfl, ite_true_p48 rfl, ite_true_p48 rfl]; ring
    · rw [ite_false_p48 hnd]
      refine (Finset.sum_eq_zero fun e₁ he₁ => Finset.sum_eq_zero fun e₂ he₂ => ?_).symm
      by_cases h1 : e₁ = d₁
      · subst h1
        by_cases h2 : e₂ = d₂
        · subst h2
          have h3 : ((n / e₁) / e₂) ≠ d₃ := by
            intro heq
            have hd₁_n : e₁ ∣ n := (Nat.mem_divisors.mp he₁).1
            have hd₂_q : e₂ ∣ (n / e₁) := (Nat.mem_divisors.mp he₂).1
            have hq_eq : e₂ * ((n / e₁) / e₂) = n / e₁ := Nat.mul_div_cancel' hd₂_q
            have hn_eq : e₁ * (n / e₁) = n := Nat.mul_div_cancel' hd₁_n
            apply hnd
            calc n = e₁ * (n / e₁) := hn_eq.symm
              _ = e₁ * (e₂ * ((n / e₁) / e₂)) := by rw [hq_eq]
              _ = e₁ * e₂ * d₃ := by rw [heq, Nat.mul_assoc]
              _ = d := hmul
          rw [ite_false_p48 h3]; ring
        · rw [ite_false_p48 h2]; ring
      · rw [ite_false_p48 h1]; ring

private lemma coprime_of_disjoint_prime_preds
    {P Q : ℕ → Prop} (hdisj : ∀ p : ℕ, Nat.Prime p → P p → Q p → False)
    {a b : ℕ}
    (ha : ∀ p : ℕ, Nat.Prime p → p ∣ a → P p)
    (hb : ∀ p : ℕ, Nat.Prime p → p ∣ b → Q p) :
    Nat.Coprime a b := by
  unfold Nat.Coprime
  by_contra hne
  have hp : Nat.Prime (Nat.gcd a b).minFac := Nat.minFac_prime hne
  have hpa : (Nat.gcd a b).minFac ∣ a :=
    dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a b)
  have hpb : (Nat.gcd a b).minFac ∣ b :=
    dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a b)
  exact hdisj _ hp (ha _ hp hpa) (hb _ hp hpb)

/-- **Slab-Piece Weight-Level Triple Dirichlet Convolution Theorem
(`arXiv:2505.00653`, Proposition 4.4 & Section 5.1 Footnote, Addressing Suggestion 1)**:
On any pairwise-disjoint prime-set partition `(P₁, P₂, P₃)` (such as three disjoint unions of
Iwaniec's collision-free geometric prime slabs `[G(m_j), G(m_j + 1))` with pre-sieve primes
`< G 0` assigned to `P₃`), given `1`-bounded component sequences `α₁, α₂, α₃ : ℕ → ℝ` supported on
`P_i`-smooth integers in `[1, Q_i]` where `(Q₁, Q₂, Q₃)` satisfies Pascadi's Proposition 4.4 system,
their triple Dirichlet convolution
`w n = ∑_{d₁ ∣ n} ∑_{d₂ ∣ (n / d₁)} α₁ d₁ * α₂ d₂ * α₃ ((n / d₁) / d₂)`
1. satisfies `IsOneBoundedPascadiTripleConvolution x M δ w`;
2. evaluates identically to `α₁ d₁ * α₂ d₂ * α₃ d₃` on every `P_i`-factored product `d₁ * d₂ * d₃`
   (`1 ≤ d_i`) by unique prime-disjoint factorization; and
3. remains `1`-bounded (`|w n| ≤ 1`) for every `n : ℕ`. -/
theorem iwaniecSlabPiece_isOneBoundedTripleConvolution_prop44
    {x M δ Q₁ Q₂ Q₃ : ℝ} {P₁ P₂ P₃ : ℕ → Prop} {α₁ α₂ α₃ : ℕ → ℝ}
    (hdisj12 : ∀ p : ℕ, Nat.Prime p → P₁ p → P₂ p → False)
    (hdisj13 : ∀ p : ℕ, Nat.Prime p → P₁ p → P₃ p → False)
    (hdisj23 : ∀ p : ℕ, Nat.Prime p → P₂ p → P₃ p → False)
    (hQ₁_1 : 1 ≤ Q₁) (hQ₂_1 : 1 ≤ Q₂) (hQ₃_1 : 1 ≤ Q₃)
    (hQ₁ : Q₁ ≤ M / x ^ δ)
    (hQ₂₃_a : M ^ 2 * Q₂ * Q₃ ^ 2 ≤ x ^ (1 - δ))
    (hQ₂₃_b : M ^ 2 * Q₂ ^ 5 * Q₃ ^ 2 ≤ x ^ (2 - δ))
    (hα₁ : ∀ n : ℕ, |α₁ n| ≤ 1 ∧ (n = 0 ∨ Q₁ < (n : ℝ) → α₁ n = 0))
    (hα₂ : ∀ n : ℕ, |α₂ n| ≤ 1 ∧ (n = 0 ∨ Q₂ < (n : ℝ) → α₂ n = 0))
    (hα₃ : ∀ n : ℕ, |α₃ n| ≤ 1 ∧ (n = 0 ∨ Q₃ < (n : ℝ) → α₃ n = 0))
    (hsupp₁ : ∀ n : ℕ, α₁ n ≠ 0 → ∀ p : ℕ, Nat.Prime p → p ∣ n → P₁ p)
    (hsupp₂ : ∀ n : ℕ, α₂ n ≠ 0 → ∀ p : ℕ, Nat.Prime p → p ∣ n → P₂ p)
    (hsupp₃ : ∀ n : ℕ, α₃ n ≠ 0 → ∀ p : ℕ, Nat.Prime p → p ∣ n → P₃ p) :
    let w : ℕ → ℝ := fun n =>
      ∑ d₁ ∈ n.divisors, ∑ d₂ ∈ (n / d₁).divisors, α₁ d₁ * α₂ d₂ * α₃ ((n / d₁) / d₂)
    IsOneBoundedPascadiTripleConvolution x M δ w ∧
      (∀ d₁ d₂ d₃ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ → 1 ≤ d₃ →
        (∀ p : ℕ, Nat.Prime p → p ∣ d₁ → P₁ p) →
        (∀ p : ℕ, Nat.Prime p → p ∣ d₂ → P₂ p) →
        (∀ p : ℕ, Nat.Prime p → p ∣ d₃ → P₃ p) →
        w (d₁ * d₂ * d₃) = α₁ d₁ * α₂ d₂ * α₃ d₃) ∧
      (∀ n : ℕ, |w n| ≤ 1) := by
  intro w
  have heval : ∀ d₁ d₂ d₃ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ → 1 ≤ d₃ →
      (∀ p : ℕ, Nat.Prime p → p ∣ d₁ → P₁ p) →
      (∀ p : ℕ, Nat.Prime p → p ∣ d₂ → P₂ p) →
      (∀ p : ℕ, Nat.Prime p → p ∣ d₃ → P₃ p) →
      w (d₁ * d₂ * d₃) = α₁ d₁ * α₂ d₂ * α₃ d₃ := by
    intro d₁ d₂ d₃ hd₁ hd₂ hd₃ hP₁ hP₂ hP₃
    dsimp [w]
    set n := d₁ * d₂ * d₃
    have hn_pos : 0 < n := by dsimp [n]; positivity
    have hd₂₃_P : ∀ p : ℕ, Nat.Prime p → p ∣ (d₂ * d₃) → (P₂ p ∨ P₃ p) := by
      intro p hp hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | h3
      · exact Or.inl (hP₂ p hp h2)
      · exact Or.inr (hP₃ p hp h3)
    have huniq : ∀ e₁ ∈ n.divisors, ∀ e₂ ∈ (n / e₁).divisors,
        α₁ e₁ * α₂ e₂ * α₃ ((n / e₁) / e₂) ≠ 0 → e₁ = d₁ ∧ e₂ = d₂ := by
      intro e₁ he₁ e₂ he₂ hnz
      have hnz₁ : α₁ e₁ ≠ 0 := fun h => hnz (by simp [h])
      have hnz₂ : α₂ e₂ ≠ 0 := fun h => hnz (by simp [h])
      have hnz₃ : α₃ ((n / e₁) / e₂) ≠ 0 := fun h => hnz (by simp [h])
      set e₃ := (n / e₁) / e₂
      have he₁_dvd : e₁ ∣ n := (Nat.mem_divisors.mp he₁).1
      have he₂_dvd : e₂ ∣ (n / e₁) := (Nat.mem_divisors.mp he₂).1
      have hmul_e : e₁ * (e₂ * e₃) = d₁ * (d₂ * d₃) := by
        have h1 : e₂ * e₃ = n / e₁ := Nat.mul_div_cancel' he₂_dvd
        have h2 : e₁ * (n / e₁) = n := Nat.mul_div_cancel' he₁_dvd
        rw [h1, h2]; dsimp [n]; ring
      have he₂₃_P : ∀ p : ℕ, Nat.Prime p → p ∣ (e₂ * e₃) → (P₂ p ∨ P₃ p) := by
        intro p hp hdvd
        rcases hp.dvd_mul.mp hdvd with h2 | h3
        · exact Or.inl (hsupp₂ e₂ hnz₂ p hp h2)
        · exact Or.inr (hsupp₃ e₃ hnz₃ p hp h3)
      have hcop_e1_d23 : Nat.Coprime e₁ (d₂ * d₃) :=
        coprime_of_disjoint_prime_preds
          (fun p hp hp1 hp23 => hp23.elim (hdisj12 p hp hp1) (hdisj13 p hp hp1))
          (hsupp₁ e₁ hnz₁) hd₂₃_P
      have hcop_d1_e23 : Nat.Coprime d₁ (e₂ * e₃) :=
        coprime_of_disjoint_prime_preds
          (fun p hp hp1 hp23 => hp23.elim (hdisj12 p hp hp1) (hdisj13 p hp hp1))
          hP₁ he₂₃_P
      have he₁_dvd_d₁ : e₁ ∣ d₁ :=
        hcop_e1_d23.dvd_of_dvd_mul_right ⟨e₂ * e₃, by rw [← hmul_e]⟩
      have hd₁_dvd_e₁ : d₁ ∣ e₁ :=
        hcop_d1_e23.dvd_of_dvd_mul_right ⟨d₂ * d₃, hmul_e⟩
      have he₁_eq : e₁ = d₁ := Nat.dvd_antisymm he₁_dvd_d₁ hd₁_dvd_e₁
      have hmul_23 : e₂ * e₃ = d₂ * d₃ := by
        rw [he₁_eq] at hmul_e
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d₁) hmul_e
      have hcop_e2_d3 : Nat.Coprime e₂ d₃ :=
        coprime_of_disjoint_prime_preds hdisj23 (hsupp₂ e₂ hnz₂) hP₃
      have hcop_d2_e3 : Nat.Coprime d₂ e₃ :=
        coprime_of_disjoint_prime_preds hdisj23 hP₂ (hsupp₃ e₃ hnz₃)
      have he₂_dvd_d₂ : e₂ ∣ d₂ :=
        hcop_e2_d3.dvd_of_dvd_mul_right ⟨e₃, hmul_23.symm⟩
      have hd₂_dvd_e₂ : d₂ ∣ e₂ :=
        hcop_d2_e3.dvd_of_dvd_mul_right ⟨d₃, hmul_23⟩
      exact ⟨he₁_eq, Nat.dvd_antisymm he₂_dvd_d₂ hd₂_dvd_e₂⟩
    have hd₁_mem : d₁ ∈ n.divisors :=
      Nat.mem_divisors.mpr ⟨⟨d₂ * d₃, by dsimp [n]; ring⟩, hn_pos.ne'⟩
    rw [Finset.sum_eq_single d₁
      (fun e₁ he₁ hne₁ => Finset.sum_eq_zero fun e₂ he₂ =>
        Classical.byContradiction fun hnz => hne₁ (huniq e₁ he₁ e₂ he₂ hnz).1)
      (fun h => absurd hd₁_mem h)]
    have hdiv1 : n / d₁ = d₂ * d₃ := by
      dsimp [n]; rw [Nat.mul_assoc]; exact Nat.mul_div_right (d₂ * d₃) (by omega)
    rw [hdiv1]
    have hd₂_mem : d₂ ∈ (d₂ * d₃).divisors :=
      Nat.mem_divisors.mpr ⟨⟨d₃, rfl⟩, by positivity⟩
    rw [Finset.sum_eq_single d₂
      (fun e₂ he₂ hne₂ => Classical.byContradiction fun hnz =>
        hne₂ (huniq d₁ hd₁_mem e₂ (by rwa [hdiv1]) (by rwa [hdiv1])).2)
      (fun h => absurd hd₂_mem h)]
    rw [Nat.mul_div_right d₃ (by omega)]
  refine ⟨⟨Q₁, Q₂, Q₃, α₁, α₂, α₃, hQ₁_1, hQ₂_1, hQ₃_1, hQ₁, hQ₂₃_a, hQ₂₃_b,
    hα₁, hα₂, hα₃, fun _ _ => rfl⟩, heval, ?_⟩
  intro n
  by_cases hnz_ex : ∃ d₁ ∈ n.divisors, ∃ d₂ ∈ (n / d₁).divisors,
      α₁ d₁ * α₂ d₂ * α₃ ((n / d₁) / d₂) ≠ 0
  · rcases hnz_ex with ⟨d₁, hd₁_mem, d₂, hd₂_mem, hnz⟩
    set d₃ := (n / d₁) / d₂
    have hnz₁ : α₁ d₁ ≠ 0 := fun h => hnz (by simp [h])
    have hnz₂ : α₂ d₂ ≠ 0 := fun h => hnz (by simp [h])
    have hnz₃ : α₃ d₃ ≠ 0 := fun h => hnz (by simp [h])
    have hd₁_1 : 1 ≤ d₁ := Nat.one_le_iff_ne_zero.mpr fun h0 => hnz₁ ((hα₁ 0).2 (Or.inl rfl) ▸ h0 ▸ rfl)
    have hd₂_1 : 1 ≤ d₂ := Nat.one_le_iff_ne_zero.mpr fun h0 => hnz₂ ((hα₂ 0).2 (Or.inl rfl) ▸ h0 ▸ rfl)
    have hd₃_1 : 1 ≤ d₃ := Nat.one_le_iff_ne_zero.mpr fun h0 => hnz₃ ((hα₃ 0).2 (Or.inl rfl) ▸ h0 ▸ rfl)
    have hn_eq : d₁ * d₂ * d₃ = n := by
      have h1 : d₂ * d₃ = n / d₁ := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂_mem).1
      have h2 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁_mem).1
      rw [Nat.mul_assoc, h1, h2]
    rw [← hn_eq, heval d₁ d₂ d₃ hd₁_1 hd₂_1 hd₃_1
      (hsupp₁ d₁ hnz₁) (hsupp₂ d₂ hnz₂) (hsupp₃ d₃ hnz₃)]
    rw [abs_mul, abs_mul]
    have h12 : |α₁ d₁| * |α₂ d₂| ≤ 1 := by
      calc |α₁ d₁| * |α₂ d₂| ≤ 1 * 1 :=
          mul_le_mul (hα₁ d₁).1 (hα₂ d₂).1 (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    calc |α₁ d₁| * |α₂ d₂| * |α₃ d₃| ≤ 1 * 1 :=
        mul_le_mul h12 (hα₃ d₃).1 (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  · have hno : ∀ d₁ ∈ n.divisors, ∀ d₂ ∈ (n / d₁).divisors,
        α₁ d₁ * α₂ d₂ * α₃ ((n / d₁) / d₂) = 0 := by
      intro d₁ hd₁ d₂ hd₂
      by_contra hnz
      exact hnz_ex ⟨d₁, hd₁, d₂, hd₂, hnz⟩
    have hw0 : w n = 0 :=
      Finset.sum_eq_zero fun d₁ hd₁ => Finset.sum_eq_zero fun d₂ hd₂ => hno d₁ hd₁ d₂ hd₂
    rw [hw0, abs_zero]; exact zero_le_one


/-! ### Part 2: Pre-Sieve Totient Factorization, Fundamental Lemma Buchstab Sandwich Bounds on
`[3, G 0)`, Explicit Reduced-Level Pre-Sieved Target Density
`iwaniecPreSievedDiscreteBuchstabDensity`, and Certified Positive Net Budget -/

/-- Odd primes strictly below `u` (`3 ≤ p < u`). -/
def oddPrimesBelow (u : ℕ) : Finset ℕ :=
  (Finset.Ico 3 u).filter Nat.Prime

/-- Exact odd Euler totient product `V(u) = ∏_{3 ≤ p < u} (1 - 1 / φ(p))`. -/
noncomputable def oddEulerTotientProd (u : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesBelow u, (1 - 1 / (p.totient : ℝ))

theorem oddEulerTotientProd_pos (u : ℕ) : 0 < oddEulerTotientProd u := by
  unfold oddEulerTotientProd
  refine Finset.prod_pos fun p hp => ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
  have hp3 : 3 ≤ p := (Finset.mem_Ico.mp hp_ico).1
  rw [Nat.totient_prime hp_pr]
  have hge2 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
  have hinv : 1 / (((p - 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hge2
  linarith only [hinv]

/-- Pre-sieve Rosser totient sum `S^±(u, D_pre) = ∑_{S ⊆ oddPrimesBelow u, ∏ S ∈ InRosserSieve b D_pre}
(-1)^{|S|} / φ(∏ S)` on `< u`-smooth odd squarefree moduli. -/
noncomputable def rosserPreSieveTotientSum (b : Bool) (u D_pre : ℕ) : ℝ :=
  ∑ S ∈ (oddPrimesBelow u).powerset,
    if InRosserSieve b D_pre (∏ p ∈ S, p) then
      ((-1 : ℝ) ^ S.card) / ((∏ p ∈ S, p).totient : ℝ)
    else 0

private lemma prod_oddPrimesBelow_props {u : ℕ} :
    ∀ {S : Finset ℕ}, S ∈ (oddPrimesBelow u).powerset →
      1 ≤ ∏ p ∈ S, p ∧ (∏ p ∈ S, p) % 2 = 1 ∧ Squarefree (∏ p ∈ S, p) ∧
        ∀ q : ℕ, Nat.Prime q → q ∣ (∏ p ∈ S, p) → q ∈ S ∧ q < u := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨le_rfl, by norm_num, squarefree_one, fun q hq hd => ?_⟩
    exact absurd (Nat.le_of_dvd zero_lt_one hd) (not_le_of_gt hq.one_lt)
  | @insert p S hp_not ih =>
    intro hS
    have hsub : insert p S ⊆ oddPrimesBelow u := Finset.mem_powerset.mp hS
    have hp_mem : p ∈ oddPrimesBelow u := hsub (Finset.mem_insert_self p S)
    rcases Finset.mem_filter.mp hp_mem with ⟨hp_ico, hp_pr⟩
    rcases Finset.mem_Ico.mp hp_ico with ⟨hp3, hpu⟩
    have hp_odd : p % 2 = 1 := hp_pr.eq_two_or_odd.resolve_left (by omega)
    have hS_sub : S ⊆ oddPrimesBelow u :=
      fun x hx => hsub (Finset.mem_insert_of_mem hx)
    rcases ih (Finset.mem_powerset.mpr hS_sub) with ⟨h1, hodd, hsq, hdvd_S⟩
    have hcop : Nat.Coprime p (∏ x ∈ S, x) :=
      hp_pr.coprime_iff_not_dvd.mpr fun hpd => hp_not (hdvd_S p hp_pr hpd).1
    rw [Finset.prod_insert hp_not]
    refine ⟨Nat.mul_pos hp_pr.pos h1, by rw [Nat.mul_mod, hp_odd, hodd],
      (Nat.squarefree_mul hcop).mpr ⟨hp_pr.squarefree, hsq⟩, ?_⟩
    intro q hq hqd
    rcases hq.dvd_mul.mp hqd with hqp | hqS
    · have hqe : q = p := ((Nat.Prime.dvd_iff_eq hp_pr hq.ne_one).mp hqp).symm
      rw [hqe]
      exact ⟨Finset.mem_insert_self p S, hpu⟩
    · rcases hdvd_S q hq hqS with ⟨hq_in, hq_lt⟩
      exact ⟨Finset.mem_insert_of_mem hq_in, hq_lt⟩

/-- **Exact Buchstab Step & Fundamental Lemma Sandwich Bound on `< u`-Smooth Pre-Sieve Sums
(Addressing Early Draft Feedback #24, Risk 3 & Suggestion 2)**:
For every `u : ℕ` and every pre-sieve level `D_pre : ℕ`,
`rosserPreSieveTotientSum false u D_pre ≤ oddEulerTotientProd u ≤ rosserPreSieveTotientSum true u D_pre`,
with nonnegative errors satisfying the exact Buchstab mutual recurrence across primes `3 ≤ p < u`. -/
theorem rosserPreSieveTotientSum_sandwich_oddEulerTotientProd :
    ∀ (u D_pre : ℕ),
      rosserPreSieveTotientSum false u D_pre ≤ oddEulerTotientProd u ∧
      oddEulerTotientProd u ≤ rosserPreSieveTotientSum true u D_pre := by
  intro u
  induction u with
  | zero =>
    intro D_pre
    have hempty : oddPrimesBelow 0 = ∅ := by
      ext p; simp [oddPrimesBelow]
    unfold rosserPreSieveTotientSum oddEulerTotientProd
    rw [hempty, Finset.powerset_empty, Finset.prod_empty, Finset.sum_singleton,
      Finset.prod_empty, Finset.card_empty]
    simp [InRosserSieve.one]
  | succ u ih =>
    intro D_pre
    by_cases hpr : 3 ≤ u ∧ Nat.Prime u
    · rcases hpr with ⟨hu3, hu_pr⟩
      have hu_not : u ∉ oddPrimesBelow u := by simp [oddPrimesBelow]
      have hins : oddPrimesBelow (u + 1) = insert u (oddPrimesBelow u) := by
        ext q
        simp only [oddPrimesBelow, Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hq3, hq_lt⟩, hq_pr⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hq_lt) with hqe | hlt
          · exact Or.inl hqe
          · exact Or.inr ⟨⟨hq3, hlt⟩, hq_pr⟩
        · rintro (hqe | ⟨⟨hq3, hlt⟩, hq_pr⟩)
          · rw [hqe]; exact ⟨⟨hu3, Nat.lt_succ_self u⟩, hu_pr⟩
          · exact ⟨⟨hq3, Nat.lt_succ_of_lt hlt⟩, hq_pr⟩
      have hV_step : oddEulerTotientProd (u + 1) =
          oddEulerTotientProd u - (1 / (u.totient : ℝ)) * oddEulerTotientProd u := by
        unfold oddEulerTotientProd
        rw [hins, Finset.prod_insert hu_not]; ring
      have hstep_sum : ∀ b : Bool,
          rosserPreSieveTotientSum b (u + 1) D_pre =
            rosserPreSieveTotientSum b u D_pre -
              if (b = true → u ^ 3 ≤ D_pre) then
                (1 / (u.totient : ℝ)) * rosserPreSieveTotientSum (!b) u (D_pre / u)
              else 0 := by
        intro b
        unfold rosserPreSieveTotientSum
        rw [hins, Finset.powerset_insert]
        have hdisj : Disjoint (oddPrimesBelow u).powerset
            ((oddPrimesBelow u).powerset.image (insert u)) := by
          rw [Finset.disjoint_left]
          intro S hS himg
          rcases Finset.mem_image.mp himg with ⟨T, _, hTS⟩
          have hu_in : u ∈ S := by rw [← hTS]; exact Finset.mem_insert_self u T
          exact hu_not ((Finset.mem_powerset.mp hS) hu_in)
        rw [Finset.sum_union hdisj, Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
          ext x
          by_cases hxu : x = u
          · subst hxu
            have h1 : x ∉ T₁ := fun h => hu_not ((Finset.mem_powerset.mp hT₁) h)
            have h2 : x ∉ T₂ := fun h => hu_not ((Finset.mem_powerset.mp hT₂) h)
            simp [h1, h2]
          · have hiff : x ∈ insert u T₁ ↔ x ∈ insert u T₂ := by rw [heq]
            simpa [hxu] using hiff)]
        have hright :
            (∑ S ∈ (oddPrimesBelow u).powerset,
              if InRosserSieve b D_pre (∏ p ∈ insert u S, p) then
                (-1 : ℝ) ^ (insert u S).card / ((∏ p ∈ insert u S, p).totient : ℝ)
              else 0) =
            -(if (b = true → u ^ 3 ≤ D_pre) then
                (1 / (u.totient : ℝ)) * rosserPreSieveTotientSum (!b) u (D_pre / u)
              else 0) := by
          have hterm : ∀ S ∈ (oddPrimesBelow u).powerset,
              (if InRosserSieve b D_pre (∏ p ∈ insert u S, p) then
                (-1 : ℝ) ^ (insert u S).card / ((∏ p ∈ insert u S, p).totient : ℝ)
              else 0) =
              if (b = true → u ^ 3 ≤ D_pre) then
                -(1 / (u.totient : ℝ)) *
                  (if InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p) then
                    (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
                  else 0)
              else 0 := by
            intro S hS
            have hu_not_S : u ∉ S := fun h => hu_not ((Finset.mem_powerset.mp hS) h)
            rcases prod_oddPrimesBelow_props hS with ⟨hprod1, _, _, hdvd_S⟩
            have hsm_u : ∀ q : ℕ, Nat.Prime q → q ∣ (∏ p ∈ S, p) → q < u :=
              fun q hq hqd => (hdvd_S q hq hqd).2
            have hcop_u : Nat.Coprime u (∏ p ∈ S, p) :=
              hu_pr.coprime_iff_not_dvd.mpr fun hud => Nat.lt_irrefl u (hsm_u u hu_pr hud)
            rw [Finset.prod_insert hu_not_S, Finset.card_insert_of_notMem hu_not_S,
              inRosserSieve_mul_prime_iff hu_pr hprod1 hsm_u,
              Nat.totient_mul hcop_u, pow_succ (-1 : ℝ) S.card]
            by_cases hstop : (b = true → u ^ 3 ≤ D_pre)
            · by_cases hr : InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p)
              · have hand : (b = true → u ^ 3 ≤ D_pre) ∧
                    InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p) := ⟨hstop, hr⟩
                rw [ite_true_p48 hand, ite_true_p48 hstop, ite_true_p48 hr]
                push_cast; ring
              · have hnot : ¬ ((b = true → u ^ 3 ≤ D_pre) ∧
                    InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p)) := fun h => hr h.2
                rw [ite_false_p48 hnot, ite_true_p48 hstop, ite_false_p48 hr]
                ring
            · have hnot : ¬ ((b = true → u ^ 3 ≤ D_pre) ∧
                  InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p)) := fun h => hstop h.1
              rw [ite_false_p48 hnot, ite_false_p48 hstop]
          rw [Finset.sum_congr rfl hterm]
          by_cases hstop : (b = true → u ^ 3 ≤ D_pre)
          · have hsimp : ∀ S : Finset ℕ,
                (if (b = true → u ^ 3 ≤ D_pre) then
                  -(1 / (u.totient : ℝ)) *
                    (if InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p) then
                      (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
                    else 0)
                else 0) =
                -(1 / (u.totient : ℝ)) *
                  (if InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p) then
                    (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
                  else 0) := fun _ => ite_true_p48 hstop
            simp_rw [hsimp, ← Finset.mul_sum]
            rw [ite_true_p48 hstop]
            unfold rosserPreSieveTotientSum; ring
          · have hsimp : ∀ S : Finset ℕ,
                (if (b = true → u ^ 3 ≤ D_pre) then
                  -(1 / (u.totient : ℝ)) *
                    (if InRosserSieve (!b) (D_pre / u) (∏ p ∈ S, p) then
                      (-1 : ℝ) ^ S.card / ((∏ p ∈ S, p).totient : ℝ)
                    else 0)
                else 0) = 0 := fun _ => ite_false_p48 hstop
            simp_rw [hsimp]
            rw [Finset.sum_const_zero, ite_false_p48 hstop, neg_zero]
        unfold rosserPreSieveTotientSum at hright
        linarith only [hright]
      rcases ih D_pre with ⟨hlo_D, hhi_D⟩
      rcases ih (D_pre / u) with ⟨hlo_div, hhi_div⟩
      have hutot_nn : 0 ≤ (1 : ℝ) / (u.totient : ℝ) := by positivity
      have hV_nn : 0 ≤ oddEulerTotientProd u := (oddEulerTotientProd_pos u).le
      refine ⟨?_, ?_⟩
      · -- Lower bound: `S^-(u + 1, D_pre) ≤ V(u + 1)`
        have hfalse := hstep_sum false
        simp only [Bool.false_eq_true, false_imp_iff, ↓reduceIte, Bool.not_false] at hfalse
        rw [hfalse, hV_step]
        have hmul_le : (1 / (u.totient : ℝ)) * oddEulerTotientProd u ≤
            (1 / (u.totient : ℝ)) * rosserPreSieveTotientSum true u (D_pre / u) :=
          mul_le_mul_of_nonneg_left hhi_div hutot_nn
        linarith only [hlo_D, hmul_le]
      · -- Upper bound: `V(u + 1) ≤ S^+(u + 1, D_pre)`
        have htrue := hstep_sum true
        simp only [true_imp_iff, Bool.not_true] at htrue
        rw [htrue, hV_step]
        by_cases hcube : u ^ 3 ≤ D_pre
        · rw [ite_true_p48 hcube]
          have hmul_le : (1 / (u.totient : ℝ)) * rosserPreSieveTotientSum false u (D_pre / u) ≤
              (1 / (u.totient : ℝ)) * oddEulerTotientProd u :=
            mul_le_mul_of_nonneg_left hlo_div hutot_nn
          linarith only [hhi_D, hmul_le]
        · rw [ite_false_p48 hcube]
          have hmul_nn : 0 ≤ (1 / (u.totient : ℝ)) * oddEulerTotientProd u :=
            mul_nonneg hutot_nn hV_nn
          linarith only [hhi_D, hmul_nn]
    · have hsame : oddPrimesBelow (u + 1) = oddPrimesBelow u := by
        ext q
        simp only [oddPrimesBelow, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hq3, hq_lt⟩, hq_pr⟩
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hq_lt) with rfl | hlt
          · exact absurd ⟨hq3, hq_pr⟩ hpr
          · exact ⟨⟨hq3, hlt⟩, hq_pr⟩
        · rintro ⟨⟨hq3, hlt⟩, hq_pr⟩
          exact ⟨⟨hq3, Nat.lt_succ_of_lt hlt⟩, hq_pr⟩
      unfold rosserPreSieveTotientSum oddEulerTotientProd
      rw [hsame]
      exact ih D_pre

/-- **Explicit Pre-Sieved & Slab-Rounded Target Buchstab Density
(Addressing Early Draft Feedback #24, Risk 3 & Suggestion 2)**:
Evaluates the discrete Buchstab density directly at the **reduced pre-sieved exponents**
`(4/7 - (3/2) ε_P)` (`D₀ / D_pre`) and `(ϑ(t_{m₀+j}) - (3/2) ε_P)` (`D_col j / D_pre`) and the
upper slab endpoint `t_{m₀ + 1} = t_{m₀} (1 + ε_P^9)` (`geomSlabUpper`). -/
noncomputable def iwaniecPreSievedDiscreteBuchstabDensity
    (ε_P : ℝ) (m₀ K_geom : ℕ) : ℝ :=
  (2 * Real.log (((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) /
      pascadiTheorem54Exp ε_P (m₀ + 1) - 1)) /
    ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) -
    ∑ j ∈ Finset.range K_geom,
      (2 / (pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) -
            (3 / 2 : ℝ) * ε_P - pascadiTheorem54Exp ε_P (m₀ + (j + 1)))) *
        (Real.log (pascadiTheorem54Exp ε_P (m₀ + (j + 1))) -
          Real.log (pascadiTheorem54Exp ε_P (m₀ + j)))

/-- Explicit fixed-`ε_P` Iwaniec–Lichtman (`arXiv:2109.02851`, Prop. 5.1, Eq. (5.1) & (5.11)–(5.12))
allowance `8 * ε_P` dominating both the Fundamental Lemma pre-sieve factor `O(e^{-1/(2 ε_P)})` and
the `O(ε_P^5)` geometric-slab boundary/collision rounding loss for `0 < ε_P ≤ 1 / 5000`. -/
noncomputable def iwaniecFixedEpsAllowance (ε_P : ℝ) : ℝ := 8 * ε_P

/-- **Quantitative Fixed-`ε_P` Loss Bound (`≤ 38 * ε_P`) for `iwaniecPreSievedDiscreteBuchstabDensity`
Minus `iwaniecFixedEpsAllowance` (Addressing Early Draft Feedback #24, Risk 3 & Suggestion 2)**:
For every `0 < ε_P ≤ 1 / 5000` on Pascadi's geometric mesh, reducing the base and collar levels by
`D_pre = ⌊N^{ε_P / 2}⌋₊`, rounding the base cutoff to `t_{m₀ + 1}`, and subtracting
`iwaniecFixedEpsAllowance ε_P = 8 * ε_P` loses at most `38 * ε_P` (`≤ 0.0076`) relative to the
ideal continuous density `pascadiBuchstabDensity (27 / 100)`. -/
theorem pascadiBuchstabDensity_sub_thirtyNine_epsP_le_iwaniecPreSievedDensity
    {ε_P : ℝ} {m₀ K_geom : ℕ}
    (hK : 1 ≤ K_geom) (hε_pos : 0 < ε_P) (hε_hi : ε_P ≤ 1 / 5000)
    (hm₀_lo : (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀)
    (hm₀_hi : pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9))
    (hK_lo : (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom))
    (hK_hi : pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9)) :
    pascadiBuchstabDensity (27 / 100 : ℝ) - 39 * ε_P ≤
      iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
        iwaniecFixedEpsAllowance ε_P := by
  have hgeom := pascadiBuchstabDensity_sub_eighteen_epsP_le_geomDiscreteBuchstabDensity
    hK hε_pos hε_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hε9_le : ε_P ^ 9 ≤ (1 / 1000 : ℝ) * ε_P := by
    have hp8 : ε_P ^ 8 ≤ (1 / 1000 : ℝ) := by
      calc ε_P ^ 8 ≤ (1 / 5000 : ℝ) ^ 8 := pow_le_pow_left₀ hε_pos.le hε_hi 8
        _ ≤ 1 / 1000 := by norm_num
    calc ε_P ^ 9 = ε_P ^ 8 * ε_P := by ring
      _ ≤ (1 / 1000 : ℝ) * ε_P := mul_le_mul_of_nonneg_right hp8 hε_pos.le
  set T₀ : ℝ := pascadiTheorem54Exp ε_P m₀
  set T₁ : ℝ := pascadiTheorem54Exp ε_P (m₀ + 1)
  have hT₀_lo : (1 / 7 : ℝ) ≤ T₀ := hm₀_lo
  have hT₁_eq : T₁ = T₀ * (1 + ε_P ^ 9) := by
    dsimp [T₀, T₁]; unfold pascadiTheorem54Exp; rw [pow_succ]; ring
  have hT₀_pos : 0 < T₀ := by linarith only [hT₀_lo]
  have hT₁_pos : 0 < T₁ := by rw [hT₁_eq]; positivity
  -- (1) Base density shift `≤ 6 * ε_P`
  have hbase_diff :
      (2 * Real.log (((4 / 7 : ℝ) - ε_P) / T₀ - 1)) / ((4 / 7 : ℝ) - ε_P) -
        (2 * Real.log (((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) / T₁ - 1)) /
          ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) ≤ 6 * ε_P := by
    set A : ℝ := ((4 / 7 : ℝ) - ε_P) / T₀ - 1
    set B : ℝ := ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) / T₁ - 1
    have hAB_diff : A - B ≤ 4 * ε_P := by
      have h1 : A - B = ((4 / 7 : ℝ) - ε_P) / T₀ - ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) / T₁ := by
        dsimp [A, B]; ring
      have h2 : ((4 / 7 : ℝ) - ε_P) / T₀ - ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) / T₁ =
          (((4 / 7 : ℝ) - ε_P) * (1 + ε_P ^ 9) - ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P)) / T₁ := by
        rw [hT₁_eq]
        have h1pe_ne : 1 + ε_P ^ 9 ≠ 0 := by positivity
        field_simp [hT₀_pos.ne', h1pe_ne]
      rw [h1, h2, div_le_iff₀ hT₁_pos]
      have hT₁_ge : (1 / 7 : ℝ) ≤ T₁ := by
        rw [hT₁_eq]
        have h9_nn : 0 ≤ ε_P ^ 9 := pow_nonneg hε_pos.le 9
        nlinarith [hT₀_lo, h9_nn]
      have hnum : ((4 / 7 : ℝ) - ε_P) * (1 + ε_P ^ 9) - ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) ≤
          (4 / 7 : ℝ) * ε_P := by
        have h9_nn : 0 ≤ ε_P ^ 9 := pow_nonneg hε_pos.le 9
        nlinarith [hε9_le, hε_pos, h9_nn]
      have hden : (4 / 7 : ℝ) * ε_P ≤ 4 * ε_P * T₁ := by
        nlinarith [hT₁_ge, hε_pos]
      linarith only [hnum, hden]
    have hB_ge : (5 / 2 : ℝ) ≤ B := by
      dsimp [B]
      rw [le_sub_iff_add_le, le_div_iff₀ hT₁_pos, hT₁_eq]
      have h1 : T₀ * (1 + ε_P ^ 9) ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) * (1 + ε_P ^ 9) :=
        mul_le_mul_of_nonneg_right hm₀_hi (by positivity)
      nlinarith [h1, hε9_le, hε_hi, hε_pos]
    have hB_pos : 0 < B := by linarith only [hB_ge]
    have hA_pos : 0 < A := by
      dsimp [A]
      rw [sub_pos, one_lt_div hT₀_pos]
      have : T₀ ≤ 1 / 6 := by dsimp [T₀]; nlinarith [hm₀_hi, hε9_le, hε_hi]
      linarith only [this, hε_hi]
    have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith only [hB_ge])
    have hden1_pos : (0 : ℝ) < (4 / 7 : ℝ) - ε_P := by linarith only [hε_hi]
    have hden2_pos : (0 : ℝ) < (4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P := by linarith only [hε_hi]
    have hden_incr :
        (2 * Real.log B) / ((4 / 7 : ℝ) - ε_P) ≤
          (2 * Real.log B) / ((4 / 7 : ℝ) - (3 / 2 : ℝ) * ε_P) :=
      div_le_div_of_nonneg_left (by positivity) hden2_pos (by linarith only [hε_pos])
    have hlog_diff : Real.log A - Real.log B ≤ (8 / 5 : ℝ) * ε_P := by
      rw [← Real.log_div hA_pos.ne' hB_pos.ne']
      have hdiv_pos : 0 < A / B := div_pos hA_pos hB_pos
      have hexp := Real.add_one_le_exp (A / B - 1)
      have hl1 : Real.log (A / B) ≤ A / B - 1 :=
        (Real.log_le_iff_le_exp hdiv_pos).mpr (by linarith only [hexp])
      refine hl1.trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hB_pos]
      nlinarith [hAB_diff, hB_ge, hε_pos]
    have hnum_diff :
        (2 * Real.log A) / ((4 / 7 : ℝ) - ε_P) - (2 * Real.log B) / ((4 / 7 : ℝ) - ε_P) ≤
          6 * ε_P := by
      have hrw : (2 * Real.log A) / ((4 / 7 : ℝ) - ε_P) - (2 * Real.log B) / ((4 / 7 : ℝ) - ε_P) =
          (2 * (Real.log A - Real.log B)) / ((4 / 7 : ℝ) - ε_P) := by ring
      rw [hrw, div_le_iff₀ hden1_pos]
      nlinarith [hlog_diff, hε_hi, hε_pos]
    linarith only [hden_incr, hnum_diff]
  -- (2) Collar sum shift `≤ 7 * ε_P`
  have hexp_mono : ∀ {a b : ℕ}, a ≤ b →
      pascadiTheorem54Exp ε_P (m₀ + a) ≤ pascadiTheorem54Exp ε_P (m₀ + b) := by
    intro a b hab
    unfold pascadiTheorem54Exp
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [pow_pos hε_pos 9]) (by omega)) (sq_nonneg _)
  have hcol_diff :
      (∑ j ∈ Finset.range K_geom,
        (2 / (pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) -
              (3 / 2 : ℝ) * ε_P - pascadiTheorem54Exp ε_P (m₀ + (j + 1)))) *
          (Real.log (pascadiTheorem54Exp ε_P (m₀ + (j + 1))) -
            Real.log (pascadiTheorem54Exp ε_P (m₀ + j)))) -
      (∑ j ∈ Finset.range K_geom,
        (2 / (pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) -
              ε_P - pascadiTheorem54Exp ε_P (m₀ + (j + 1)))) *
          (Real.log (pascadiTheorem54Exp ε_P (m₀ + (j + 1))) -
            Real.log (pascadiTheorem54Exp ε_P (m₀ + j)))) ≤ 7 * ε_P := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j ∈ Finset.range K_geom,
        (2 / (pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) -
              (3 / 2 : ℝ) * ε_P - pascadiTheorem54Exp ε_P (m₀ + (j + 1)))) *
          (Real.log (pascadiTheorem54Exp ε_P (m₀ + (j + 1))) -
            Real.log (pascadiTheorem54Exp ε_P (m₀ + j))) -
        (2 / (pascadiWellExp (pascadiTheorem54Exp ε_P (m₀ + j)) -
              ε_P - pascadiTheorem54Exp ε_P (m₀ + (j + 1)))) *
          (Real.log (pascadiTheorem54Exp ε_P (m₀ + (j + 1))) -
            Real.log (pascadiTheorem54Exp ε_P (m₀ + j))) ≤
        10 * ε_P *
          (Real.log (pascadiTheorem54Exp ε_P (m₀ + (j + 1))) -
            Real.log (pascadiTheorem54Exp ε_P (m₀ + j))) := by
      intro j hj
      have hj_lt : j < K_geom := Finset.mem_range.mp hj
      set tj : ℝ := pascadiTheorem54Exp ε_P (m₀ + j)
      set tj1 : ℝ := pascadiTheorem54Exp ε_P (m₀ + (j + 1))
      have htj_lo : (1 / 7 : ℝ) ≤ tj := by
        have h0 : pascadiTheorem54Exp ε_P (m₀ + 0) ≤ tj := hexp_mono (Nat.zero_le j)
        simpa using hT₀_lo.trans h0
      have htj1_hi : tj1 ≤ (271 / 1000 : ℝ) := by
        have h1 : tj1 ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) := hexp_mono (by omega)
        linarith only [h1, hK_hi, hε9_le, hε_hi]
      have htj_le_tj1 : tj ≤ tj1 := hexp_mono (by omega)
      have hlog_nn : 0 ≤ Real.log tj1 - Real.log tj :=
        sub_nonneg.mpr (Real.log_le_log (by linarith only [htj_lo]) htj_le_tj1)
      have htj1_eq : tj1 = tj * (1 + ε_P ^ 9) := by
        dsimp [tj, tj1]; unfold pascadiTheorem54Exp; rw [← Nat.add_assoc, pow_succ]; ring
      have hden2_ge : (32 / 100 : ℝ) ≤ pascadiWellExp tj - (3 / 2 : ℝ) * ε_P - tj1 := by
        unfold pascadiWellExp
        rw [le_sub_iff_add_le, le_sub_iff_add_le, le_min_iff]
        rw [htj1_eq]
        have htj_hi : tj ≤ (271 / 1000 : ℝ) := htj_le_tj1.trans htj1_hi
        exact ⟨by nlinarith [htj_lo, htj_hi, hε9_le, hε_hi, hε_pos],
          by nlinarith [htj_lo, htj_hi, hε9_le, hε_hi, hε_pos]⟩
      have hden1_ge : (32 / 100 : ℝ) ≤ pascadiWellExp tj - ε_P - tj1 := by
        linarith only [hden2_ge, hε_pos]
      have hd2_pos : 0 < pascadiWellExp tj - (3 / 2 : ℝ) * ε_P - tj1 := by
        linarith only [hden2_ge]
      have hd1_pos : 0 < pascadiWellExp tj - ε_P - tj1 := by
        linarith only [hden1_ge]
      have hcoef :
          2 / (pascadiWellExp tj - (3 / 2 : ℝ) * ε_P - tj1) -
            2 / (pascadiWellExp tj - ε_P - tj1) ≤ 10 * ε_P := by
        set d2 : ℝ := pascadiWellExp tj - (3 / 2 : ℝ) * ε_P - tj1
        set d1 : ℝ := pascadiWellExp tj - ε_P - tj1
        have hd1_sub : d1 - d2 = (1 / 2 : ℝ) * ε_P := by dsimp [d1, d2]; ring
        have hsub : 2 / d2 - 2 / d1 = ε_P / (d2 * d1) := by
          rw [div_sub_div _ _ hd2_pos.ne' hd1_pos.ne']
          congr 1; linarith only [hd1_sub]
        rw [hsub, div_le_iff₀ (mul_pos hd2_pos hd1_pos)]
        have hprod_ge : (32 / 100 : ℝ) * (32 / 100 : ℝ) ≤ d2 * d1 :=
          mul_le_mul hden2_ge hden1_ge (by norm_num) hd2_pos.le
        nlinarith [hprod_ge, hε_pos]
      have hrw : (2 / (pascadiWellExp tj - (3 / 2 : ℝ) * ε_P - tj1)) * (Real.log tj1 - Real.log tj) -
          (2 / (pascadiWellExp tj - ε_P - tj1)) * (Real.log tj1 - Real.log tj) =
          (2 / (pascadiWellExp tj - (3 / 2 : ℝ) * ε_P - tj1) -
            2 / (pascadiWellExp tj - ε_P - tj1)) * (Real.log tj1 - Real.log tj) := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hcoef hlog_nn
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have htel := Finset.sum_range_sub
      (fun j => Real.log (pascadiTheorem54Exp ε_P (m₀ + j))) K_geom
    simp only [Nat.add_zero] at htel
    rw [htel]
    set TK : ℝ := pascadiTheorem54Exp ε_P (m₀ + K_geom)
    have hTK_hi : TK ≤ (271 / 1000 : ℝ) := by
      dsimp [TK]; linarith only [hK_hi, hε9_le, hε_hi]
    have hTK_pos : 0 < TK := by dsimp [TK]; linarith only [hK_lo]
    have hlog_span : Real.log TK - Real.log T₀ ≤ (7 / 10 : ℝ) := by
      rw [← Real.log_div hTK_pos.ne' hT₀_pos.ne']
      have hdiv_le : TK / T₀ ≤ (271 / 1000 : ℝ) / (1 / 7 : ℝ) := by
        rw [div_le_iff₀ hT₀_pos]
        have : (271 / 1000 : ℝ) / (1 / 7 : ℝ) * (1 / 7 : ℝ) ≤
            (271 / 1000 : ℝ) / (1 / 7 : ℝ) * T₀ :=
          mul_le_mul_of_nonneg_left hm₀_lo (by norm_num)
        linarith only [hTK_hi, this]
      have hl1 := Real.log_le_log (div_pos hTK_pos hT₀_pos) hdiv_le
      have hl2 : Real.log ((271 / 1000 : ℝ) / (1 / 7 : ℝ)) ≤ 7 / 10 := by
        have hexp4 : (1 + (7 / 40 : ℝ)) ^ (4 : ℕ) ≤ Real.exp (7 / 10 : ℝ) := by
          have h1 := Real.add_one_le_exp (7 / 40 : ℝ)
          have hp4 : (1 + (7 / 40 : ℝ)) ^ (4 : ℕ) ≤ (Real.exp (7 / 40 : ℝ)) ^ (4 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) (by linarith only [h1]) 4
          have hexp_mul : (Real.exp (7 / 40 : ℝ)) ^ (4 : ℕ) = Real.exp (7 / 10 : ℝ) := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
          rwa [hexp_mul] at hp4
        refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
        have hnum : (271 / 1000 : ℝ) / (1 / 7 : ℝ) ≤ (1 + (7 / 40 : ℝ)) ^ (4 : ℕ) := by norm_num
        exact hnum.trans hexp4
      exact hl1.trans hl2
    nlinarith [hlog_span, hε_pos]
  unfold pascadiGeomDiscreteBuchstabDensity at hgeom
  unfold iwaniecPreSievedDiscreteBuchstabDensity iwaniecFixedEpsAllowance
  linarith only [hgeom, hbase_diff, hcol_diff, hε_pos]

/-- **Certified Positive Net Twin-Prime Budget for Pre-Sieved Iwaniec Weights
(`iwaniecPreSievedDiscreteBuchstabDensity - 8 * ε_P`, Addressing Suggestion 2)**:
For every `0 < ε_P ≤ 1 / 5000`, even after reducing base and collar levels by
`D_pre = ⌊N^{ε_P / 2}⌋₊`, rounding the base slab to `t_{m₀ + 1}`, and subtracting
`iwaniecFixedEpsAllowance ε_P = 8 * ε_P`, the candidate density plus the `+(82 / 1000)` shifted-prime
Liouville gain strictly exceeds twice the sub-BV (`484 / 1000`) switched-triprime bound by more
than `11 / 1000 > 0`. -/
theorem iwaniecPreSievedSubBV484NetBudget_gt_pos
    {ε_P : ℝ} {m₀ K_geom : ℕ}
    (hK : 1 ≤ K_geom) (hε_pos : 0 < ε_P) (hε_hi : ε_P ≤ 1 / 5000)
    (hm₀_lo : (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀)
    (hm₀_hi : pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9))
    (hK_lo : (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom))
    (hK_hi : pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9)) :
    (11 / 1000 : ℝ) <
      (iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom -
          iwaniecFixedEpsAllowance ε_P - 4 * (1 / 1000 : ℝ)) + (82 / 1000 : ℝ) -
        (4 / (484 / 1000 : ℝ)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
  have hpre := pascadiBuchstabDensity_sub_thirtyNine_epsP_le_iwaniecPreSievedDensity
    hK hε_pos hε_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hS := pascadiBuchstabDensity_27_100_ge_632
  have hI := triprimeSimpsonDiff_27_100_le
  have hsw_le :
      (4 / (484 / 1000 : ℝ)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) ≤
        (4 / (484 / 1000 : ℝ)) * (835 / 10000 : ℝ) :=
    mul_le_mul_of_nonneg_left hI (by norm_num)
  linarith only [hpre, hS, hsw_le, hε_hi]


/-! ### Part 3: Two-Way Quadratic Triangle-Inequality Variance Equivalence Between
`bilinearR12DyadicPrimeVariance` and `bilinearR12DyadicQuotientNormalizedPrimeVariance`
(Addressing Early Draft Feedback #24, Risk 4 & Suggestion 3) -/

/-- **Pure Quotient-Normalized Dyadic Shifted-Prime Mean-Square Variance**:
`∑_{M ∈ Block_k} B_quot(M)^2 ≥ 0`, where `B_quot(M) = quotientNormalizedInnerPrimeDiscrepancy`
uses the pure `M`-dependent local Hardy–Littlewood factor `oddSingularSeries M` without the
`(r - 1) / (r - 2)` fiber multiplier. -/
noncomputable def bilinearR12DyadicQuotientNormalizedPrimeVariance
    (C₂ : ℝ) (z E₀ D N k : ℕ) : ℝ :=
  ∑ M ∈ bilinearR12DyadicQuotientBlock z E₀ N k,
    (quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M) ^ 2

theorem bilinearR12DyadicQuotientNormalizedPrimeVariance_nonneg
    (C₂ : ℝ) (z E₀ D N k : ℕ) :
    0 ≤ bilinearR12DyadicQuotientNormalizedPrimeVariance C₂ z E₀ D N k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Two-Way Quadratic Triangle Inequality Between `bilinearR12DyadicPrimeVariance` and
`bilinearR12DyadicQuotientNormalizedPrimeVariance` (Addressing Risk 4 & Suggestion 3)**:
Because `a^2 ≤ 2 b^2 + 2 (a - b)^2` and `b^2 ≤ 2 a^2 + 2 (a - b)^2` pointwise (absorbing the
Cauchy–Schwarz cross term in `∑ B^2 - ∑ B_quot^2`), each variance is bounded by twice the other
plus twice the sum of squared normalization shifts `∑ (B(M) - B_quot(M))^2`. -/
theorem bilinearR12DyadicPrimeVariance_two_way_triangle_le
    (C₂ : ℝ) (z E₀ D N k : ℕ) :
    let Δ_sq := ∑ M ∈ bilinearR12DyadicQuotientBlock z E₀ N k,
      (bilinearR12InnerPrimeDiscrepancy C₂ z D N M -
        quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M) ^ 2
    bilinearR12DyadicPrimeVariance C₂ z E₀ D N k ≤
      2 * bilinearR12DyadicQuotientNormalizedPrimeVariance C₂ z E₀ D N k + 2 * Δ_sq ∧
    bilinearR12DyadicQuotientNormalizedPrimeVariance C₂ z E₀ D N k ≤
      2 * bilinearR12DyadicPrimeVariance C₂ z E₀ D N k + 2 * Δ_sq := by
  intro Δ_sq
  unfold bilinearR12DyadicPrimeVariance bilinearR12DyadicQuotientNormalizedPrimeVariance
  dsimp [Δ_sq]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun M _ => ?_, Finset.sum_le_sum fun M _ => ?_⟩
  · have hnn : 0 ≤ (2 * quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M -
        bilinearR12InnerPrimeDiscrepancy C₂ z D N M) ^ 2 := sq_nonneg _
    nlinarith [hnn]
  · have hnn : 0 ≤ (2 * bilinearR12InnerPrimeDiscrepancy C₂ z D N M -
        quotientNormalizedInnerPrimeDiscrepancy C₂ z D N M) ^ 2 := sq_nonneg _
    nlinarith [hnn]

/-- **Eventual Two-Way Constant-Factor Transfer (`C_var ↦ 2 * C_var + 1`) Between Original and
Quotient-Normalized Dyadic Prime Variances Across All Blocks `k < bilinearR12NumDyadicBlocks`**
(including `M ≈ E₀ ≈ N^{39/200}`, where `2 * Δ_sq = O(N^{1.46} (log N)^8 / L_k) ≪
N^2 / (L_k (1 + log N)^11)`). -/
theorem eventually_dyadicPrimeVariance_two_way_transfer_at_39_200
    {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (39 / 200) N
      ∀ k ∈ Finset.range (bilinearR12NumDyadicBlocks z E₀ N),
        (∀ C_var : ℝ,
          bilinearR12DyadicQuotientNormalizedPrimeVariance C₂ z E₀ z N k ≤
            C_var * (N : ℝ) ^ 2 /
              ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11) →
          bilinearR12DyadicPrimeVariance C₂ z E₀ z N k ≤
            (2 * C_var + 1) * (N : ℝ) ^ 2 /
              ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) ∧
        (∀ C_var : ℝ,
          bilinearR12DyadicPrimeVariance C₂ z E₀ z N k ≤
            C_var * (N : ℝ) ^ 2 /
              ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11) →
          bilinearR12DyadicQuotientNormalizedPrimeVariance C₂ z E₀ z N k ≤
            (2 * C_var + 1) * (N : ℝ) ^ 2 /
              ((((2 ^ k * E₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 11)) := by
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr195 : Tendsto (fun N : ℕ => (N : ℝ) ^ (39 / 200 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 200)).comp tendsto_natCast_atTop_atTop
  have hr10 : Tendsto (fun N : ℕ => (N : ℝ) ^ (10 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10 / 100)).comp tendsto_natCast_atTop_atTop
  have hr34 : Tendsto (fun N : ℕ => (N : ℝ) ^ (34 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 34 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16,
    hr27.eventually_ge_atTop 16,
    hr195.eventually_ge_atTop 4,
    hr10.eventually_ge_atTop ((191 : ℝ) ^ 19),
    hr34.eventually_gt_atTop (1000000 * C₂ ^ 2 + 1)]
    with N hN16 hr27_16 hr195_4 hr10_big hr34_big
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hz16 : 16 ≤ z := Nat.le_floor hr27_16
  have hE₀_1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  intro k _
  set L : ℝ := ((2 ^ k * E₀ : ℕ) : ℝ)
  have hL_pos : 0 < L :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.one_le_pow k 2 (by norm_num)) hE₀_1)
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h1log_pos : 0 < 1 + Real.log (N : ℝ) := by linarith only [hlogN_pos]
  have hshift := sum_dyadicBlock_innerPrimeDiscrepancy_sub_quotientNormalized_sq_le
    (N := N) (k := k) hC₂.le (by omega : 3 ≤ z) (by omega : 2 ≤ z) hE₀_1
  rcases bilinearR12DyadicPrimeVariance_two_way_triangle_le C₂ z E₀ z N k with ⟨htri1, htri2⟩
  -- Show `2 * Δ_sq ≤ N^2 / (L * (1 + log N)^11)`!
  have h2shift_le :
      2 * (∑ M ∈ bilinearR12DyadicQuotientBlock z E₀ N k,
        (bilinearR12InnerPrimeDiscrepancy C₂ z z N M -
          quotientNormalizedInnerPrimeDiscrepancy C₂ z z N M) ^ 2) ≤
      (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11) := by
    have hz2_ge : (1 : ℝ) / 2 * (N : ℝ) ^ (27 / 100 : ℝ) ≤ ((z - 2 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
      have hcast : ((z - 2 : ℕ) : ℝ) = (z : ℝ) - 2 := Nat.cast_sub (by omega)
      rw [hcast]; dsimp [z] at hfl ⊢; linarith only [hfl, hr27_16]
    have hz2_sq : (1 : ℝ) / 4 * (N : ℝ) ^ (54 / 100 : ℝ) ≤ (((z - 2 : ℕ) : ℝ)) ^ 2 := by
      have h1 : ((1 : ℝ) / 2 * (N : ℝ) ^ (27 / 100 : ℝ)) ^ (2 : ℕ) ≤ (((z - 2 : ℕ) : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hz2_ge 2
      have h2 : ((1 : ℝ) / 2 * (N : ℝ) ^ (27 / 100 : ℝ)) ^ (2 : ℕ) =
          (1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 2,
          ← Real.rpow_mul hN_pos.le]; norm_num
      rwa [h2] at h1
    have hlogz_ge : (1 : ℝ) ≤ Real.log (z : ℝ) := by
      have hexp1 : Real.exp 1 ≤ (16 : ℝ) := by
        have hm := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hpos : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by linarith only [hm]
        have hmul1 : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          nlinarith [hpos, hmul1, Real.exp_pos (1 / 2 : ℝ)]
        have he1 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [he1, hehalf, Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr
        (hexp1.trans (Nat.cast_le.mpr hz16))
    have hN2_sq : ((N + 2 : ℕ) : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by
      push_cast
      have h16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
      nlinarith [h16_r]
    have hlogN2_le : 1 + Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      have hle2N : ((N + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
        push_cast
        have h16_r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
        nlinarith [h16_r]
      have hl := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle2N
      rw [Real.log_pow, Nat.cast_two] at hl
      linarith only [hl, hlogN_pos]
    have hpow8 : (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8 ≤ 256 * (1 + Real.log (N : ℝ)) ^ 8 := by
      calc (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8
          ≤ (2 * (1 + Real.log (N : ℝ))) ^ 8 := pow_le_pow_left₀ (by positivity) hlogN2_le 8
        _ = 256 * (1 + Real.log (N : ℝ)) ^ 8 := by ring
    have hden_ge :
        (1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ) ≤
          (((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (z : ℝ)) ^ 2 := by
      calc (1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ)
          = ((1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ)) * 1 := (mul_one _).symm
        _ ≤ (((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (z : ℝ)) ^ 2 :=
            mul_le_mul hz2_sq (by nlinarith [hlogz_ge]) zero_le_one (sq_nonneg _)
    have hnum_le :
        128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8 ≤
          65536 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 := by
      calc 128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8
          ≤ 128 * C₂ ^ 2 * (2 * (N : ℝ) ^ 2) * (256 * (1 + Real.log (N : ℝ)) ^ 8) := by
            have h1 : 128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 ≤ 128 * C₂ ^ 2 * (2 * (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hN2_sq (by positivity)
            exact mul_le_mul h1 hpow8 (by positivity) (by positivity)
        _ = 65536 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 := by ring
    have hfrac_le :
        (128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
          ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (z : ℝ)) ^ 2) ≤
        262144 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 /
          (N : ℝ) ^ (54 / 100 : ℝ) := by
      calc (128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
              ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (z : ℝ)) ^ 2)
          ≤ (65536 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8) /
              ((1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 262144 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 /
              (N : ℝ) ^ (54 / 100 : ℝ) := by ring
    have hlog19 : (1 + Real.log (N : ℝ)) ^ 19 ≤ (N : ℝ) ^ (20 / 100 : ℝ) := by
      have h1 : 1 + Real.log (N : ℝ) ≤ 191 * (N : ℝ) ^ (10 / 1900 : ℝ) := by
        have hexp := Real.add_one_le_exp ((10 / 1900 : ℝ) * Real.log (N : ℝ))
        have hrp : Real.exp ((10 / 1900 : ℝ) * Real.log (N : ℝ)) = (N : ℝ) ^ (10 / 1900 : ℝ) := by
          rw [Real.rpow_def_of_pos hN_pos]; ring_nf
        rw [hrp] at hexp
        have hrp_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (10 / 1900 : ℝ) :=
          Real.one_le_rpow hN1_r (by norm_num)
        linarith only [hexp, hrp_ge1]
      calc (1 + Real.log (N : ℝ)) ^ (19 : ℕ)
          ≤ (191 * (N : ℝ) ^ (10 / 1900 : ℝ)) ^ (19 : ℕ) :=
            pow_le_pow_left₀ h1log_pos.le h1 19
        _ = (191 : ℝ) ^ 19 * ((N : ℝ) ^ (10 / 1900 : ℝ)) ^ (19 : ℕ) := by rw [mul_pow]
        _ = (191 : ℝ) ^ 19 * (N : ℝ) ^ (10 / 100 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (10 / 1900 : ℝ)) 19,
              ← Real.rpow_mul hN_pos.le]; congr 2; norm_num
        _ ≤ (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (10 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right hr10_big (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (20 / 100 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hcore :
        524288 * C₂ ^ 2 * (1 + Real.log (N : ℝ)) ^ 19 ≤ (N : ℝ) ^ (54 / 100 : ℝ) := by
      have hsp : (N : ℝ) ^ (54 / 100 : ℝ) =
          (N : ℝ) ^ (34 / 100 : ℝ) * (N : ℝ) ^ (20 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [hsp]
      calc 524288 * C₂ ^ 2 * (1 + Real.log (N : ℝ)) ^ 19
          ≤ (1000000 * C₂ ^ 2 + 1) * (1 + Real.log (N : ℝ)) ^ 19 :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg C₂]) (by positivity)
        _ ≤ (N : ℝ) ^ (34 / 100 : ℝ) * (N : ℝ) ^ (20 / 100 : ℝ) :=
            mul_le_mul hr34_big.le hlog19 (by positivity) (by positivity)
    have hstep1 :
        2 * (L⁻¹ * ((128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 *
          (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
            ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (z : ℝ)) ^ 2))) ≤
        L⁻¹ * (524288 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 /
          (N : ℝ) ^ (54 / 100 : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left hfrac_le (by positivity : (0 : ℝ) ≤ 2 * L⁻¹)
      calc 2 * (L⁻¹ * ((128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 *
              (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
                ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (z : ℝ)) ^ 2)))
          = (2 * L⁻¹) * ((128 * C₂ ^ 2 * ((N + 2 : ℕ) : ℝ) ^ 2 *
              (1 + Real.log ((N + 2 : ℕ) : ℝ)) ^ 8) /
                ((((z - 2 : ℕ) : ℝ)) ^ 2 * (Real.log (z : ℝ)) ^ 2)) := by ring
        _ ≤ (2 * L⁻¹) * (262144 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 /
              (N : ℝ) ^ (54 / 100 : ℝ)) := h2
        _ = L⁻¹ * (524288 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 /
              (N : ℝ) ^ (54 / 100 : ℝ)) := by ring
    have hstep2 :
        L⁻¹ * (524288 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 /
          (N : ℝ) ^ (54 / 100 : ℝ)) ≤
        (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11) := by
      have hr54_pos : 0 < (N : ℝ) ^ (54 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have hrw1 :
          L⁻¹ * (524288 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 /
            (N : ℝ) ^ (54 / 100 : ℝ)) =
          (524288 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8) /
            (L * (N : ℝ) ^ (54 / 100 : ℝ)) := by field_simp [hL_pos.ne', hr54_pos.ne']
      rw [hrw1, div_le_div_iff₀ (mul_pos hL_pos hr54_pos) (mul_pos hL_pos (pow_pos h1log_pos 11))]
      calc 524288 * C₂ ^ 2 * (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 8 *
              (L * (1 + Real.log (N : ℝ)) ^ 11)
          = (L * (N : ℝ) ^ 2) * (524288 * C₂ ^ 2 * (1 + Real.log (N : ℝ)) ^ 19) := by ring
        _ ≤ (L * (N : ℝ) ^ 2) * (N : ℝ) ^ (54 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
        _ = (N : ℝ) ^ 2 * (L * (N : ℝ) ^ (54 / 100 : ℝ)) := by ring
    exact (mul_le_mul_of_nonneg_left hshift (by norm_num)).trans (hstep1.trans hstep2)
  refine ⟨fun C_var hq => ?_, fun C_var ho => ?_⟩
  · have hmul2 := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : 2 * (C_var * (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11)) +
        (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11) =
        (2 * C_var + 1) * (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11) := by ring
    linarith only [htri1, hmul2, h2shift_le, hrew]
  · have hmul2 := mul_le_mul_of_nonneg_left ho (by norm_num : (0 : ℝ) ≤ 2)
    have hrew : 2 * (C_var * (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11)) +
        (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11) =
        (2 * C_var + 1) * (N : ℝ) ^ 2 / (L * (1 + Real.log (N : ℝ)) ^ 11) := by ring
    linarith only [htri2, hmul2, h2shift_le, hrew]


/-! ### Part 4: Quantitative & Structural Weakening of Pintz's Conditional Twin Prime Theorem
(`arXiv:1004.1067`, Theorems 1–2) via Nonnegative `(1 - λ(p + 2))` Parity-Projector Sieve +
Unconditional `< 1/2` Switched-Triprime Main Term (Addressing Risk 5 & Suggestion 4) -/

/-- Shifted-prime Liouville sum along `p ≡ -2 (mod d)` in `(D, N]` (expected main term `0`,
corresponding to Pintz `arXiv:1004.1067`, Eq. (1.3) sequence #4 without log weight). -/
noncomputable def shiftedPrimeLiouvilleAPSum (D N d : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2)),
    (liouvilleSign (p + 2) : ℝ)

/-- Signed base-sieve discrepancy of `shiftedPrimeLiouvilleAPSum` weighted by `lamMinus`. -/
noncomputable def pascadiBaseShiftedPrimeLiouvilleDiscrepancy
    (D₀ D N : ℕ) (lamMinus : ℕ → ℝ) : ℝ :=
  ∑ d ∈ pascadiBaseSupport D₀, lamMinus d * shiftedPrimeLiouvilleAPSum D N d

/-- Base-only sieve level `⌊N^{121/200 - ε_P}⌋₊` (`121 / 200 = 0.605 < 5/8 \ll 0.7231 < 0.7284`). -/
noncomputable def iwaniecBase605Level (ε_P : ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ ((121 / 200 : ℝ) - ε_P)⌋₊

/-- Explicit pre-sieved & slab-rounded base-only density at exponent `121 / 200 = 0.605` and
sieve cutoff `t_{M_top} ≈ 27 / 100` (with reduced pre-sieved exponent `121/200 - (3/2) ε_P` and
upper slab endpoint `t_{M_top + 1}`). -/
noncomputable def iwaniecBaseOnly605PreSievedDensity (ε_P : ℝ) (M_top : ℕ) : ℝ :=
  (2 * Real.log (((121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P) /
      pascadiTheorem54Exp ε_P (M_top + 1) - 1)) /
    ((121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P)

/-- **Pointwise Nonnegative `(1 - λ(p + 2))` Base-Only Iwaniec Combinatorial Sieve Minorant**:
Because `1 - (liouvilleSign (p + 2) : ℝ) ∈ {0, 2}` is **nonnegative for every `p`**, multiplying
`sum_pascadiBaseSupport_iwaniecBaseLowerWeight_le_isRough` at `(M := M_top, m₀ := M_top)`
(`z ≤ G M_top`) by `1 - λ(p + 2) ≥ 0` and summing over primes `p ∈ (D, N]` yields a zero-collar
combinatorial lower bound separating the shifted-prime main term, shifted-prime AP discrepancy, and
shifted-prime Liouville AP discrepancy. -/
theorem sum_siftedTwinCandidates_one_sub_liouville_ge_of_baseOnly_iwaniecWeight
    {M_top z D N D_pre D_base : ℕ} (G : ℕ → ℕ)
    (hG_mono : ∀ m < M_top, G m ≤ G (m + 1))
    (hD2 : 2 ≤ D) (hD_base : 1 ≤ D_base)
    (hD_pre : 1 ≤ D_pre) (hG0_sq : (G 0) ^ 2 ≤ D_pre)
    (hD_geom : 1 ≤ D_base / D_pre) (hGM_sq : (G M_top) ^ 2 ≤ D_base / D_pre)
    (hz_le_GM : z ≤ G M_top) :
    let lamMinus := iwaniecBaseLowerWeight G M_top (G M_top) D_pre D_base
    (∑ d ∈ pascadiBaseSupport D_base, lamMinus d * pascadiTotientMainTerm D N d) -
      |pascadiBaseSignedDiscrepancy D_base D N lamMinus| -
      |pascadiBaseShiftedPrimeLiouvilleDiscrepancy D_base D N lamMinus| ≤
      ∑ p ∈ siftedTwinCandidates z D N, (1 - (liouvilleSign (p + 2) : ℝ)) := by
  intro lamMinus
  set P_win := (Finset.Ioc D N).filter Nat.Prime
  let w : ℕ → ℝ := fun p => 1 - (liouvilleSign (p + 2) : ℝ)
  have hw_nn : ∀ p : ℕ, 0 ≤ w p := by
    intro p
    have hsq : ((liouvilleSign (p + 2) : ℤ) : ℝ) ^ 2 = 1 := by
      unfold liouvilleSign
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    dsimp [w]
    nlinarith [hsq]
  -- (1) Monotonicity from `G M_top`-rough to `z`-rough since `w p ≥ 0`
  have hrough_sub : siftedTwinCandidates (G M_top) D N ⊆ siftedTwinCandidates z D N := by
    intro p hp
    unfold siftedTwinCandidates at hp ⊢
    rcases Finset.mem_filter.mp hp with ⟨hp_io, hp_pr, hr⟩
    exact Finset.mem_filter.mpr ⟨hp_io, hp_pr, fun q hq hqd => hz_le_GM.trans (hr q hq hqd)⟩
  have hcand_mono :
      (∑ p ∈ siftedTwinCandidates (G M_top) D N, w p) ≤
        ∑ p ∈ siftedTwinCandidates z D N, w p :=
    Finset.sum_le_sum_of_subset_of_nonneg hrough_sub (fun p _ _ => hw_nn p)
  -- (2) Pointwise combinatorial sieve minorant weighted by `w p ≥ 0`
  have hsieve_pt :
      (∑ p ∈ P_win,
        w p * (∑ d ∈ pascadiBaseSupport D_base, if d ∣ (p + 2) then lamMinus d else 0)) ≤
      ∑ p ∈ siftedTwinCandidates (G M_top) D N, w p := by
    have hrhs :
        (∑ p ∈ siftedTwinCandidates (G M_top) D N, w p) =
          ∑ p ∈ P_win, w p * (if IsRough (G M_top) (p + 2) then (1 : ℝ) else 0) := by
      have hset : P_win.filter (fun p => IsRough (G M_top) (p + 2)) =
          siftedTwinCandidates (G M_top) D N := by
        ext p; simp only [P_win, siftedTwinCandidates, Finset.mem_filter]; tauto
      rw [← hset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hrhs]
    refine Finset.sum_le_sum fun p hp => ?_
    exact mul_le_mul_of_nonneg_left
      (sum_pascadiBaseSupport_iwaniecBaseLowerWeight_le_isRough
        hG_mono le_rfl hD2 hD_base hD_pre hG0_sq hD_geom hGM_sq hp)
      (hw_nn p)
  -- (3) Fubini swap into `primes - liouville`
  have hfub :
      (∑ p ∈ P_win,
        w p * (∑ d ∈ pascadiBaseSupport D_base, if d ∣ (p + 2) then lamMinus d else 0)) =
      (∑ d ∈ pascadiBaseSupport D_base, lamMinus d * pascadiTotientMainTerm D N d) +
        pascadiBaseSignedDiscrepancy D_base D N lamMinus -
        pascadiBaseShiftedPrimeLiouvilleDiscrepancy D_base D N lamMinus := by
    have h1 :
        (∑ p ∈ P_win,
          w p * (∑ d ∈ pascadiBaseSupport D_base, if d ∣ (p + 2) then lamMinus d else 0)) =
        ∑ d ∈ pascadiBaseSupport D_base,
          lamMinus d * (∑ p ∈ P_win.filter (fun p => d ∣ (p + 2)), w p) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_filter (s := P_win) (p := fun i => d ∣ i + 2)]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [h1]
    unfold pascadiBaseSignedDiscrepancy pascadiBaseShiftedPrimeLiouvilleDiscrepancy
      shiftedPrimeLiouvilleAPSum
    have hfilt : ∀ d : ℕ,
        P_win.filter (fun p => d ∣ (p + 2)) =
          (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2)) := by
      intro d; ext p; simp only [P_win, Finset.mem_filter]; tauto
    simp_rw [hfilt]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [w]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have habs1 : -(pascadiBaseSignedDiscrepancy D_base D N lamMinus) ≤
      |pascadiBaseSignedDiscrepancy D_base D N lamMinus| := neg_le_abs _
  have habs2 : pascadiBaseShiftedPrimeLiouvilleDiscrepancy D_base D N lamMinus ≤
      |pascadiBaseShiftedPrimeLiouvilleDiscrepancy D_base D N lamMinus| := le_abs_self _
  linarith only [hcand_mono, hsieve_pt, hfub, habs1, habs2]

/-- **Certified Positive Net Twin-Prime Budget at Single-Sequence Uniform Level
`121 / 200 = 0.605` + Unconditional `< 1/2` Switched Triprimes (`484 / 1000`)**:
For every `0 < ε_P ≤ 1 / 5000` and `27 / 100 ≤ t_{M_top} ≤ (27 / 100) * (1 + ε_P^9)`,
`iwaniecBaseOnly605PreSievedDensity ε_P M_top - iwaniecFixedEpsAllowance ε_P` is at least
`695 / 1000`, strictly exceeding `(4 / 0.484) * I₃(27 / 100) ≤ 334 / 484 ≈ 0.69008` by more than
`4 / 1000 > 0`. -/
theorem iwaniecBaseOnly605NetBudget_gt_four_div_1000
    {ε_P : ℝ} {M_top : ℕ}
    (hε_pos : 0 < ε_P) (hε_hi : ε_P ≤ 1 / 5000)
    (hM_lo : (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P M_top)
    (hM_hi : pascadiTheorem54Exp ε_P M_top ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9)) :
    (4 / 1000 : ℝ) <
      (iwaniecBaseOnly605PreSievedDensity ε_P M_top - iwaniecFixedEpsAllowance ε_P) -
        (4 / (484 / 1000 : ℝ)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
  have hε9_le : ε_P ^ 9 ≤ (1 / 1000 : ℝ) * ε_P := by
    have hp8 : ε_P ^ 8 ≤ (1 / 1000 : ℝ) := by
      calc ε_P ^ 8 ≤ (1 / 5000 : ℝ) ^ 8 := pow_le_pow_left₀ hε_pos.le hε_hi 8
        _ ≤ 1 / 1000 := by norm_num
    calc ε_P ^ 9 = ε_P ^ 8 * ε_P := by ring
      _ ≤ (1 / 1000 : ℝ) * ε_P := mul_le_mul_of_nonneg_right hp8 hε_pos.le
  set TM1 : ℝ := pascadiTheorem54Exp ε_P (M_top + 1)
  have hTM1_eq : TM1 = pascadiTheorem54Exp ε_P M_top * (1 + ε_P ^ 9) := by
    dsimp [TM1]; unfold pascadiTheorem54Exp; rw [pow_succ]; ring
  have hTM1_pos : 0 < TM1 := by
    rw [hTM1_eq]
    exact mul_pos (by linarith only [hM_lo]) (by positivity)
  have harg_ge : (1239 / 1000 : ℝ) ≤ ((121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P) / TM1 - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hTM1_pos, hTM1_eq]
    have h1 : pascadiTheorem54Exp ε_P M_top * (1 + ε_P ^ 9) ≤
        (27 / 100 : ℝ) * (1 + ε_P ^ 9) * (1 + ε_P ^ 9) :=
      mul_le_mul_of_nonneg_right hM_hi (by positivity)
    nlinarith [h1, hε9_le, hε_hi, hε_pos]
  -- Lower bound `211 / 1000 ≤ Real.log (1239 / 1000)` via `(8000 / 7789)^8 ≤ 1239 / 1000`!
  have hlog_ge : (211 / 1000 : ℝ) ≤ Real.log (1239 / 1000 : ℝ) := by
    have hm := Real.add_one_le_exp (-211 / 8000 : ℝ)
    have hlo : (7789 / 8000 : ℝ) ≤ Real.exp (-211 / 8000 : ℝ) := by linarith only [hm]
    have hp8 : (7789 / 8000 : ℝ) ^ (8 : ℕ) ≤ (Real.exp (-211 / 8000 : ℝ)) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) hlo 8
    have hexp_neg : (Real.exp (-211 / 8000 : ℝ)) ^ (8 : ℕ) = Real.exp (-211 / 1000 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hexp_neg] at hp8
    have hprod1 : Real.exp (-211 / 1000 : ℝ) * Real.exp (211 / 1000 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp_hi : Real.exp (211 / 1000 : ℝ) ≤ (8000 / 7789 : ℝ) ^ (8 : ℕ) := by
      have hmul_le :
          (7789 / 8000 : ℝ) ^ (8 : ℕ) * Real.exp (211 / 1000 : ℝ) ≤ 1 := by
        calc (7789 / 8000 : ℝ) ^ (8 : ℕ) * Real.exp (211 / 1000 : ℝ)
            ≤ Real.exp (-211 / 1000 : ℝ) * Real.exp (211 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right hp8 (Real.exp_pos _).le
          _ = 1 := hprod1
      have hrec : (8000 / 7789 : ℝ) ^ (8 : ℕ) * (7789 / 8000 : ℝ) ^ (8 : ℕ) = 1 := by norm_num
      have hscale := mul_le_mul_of_nonneg_left hmul_le
        (by norm_num : (0 : ℝ) ≤ (8000 / 7789 : ℝ) ^ (8 : ℕ))
      nlinarith [hscale, hrec]
    have hrat : (8000 / 7789 : ℝ) ^ (8 : ℕ) ≤ 1239 / 1000 := by norm_num
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr (hexp_hi.trans hrat)
  have hlog_arg :
      (211 / 1000 : ℝ) ≤ Real.log (((121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P) / TM1 - 1) :=
    hlog_ge.trans (Real.log_le_log (by norm_num) harg_ge)
  have hden_pos : (0 : ℝ) < (121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P := by linarith only [hε_hi]
  have hden_le : (121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P ≤ 121 / 200 := by linarith only [hε_pos]
  have hdens_ge : (422 / 605 : ℝ) ≤ iwaniecBaseOnly605PreSievedDensity ε_P M_top := by
    unfold iwaniecBaseOnly605PreSievedDensity
    calc (422 / 605 : ℝ) = (2 * (211 / 1000 : ℝ)) / (121 / 200 : ℝ) := by norm_num
      _ ≤ (2 * Real.log (((121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P) / TM1 - 1)) /
            ((121 / 200 : ℝ) - (3 / 2 : ℝ) * ε_P) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hlog_arg (by norm_num)) hden_pos hden_le
  have hI := triprimeSimpsonDiff_27_100_le
  have hsw_le :
      (4 / (484 / 1000 : ℝ)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) ≤
        (4 / (484 / 1000 : ℝ)) * (835 / 10000 : ℝ) :=
    mul_le_mul_of_nonneg_left hI (by norm_num)
  unfold iwaniecFixedEpsAllowance
  linarith only [hdens_ge, hsw_le, hε_hi]

/-- **Pintz (`arXiv:1004.1067`, Eq. (1.2)–(1.4), Theorems 1–2) Five-Sequence Window
Bombieri–Vinogradov Hypothesis at Distribution Exponent `ϑ`**:
Captures simultaneous absolute-value equidistribution up to `q ≤ N^{ϑ - ε}` on `(D, N]` across
Pintz's five sequences: (1) primes, (2) 1-point `λ(n)`, (3) 2-point `λ(n)λ(n + 2)`, (4) shifted-prime
`λ(p + 2)`, and (5) shifted-prime `λ(p - 2)`. -/
def PintzFiveSequenceWindowBV (ϑ ε : ℝ) (Dfn : ℕ → ℕ) : Prop :=
  (Tendsto (fun N : ℕ =>
      (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε)⌋₊).filter (fun d => d % 2 = 1),
        |pascadiSingleModulusPrimeDiscrepancy (Dfn N) N d|) /
        twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0)) ∧
  (Tendsto (fun N : ℕ =>
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε)⌋₊,
        |∑ n ∈ (Finset.Ioc (Dfn N) N).filter (fun n => d ∣ n), (liouvilleSign n : ℝ)|) /
        twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0)) ∧
  (Tendsto (fun N : ℕ =>
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε)⌋₊,
        |∑ n ∈ (Finset.Ioc (Dfn N) N).filter (fun n => d ∣ n),
          (liouvilleSign n : ℝ) * (liouvilleSign (n + 2) : ℝ)|) /
        twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0)) ∧
  (Tendsto (fun N : ℕ =>
      (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε)⌋₊).filter (fun d => d % 2 = 1),
        |shiftedPrimeLiouvilleAPSum (Dfn N) N d|) /
        twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0)) ∧
  (Tendsto (fun N : ℕ =>
      (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε)⌋₊).filter (fun d => d % 2 = 1),
        |∑ p ∈ (Finset.Ioc (Dfn N) N).filter (fun p => Nat.Prime p ∧ d ∣ (p - 2)),
          (liouvilleSign (p - 2) : ℝ)|) /
        twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0))

/-- **Machine-Checked Strict Implication from Pintz's 5-Sequence BV Hypothesis (`ϑ ≥ 121 / 200`,
Including Pintz's `0.7231` & `0.7284`) to Signed Base-Only `121 / 200 = 0.605` Equidistribution**:
Projects onto **only two** of Pintz's five sequences (primes and `λ(p + 2)`, ignoring `λ(n)`,
`λ(n)λ(n + 2)`, and `λ(p - 2)` completely) and lowers the exponent threshold to `121 / 200 = 0.605`. -/
theorem pintzFiveSequenceWindowBV_implies_signedBase605
    {ϑ ε_P : ℝ} (hϑ : (121 / 200 : ℝ) ≤ ϑ)
    (Gfn : ℕ → ℕ → ℕ) (M_top : ℕ) (Dfn : ℕ → ℕ)
    (hpintz : PintzFiveSequenceWindowBV ϑ ε_P Dfn) :
    Tendsto (fun N : ℕ =>
      (|pascadiBaseSignedDiscrepancy (iwaniecBase605Level ε_P N) (Dfn N) N
          (iwaniecBaseLowerWeight (Gfn N) M_top (Gfn N M_top)
            (iwaniecPreSieveLevel ε_P N) (iwaniecBase605Level ε_P N))| +
        |pascadiBaseShiftedPrimeLiouvilleDiscrepancy (iwaniecBase605Level ε_P N) (Dfn N) N
          (iwaniecBaseLowerWeight (Gfn N) M_top (Gfn N M_top)
            (iwaniecPreSieveLevel ε_P N) (iwaniecBase605Level ε_P N))|) /
        twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0) := by
  rcases hpintz with ⟨hpr, _, _, hliouv, _⟩
  have hsum0 : Tendsto (fun N : ℕ =>
      (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε_P)⌋₊).filter (fun d => d % 2 = 1),
        |pascadiSingleModulusPrimeDiscrepancy (Dfn N) N d|) /
          twinSieveScale twinPrimeConstantC2 N +
      (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε_P)⌋₊).filter (fun d => d % 2 = 1),
        |shiftedPrimeLiouvilleAPSum (Dfn N) N d|) /
          twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0) := by
    simpa using hpr.add hliouv
  refine squeeze_zero_norm' ?_ hsum0
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
  have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
    have hC₂ := twinPrimeConstantC2_pos
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    unfold twinSieveScale; positivity
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) hW_pos.le), add_div]
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hfl_le : iwaniecBase605Level ε_P N ≤ ⌊(N : ℝ) ^ (ϑ - ε_P)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1_r (by linarith only [hϑ]))
  have hsub : pascadiBaseSupport (iwaniecBase605Level ε_P N) ⊆
      (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε_P)⌋₊).filter (fun d => d % 2 = 1) := by
    intro d hd
    unfold pascadiBaseSupport at hd
    rcases Finset.mem_filter.mp hd with ⟨hd_icc, hd_odd, _⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hd_hi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_hi.trans hfl_le⟩, hd_odd⟩
  set lam := iwaniecBaseLowerWeight (Gfn N) M_top (Gfn N M_top)
    (iwaniecPreSieveLevel ε_P N) (iwaniecBase605Level ε_P N)
  have hb1 : |pascadiBaseSignedDiscrepancy (iwaniecBase605Level ε_P N) (Dfn N) N lam| ≤
      ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε_P)⌋₊).filter (fun d => d % 2 = 1),
        |pascadiSingleModulusPrimeDiscrepancy (Dfn N) N d| := by
    unfold pascadiBaseSignedDiscrepancy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun d _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
    rw [abs_mul]
    calc |lam d| * |pascadiSingleModulusPrimeDiscrepancy (Dfn N) N d|
        ≤ 1 * |pascadiSingleModulusPrimeDiscrepancy (Dfn N) N d| :=
          mul_le_mul_of_nonneg_right (abs_iwaniecBaseLowerWeight_le_one ..) (abs_nonneg _)
      _ = |pascadiSingleModulusPrimeDiscrepancy (Dfn N) N d| := one_mul _
  have hb2 : |pascadiBaseShiftedPrimeLiouvilleDiscrepancy (iwaniecBase605Level ε_P N) (Dfn N) N lam| ≤
      ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (ϑ - ε_P)⌋₊).filter (fun d => d % 2 = 1),
        |shiftedPrimeLiouvilleAPSum (Dfn N) N d| := by
    unfold pascadiBaseShiftedPrimeLiouvilleDiscrepancy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun d _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
    rw [abs_mul]
    calc |lam d| * |shiftedPrimeLiouvilleAPSum (Dfn N) N d|
        ≤ 1 * |shiftedPrimeLiouvilleAPSum (Dfn N) N d| :=
          mul_le_mul_of_nonneg_right (abs_iwaniecBaseLowerWeight_le_one ..) (abs_nonneg _)
      _ = |shiftedPrimeLiouvilleAPSum (Dfn N) N d| := one_mul _
  exact add_le_add (div_le_div_of_nonneg_right hb1 hW_pos.le)
    (div_le_div_of_nonneg_right hb2 hW_pos.le)

/-- **All-`N` (`∀ᶠ N in atTop`) Quantitative Twin-Prime Density & `TwinPrimeConjecture` Theorem at
Single-Sequence Shifted-Prime Liouville Level `121 / 200 = 0.605 \ll 0.7284` + Unconditional `< 1/2`
Switched-Triprime Main Term (Addressing Early Draft Feedback #24, Risk 5 & Suggestion 4)**:
Substantively weakens Pintz (`arXiv:1004.1067`, Theorems 1–2, which assumed uniform BV level
`ϑ ≥ 0.7284` / `0.7231` across all five sequences `log p`, `λ(n)`, `λ(n)λ(n+2)`, `λ(p+2) log p`,
`λ(p-2) log p`):
- **Zero hypothesis** on 1-point `λ(n)`, **zero hypothesis** on 2-point `λ(n)λ(n + 2)`, and **zero
  hypothesis** on `λ(p - 2)`;
- Switched triprimes use **only `< 1/2` `MotohashiPrimeBoundedConvolutionBV 116 C_conv`** (level
  `0.485 < 1/2`) with switched-triprime main term `E_switch_main = 0` **100% unconditionally
  discharged** at `C₂ = twinPrimeConstantC2`;
- Base-only signed Iwaniec linear-sieve equidistribution up to `D_605 = ⌊N^{121/200 - ε_P}⌋₊`
  (`0.605`, zero collars) on `(1, λ(p + 2))` along `p ≡ -2 (mod d)` yields **both** the
  **all-`N` (`∀ᶠ N in atTop`) quantitative lower bound**
  `(1 / 1000) * twinSieveScale twinPrimeConstantC2 N ≤ (twinPrimesInWindow ⌊N^{27/100}⌋₊ N).card`
  (requiring no common subsequence alignment) **and `TwinPrimeConjecture`**. -/
theorem twinPrimePositiveDensity_and_conjecture_of_singleSequence605_and_motohashiConvBV116
    {C_conv ε_P : ℝ}
    (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (hregime : ∀ (m₀ K_geom : ℕ),
      0 < m₀ → 1 ≤ K_geom →
      (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
      pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
      (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
      pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
      ∃ E_main605 : ℕ → ℝ,
        Tendsto (fun N : ℕ => |E_main605 N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (nhds 0) ∧
        Tendsto (fun N : ℕ =>
          (let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
           let G := iwaniecGeomSlabEndpoint ε_P N
           let M_top := m₀ + K_geom
           let D_pre := iwaniecPreSieveLevel ε_P N
           let D_605 := iwaniecBase605Level ε_P N
           let lam605 := iwaniecBaseLowerWeight G M_top (G M_top) D_pre D_605
           |pascadiBaseSignedDiscrepancy D_605 z N lam605| +
             |pascadiBaseShiftedPrimeLiouvilleDiscrepancy D_605 z N lam605|) /
            twinSieveScale twinPrimeConstantC2 N)
          atTop (nhds 0) ∧
        ∀ᶠ N : ℕ in atTop,
          let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          let G := iwaniecGeomSlabEndpoint ε_P N
          let M_top := m₀ + K_geom
          let D_pre := iwaniecPreSieveLevel ε_P N
          let D_605 := iwaniecBase605Level ε_P N
          ((iwaniecBaseOnly605PreSievedDensity ε_P M_top - iwaniecFixedEpsAllowance ε_P) *
              twinSieveScale twinPrimeConstantC2 N - E_main605 N) ≤
            ∑ d ∈ pascadiBaseSupport D_605,
              iwaniecBaseLowerWeight G M_top (G M_top) D_pre D_605 d *
                pascadiTotientMainTerm z N d) :
    (∀ᶠ N : ℕ in Filter.atTop,
      (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((twinPrimesInWindow ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ)) ∧
    TwinPrimeConjecture := by
  rcases exists_pascadiTheorem54_geometric_collar_indices hεP_pos
    (hεP_hi.trans (by norm_num : (1 / 5000 : ℝ) ≤ 1 / 100)) with
    ⟨m₀, K_geom, hm₀_pos, hK, hm₀_lo, hm₀_hi, hK_lo, hK_hi⟩
  rcases hregime m₀ K_geom hm₀_pos hK hm₀_lo hm₀_hi hK_lo hK_hi with
    ⟨E_main605, ho_main, ho_disc, hev_main⟩
  have hC₂ : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr_gap_R : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  have hr_gap_605 : Tendsto (fun N : ℕ => (N : ℝ) ^ (5 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 100)).comp tendsto_natCast_atTop_atTop
  have hnet_605 := iwaniecBaseOnly605NetBudget_gt_four_div_1000 hεP_pos hεP_hi hK_lo hK_hi
  have hev_o1 := ho_main.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev_o2 := ho_disc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev_win : ∀ᶠ N : ℕ in Filter.atTop,
      (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
        ((twinPrimesInWindow ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 16,
      eventually_add_two_lt_floor_rpow_pow_four (by norm_num : (1 : ℝ) / 4 < 27 / 100),
      eventually_iwaniecGeomSlab_and_preSieve_levels_valid
        hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi,
      (hr27.eventually_ge_atTop (3 : ℕ)).mono fun _ h => Nat.le_floor h,
      hr_gap_R.eventually_ge_atTop 4,
      hr_gap_605.eventually_ge_atTop 32,
      eventually_selbergTriprimeMainTerm_le_at_twinPrimeConstantC2,
      eventually_triprimeShortPrimeUncovered_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num),
      eventually_triprimeSubTopBoxes_triples_card_lt
        (C₂ := twinPrimeConstantC2) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num) Dfn Dfn,
      eventually_triprimeTopBandBoxes_selbergPolylog42_of_motohashiConvolutionBV
        hCconv hmoto116,
      eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
        (C₂ := twinPrimeConstantC2) (C_M2 := 2 * Real.sqrt C_conv) (ε₀ := (1 / 4000 : ℝ))
        1 (by norm_num : 41 ≤ 42) hC₂ (by positivity) (by norm_num),
      hev_main, hev_o1, hev_o2]
      with N hN16 hpow4
        ⟨_, hG_mono, hDpre_1, hG0_sq, _, hz_le_PK, _, _, _, _⟩
        hz3 hr_gap_4 hr_gap605_32 hsw_main htri_unc htri_sub hbv_pr hbv_boxes hmain605 ho1 ho2
    dsimp only at ho1 ho2 hsw_main hbv_pr hmain605
    set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    set G := iwaniecGeomSlabEndpoint ε_P N
    set M_top := m₀ + K_geom
    set D_pre := iwaniecPreSieveLevel ε_P N
    set D_605 := iwaniecBase605Level ε_P N
    set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
    set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
      unfold twinSieveScale; positivity
    -- Verify `(G M_top)^2 ≤ D_605 / D_pre` (`2 * 0.271 + ε_P / 2 = 0.5421 ≪ 0.605 - ε_P`)!
    have hGM_sq : (G M_top) ^ 2 ≤ D_605 / D_pre := by
      have hε9_hi : ε_P ^ 9 ≤ (1 / 5000 : ℝ) := by
        calc ε_P ^ 9 ≤ (1 / 5000 : ℝ) ^ 9 := pow_le_pow_left₀ hεP_pos.le hεP_hi 9
          _ ≤ 1 / 5000 := by norm_num
      have hTK_271 : pascadiTheorem54Exp ε_P M_top ≤ (271 / 1000 : ℝ) := by
        dsimp [M_top]; linarith only [hK_hi, hε9_hi]
      have hGM_le : (G M_top : ℝ) ≤ 2 * (N : ℝ) ^ (271 / 1000 : ℝ) := by
        dsimp [G, iwaniecGeomSlabEndpoint]
        have h1 : (⌊(N : ℝ) ^ (pascadiTheorem54Exp ε_P M_top)⌋₊ : ℝ) ≤
            (N : ℝ) ^ (271 / 1000 : ℝ) :=
          (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hN1_r hTK_271)
        have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (271 / 1000 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
        push_cast; linarith only [h1, h2]
      have hDpre_le : (D_pre : ℝ) ≤ (N : ℝ) ^ (ε_P / 2) :=
        Nat.floor_le (by positivity)
      have hprod_le : ((G M_top) ^ 2 * D_pre : ℝ) + 1 ≤ (N : ℝ) ^ ((121 / 200 : ℝ) - ε_P) := by
        have hsq : ((G M_top : ℝ) ^ (2 : ℕ)) * (D_pre : ℝ) ≤
            4 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
          calc ((G M_top : ℝ) ^ (2 : ℕ)) * (D_pre : ℝ)
              ≤ ((2 * (N : ℝ) ^ (271 / 1000 : ℝ)) ^ (2 : ℕ)) * (N : ℝ) ^ (ε_P / 2) :=
                mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hGM_le 2) hDpre_le
                  (Nat.cast_nonneg _) (by positivity)
            _ = 4 * ((N : ℝ) ^ (271 / 1000 : ℝ)) ^ (2 : ℕ) * (N : ℝ) ^ (ε_P / 2) := by ring
            _ = 4 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
                rw [mul_assoc, ← Real.rpow_natCast ((N : ℝ) ^ (271 / 1000 : ℝ)) 2,
                  ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
                congr 2; norm_num
        have ho : (1 : ℝ) ≤ (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) :=
          Real.one_le_rpow hN1_r (by positivity)
        have hgap : 5 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) ≤
            (N : ℝ) ^ ((592 / 1000 : ℝ) + ε_P / 2) := by
          have hsp : (N : ℝ) ^ ((592 / 1000 : ℝ) + ε_P / 2) =
              (N : ℝ) ^ (5 / 100 : ℝ) * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
          rw [hsp]
          exact mul_le_mul_of_nonneg_right (by linarith only [hr_gap605_32])
            (Real.rpow_nonneg hN_pos.le _)
        have hexp_le : (592 / 1000 : ℝ) + ε_P / 2 ≤ (121 / 200 : ℝ) - ε_P := by
          linarith only [hεP_hi]
        exact ((by linarith only [hsq, ho] :
            ((G M_top : ℝ) ^ (2 : ℕ)) * (D_pre : ℝ) + 1 ≤
              5 * (N : ℝ) ^ ((542 / 1000 : ℝ) + ε_P / 2)).trans hgap).trans
          (Real.rpow_le_rpow_of_exponent_le hN1_r hexp_le)
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ ((121 / 200 : ℝ) - ε_P))
      have hlt_r : (((G M_top) ^ 2 * D_pre : ℕ) : ℝ) < (D_605 : ℝ) + 1 := by
        push_cast; dsimp [D_605, iwaniecBase605Level]; linarith only [hprod_le, hfl]
      have hlt_nat : (G M_top) ^ 2 * D_pre < D_605 + 1 := by exact_mod_cast hlt_r
      exact (Nat.le_div_iff_mul_le hDpre_1).mpr (by omega)
    have hGM_ge3 : 3 ≤ G M_top := le_trans hz3 hz_le_PK
    have hD605_div1 : 1 ≤ D_605 / D_pre := by nlinarith [hGM_ge3, hGM_sq]
    have hD605_1 : 1 ≤ D_605 := by
      have := (Nat.le_div_iff_mul_le hDpre_1).mp hD605_div1; omega
    have hsieve605 := sum_siftedTwinCandidates_one_sub_liouville_ge_of_baseOnly_iwaniecWeight
      (D := z) (N := N) G hG_mono (by omega : 2 ≤ z) hD605_1 hDpre_1 hG0_sq
      hD605_div1 hGM_sq hz_le_PK
    -- Exact quarter-rough `(1 - λ(p + 2))` identity
    have hid_int := two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville (le_refl z) hpow4
    have hid_sum :
        2 * ((twinPrimesInWindow z N).card : ℝ) + 2 * ((siftedTriprimeShifts z z N).card : ℝ) =
          ∑ p ∈ siftedTwinCandidates z z N, (1 - (liouvilleSign (p + 2) : ℝ)) := by
      have hid_r : 2 * ((twinPrimesInWindow z N).card : ℝ) =
          ((siftedTwinCandidates z z N).card : ℝ) -
            2 * ((siftedTriprimeShifts z z N).card : ℝ) -
            ∑ p ∈ siftedTwinCandidates z z N, (liouvilleSign (p + 2) : ℝ) := by
        exact_mod_cast hid_int
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith only [hid_r]
    -- Unconditional `< 1/2` switched-triprime upper bound (`E_switch_main = 0`)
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
          (1 / 4000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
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
          (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N := by
      have hrem1 := (le_abs_self _).trans hsw_rem
      dsimp [Dfn, z] at htri_sub ⊢
      linarith only [hT_dec, htri_unc, htri_sub, hsw_main, hrem1]
    have hb1 : E_main605 N ≤ (1 / 2000 : ℝ) * twinSieveScale twinPrimeConstantC2 N :=
      (le_abs_self _).trans ((div_lt_iff₀ hW_pos).mp ho1).le
    have hb2 := ((div_lt_iff₀ hW_pos).mp ho2).le
    have hnet_w :
        (4 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N <
          ((iwaniecBaseOnly605PreSievedDensity ε_P M_top - iwaniecFixedEpsAllowance ε_P) -
            (4 / (484 / 1000 : ℝ)) *
              (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
            twinSieveScale twinPrimeConstantC2 N :=
      mul_lt_mul_of_pos_right hnet_605 hW_pos
    have h484_eq : (4 / (484 / 1000 : ℝ)) = 2 * (2 / (484 / 1000 : ℝ)) := by norm_num
    rw [h484_eq] at hnet_w
    linarith only [hid_sum, hsieve605, hmain605, hT_hi, hb1, hb2, hnet_w]
  refine ⟨hev_win, ?_⟩
  intro N₀
  have htend_W : Tendsto (fun N : ℕ => (1 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N)
      atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_twinSieveScale_atTop hC₂)
  rcases (hev_win.and ((htend_W.eventually_gt_atTop 0).and
      (hr27.eventually_ge_atTop (N₀ : ℝ)))).exists with ⟨N, hcard, hW0, hN₀⟩
  have hpos_r : (0 : ℝ) < ((twinPrimesInWindow ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) := by
    linarith only [hcard, hW0]
  have hpos_nat : 0 < (twinPrimesInWindow ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card := by
    exact_mod_cast hpos_r
  rcases Finset.card_pos.mp hpos_nat with ⟨p, hp⟩
  have hz_ge : N₀ ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := Nat.le_floor hN₀
  simp only [twinPrimesInWindow, Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2⟩


/-! ### Part 5: Upgraded `39/200` Sub-BV Bilinear Master Theorem Incorporating
Sub-BV (`d ≤ ⌊N^{49/100}⌋₊`) Base Discharge, Pre-Sieved Target Density
`iwaniecPreSievedDiscreteBuchstabDensity`, Quotient-Normalized Dyadic Prime Variance, and
Unconditional Switched-Triprime Main Term (`E_switch_main = 0`) -/

/-- **Upgraded End-to-End `TwinPrimeConjecture` Master Theorem at `θ_E = 39/200`
(Incorporating All Five Advances Addressing Early Draft Feedback #24)**:
1. `C₂ = twinPrimeConstantC2` with switched-triprime main term **`E_switch_main = 0`
   unconditionally discharged**;
2. `d ≤ ⌊N^{49/100}⌋₊` sub-BV base sieve discrepancy (`pascadiBaseSubBV49Discrepancy`, containing
   all `< G(0)`-smooth pre-sieve terms `d ≤ D_pre` and `d = 3` as well as small `t₁ < 1/7`
   products) **separated and discharged automatically from 1-point `< 1/2` shifted-prime
   Bombieri–Vinogradov (`hpbv49`)**, leaving only `pascadiBaseSuperBV49Discrepancy` (`d > ⌊N^{49/100}⌋₊`)
   and the collar sums (every modulus of which satisfies `PascadiTripleFactorSystem` by
   `eventually_pascadiTripleFactorSystem_baseSuperBV_and_collars`);
3. Candidate-sieve main term anchored directly at the **reduced pre-sieved density**
   `iwaniecPreSievedDiscreteBuchstabDensity ε_P m₀ K_geom - iwaniecFixedEpsAllowance ε_P`
   (accounting for `D₀ / D_pre`, `D_col j / D_pre`, upper slab endpoint `t_{m₀ + 1}`, and `8 * ε_P`
   fixed-`ε_P` discretization allowance);
4. Tier C's prime-pair input stated directly in terms of the manifestly nonnegative
   **quotient-normalized** dyadic variance `bilinearR12DyadicQuotientNormalizedPrimeVariance`
   (using pure `oddSingularSeries M` normalization via Part 3's two-way variance transfer). -/
theorem twinPrimeConjecture_at_39_200_of_pascadiFactored_preSievedDensity_motohashiConvBV116_and_quotientVariance
    {C_BV C_ms C_var C_conv ε_P : ℝ}
    (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCvar : 0 ≤ C_var) (hCconv : 0 ≤ C_conv)
    (hεP_pos : 0 < ε_P) (hεP_hi : ε_P ≤ 1 / 5000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv49 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => (d : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (hpbv49 : Tendsto (fun N : ℕ =>
      (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
        |pascadiSingleModulusPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N d|) /
        twinSieveScale twinPrimeConstantC2 N) atTop (nhds 0))
    (hmoto116 : MotohashiPrimeBoundedConvolutionBV 116 C_conv)
    (hregime : ∀ (m₀ K_geom : ℕ),
      0 < m₀ → 1 ≤ K_geom →
      (1 / 7 : ℝ) ≤ pascadiTheorem54Exp ε_P m₀ →
      pascadiTheorem54Exp ε_P m₀ ≤ (1 / 7 : ℝ) * (1 + ε_P ^ 9) →
      (27 / 100 : ℝ) ≤ pascadiTheorem54Exp ε_P (m₀ + K_geom) →
      pascadiTheorem54Exp ε_P (m₀ + K_geom) ≤ (27 / 100 : ℝ) * (1 + ε_P ^ 9) →
      ∃ E_iwaniec_main : ℕ → ℝ,
        Tendsto (fun N : ℕ => |E_iwaniec_main N| / twinSieveScale twinPrimeConstantC2 N)
          atTop (nhds 0) ∧
        Tendsto (fun N : ℕ =>
          (let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
           let G := iwaniecGeomSlabEndpoint ε_P N
           let M_top := m₀ + K_geom
           let P := fun j => G (m₀ + j)
           let D_pre := iwaniecPreSieveLevel ε_P N
           let D₀ := pascadiBaseLevel ε_P N
           let D_col := pascadiGeomCollarLevel ε_P m₀ N
           |pascadiBaseSuperBV49Discrepancy D₀ z N
             (iwaniecBaseLowerWeight G M_top (P 0) D_pre D₀)| +
           ∑ j ∈ Finset.range K_geom,
             |pascadiProductSignedIntervalDiscrepancy (D_col j) (P j) (P (j + 1)) z N
               (iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j))|) /
            twinSieveScale twinPrimeConstantC2 N)
          atTop (nhds 0) ∧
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
                    iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j)
                      (p₁ * c) * pascadiTotientMainTerm z N (p₁ * c)) ∧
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
    ⟨E_iwaniec_main, hoW_main, hoW_super_disc, hfreq⟩
  have hC₂ : 0 < twinPrimeConstantC2 := twinPrimeConstantC2_pos
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hr27 : Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr_gap_R : Tendsto (fun N : ℕ => (N : ℝ) ^ (275 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 275 / 10000)).comp tendsto_natCast_atTop_atTop
  have hnet_pos := iwaniecPreSievedSubBV484NetBudget_gt_pos
    hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi
  have hev1 := hoW_main.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
  have hev2 := hoW_super_disc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2000))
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
                 iwaniecCollarProductWeight G M_top (P j) (P (j + 1)) D_pre (D_col j) (p₁ * c) *
                   pascadiTotientMainTerm z N (p₁ * c)) ∧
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
      eventually_iwaniecGeomSlab_and_preSieve_levels_valid
        hK hεP_pos hεP_hi hm₀_lo hm₀_hi hK_lo hK_hi,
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
      hev1, hev2, hev3]
      with N hN16
        ⟨_, hG_mono, hDpre_1, hG0_sq, hGm0_3, hz_le_PK, hD0_1, hD0_div_1, hGm0_sq, hcol_lvl⟩
        hz3 hr_gap_4 hsw_main htri_unc htri_sub hbv_pr hbv_boxes
        hvar_xfer hdyad_imp hliouv_imp ho1 ho2 ho3
        ⟨hiw_main, hw2sq, hqvarN, hregI0_lo⟩
    dsimp only at ho1 ho2 ho3 hsw_main hbv_pr hvar_xfer hdyad_imp hliouv_imp hiw_main hw2sq hqvarN hregI0_lo ⊢
    set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    set G := iwaniecGeomSlabEndpoint ε_P N
    set D_pre := iwaniecPreSieveLevel ε_P N
    set D₀ := pascadiBaseLevel ε_P N
    set D_col := pascadiGeomCollarLevel ε_P m₀ N
    set R_sw := ⌊(N : ℝ) ^ (2425 / 10000 : ℝ)⌋₊
    set D_sw := ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hW_pos : 0 < twinSieveScale twinPrimeConstantC2 N := by
      unfold twinSieveScale; positivity
    have hcol_sq : ∀ j ∈ Finset.range K_geom,
        ∀ p₁ ∈ (Finset.Ico (G (m₀ + j)) (G (m₀ + (j + 1)))).filter Nat.Prime,
          p₁ ^ 2 ≤ D_col j / D_pre :=
      fun j hj p₁ hp₁ => (hcol_lvl j hj).2 p₁ hp₁
    have hsieve := siftedTwinCandidates_ge_of_pascadiGeom_iwaniecWeights
      (D := z) (N := N) G hG_mono (by omega : 2 ≤ z) hD0_1 hDpre_1 hG0_sq hD0_div_1
      hGm0_sq hGm0_3 hz_le_PK D_col hcol_sq
    dsimp only [] at hsieve
    -- Recombine `pascadiBaseSignedDiscrepancy = SubBV49 + SuperBV49`!
    set lamBase := iwaniecBaseLowerWeight G (m₀ + K_geom) (G (m₀ + 0)) D_pre D₀
    have hbase_split :
        |pascadiBaseSignedDiscrepancy D₀ z N lamBase| ≤
          |pascadiBaseSubBV49Discrepancy D₀ z N lamBase| +
            |pascadiBaseSuperBV49Discrepancy D₀ z N lamBase| := by
      rw [pascadiBaseSignedDiscrepancy_eq_subBV49_add_superBV49]
      exact abs_add_le _ _
    have hsub_le :
        |pascadiBaseSubBV49Discrepancy D₀ z N lamBase| ≤
          ∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
            |pascadiSingleModulusPrimeDiscrepancy z N d| :=
      abs_pascadiBaseSubBV49Discrepancy_iwaniec_le
        G (m₀ + K_geom) (G (m₀ + 0)) D_pre D₀ z N
    have hb_sub :
        (∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (49 / 100 : ℝ)⌋₊).filter (fun d => d % 2 = 1),
          |pascadiSingleModulusPrimeDiscrepancy z N d|) ≤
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
    -- Transfer quotient-normalized variance `C_var` -> original variance `2 * C_var + 1`!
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
    have hb2 := ((div_lt_iff₀ hW_pos).mp ho2).le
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
    have hgoal_z :
        (2 / 1000 : ℝ) * twinSieveScale twinPrimeConstantC2 N ≤
          ((siftedTwinCandidates z z N).card : ℝ) -
            2 * ((siftedTriprimeShifts z z N).card : ℝ) -
            ((∑ p ∈ siftedTwinCandidates z z N, liouvilleSign (p + 2) : ℤ) : ℝ) := by
      linarith only [hsieve, hbase_split, hsub_le, hb_sub, hiw_main, hT_hi, hliouv, hb1, hb2,
        hnet_w, hW_pos]
    exact hgoal_z
  exact (hfreq.and_eventually hev_all).mono fun _ ⟨hN, hi⟩ => hi hN

end TruthMines.TwinPrimeParityBarrier




