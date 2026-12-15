module

public import TruthMines.TwinPrimeParityBarrier.SmoothRoughRegimeIIFactorizationAndRandomWalkScale

/-!
# Split-Dependent Well-Factorability (Exact Maynard II Section 9 Quantifier Order), Box-Adaptive Convolution Splits, and Reverse-Engineered Twin-Prime Lower Bounds

This module resolves two core structural questions regarding the master reduction in
`CrossingModulusInjectivityAndMeanSquareTwoPoint.lean` and
`SmoothRoughRegimeIIFactorizationAndRandomWalkScale.lean`:

1. **Exact Reverse-Engineered Twin-Prime Identity & Quantitative Lower-Bound Equivalence
   (`two_mul_twinPrimes_eq_sieveSurplus_sub_roughPartSlices_sub_regI_sub_mOne`,
   `twinPrimesInWindow_lower_bound_of_sieveSurplus_and_roughPartSlices`,
   `roughPartSlices_lower_bound_of_twinPrimes_upper_bound`)**:
   Eliminating `siftedSemiprimeShifts` between the quarter-rough parity identity
   `2 |T| = |S| - 2 |S_{Ω=3}| - ∑_{p ∈ S} λ(p + 2)` (`QuarterRoughLiouvilleReduction.lean`) and
   the 4-slice global duality `(R₀ + R₁ + R₂ + R₃) + (RegI₀ + RegI₁ + RegI₂ + RegI₃) + M₁ =
   -|T| + |S_{Ω=2}| - |S_{Ω=3}|` (`TopBandMaynardIIAndWeightedDispersion.lean`) yields the exact
   finite-sum equivalence
   `2 |T(D, N)| = (|S(z, D, N)| - 2 |S_{Ω=3}(z, D, N)|) - ∑_{k=0}^3 R_k - ∑_{k=0}^3 RegI_k - M₁`.
   This makes two facts completely transparent:
   - Combining a sieve surplus `|S| - 2 |S_{Ω=3}| ≥ c_net W - E_sieve` (`c_net ≥ 9/1000`) and
     `∑ RegI_k + M₁ ≤ δ W` with the one-sided 4-slice bound `∑_{k=0}^3 R_k + E_sieve ≤ κ W`
     produces the quantitative twin-prime lower bound `|T(D, N)| ≥ ((c_net - κ - δ) / 2) W`
     (concretely `≥ (1 / 500) W` at `c_net = 9/1000, κ = 2/1000, δ = 3/1000`);
   - Conversely, under `|S| - 2 |S_{Ω=3}| ≥ c_net W - E_sieve` and `∑ RegI_k + M₁ ≤ δ W`, **any**
     proof of `∑_{k=0}^3 R_k + E_sieve ≤ κ W` *necessarily forces* `|T(D, N)| ≥ ((c_net - κ - δ)/2) W`
     (so the conjectural Hardy–Littlewood–Buchstab prediction `∑ R_k / W → -1 + ln(73/27) - I₃(0.27)
     ≈ -0.0888` cannot be deduced from duality without circularly assuming `|T| ~ W`, isolating the
     need for duality-independent cancellation across `R₁ + R₂`).

2. **Split-Dependent Well-Factorability (`IsOddBoundedConvolution`, `IsOddSplitWellFactorable`) &
   Box-Adaptive Maynard II Proposition 8.2 Transfer
   (`IsOddWellFactorableSum.toIsOddSplitWellFactorable`,
   `eventually_triprimeTopBandBoxes_explicit_split_maynardII`,
   `abs_topBandDiscrepancy_le_of_isOddSplitWellFactorable`,
   `twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices`)**:
   In Maynard II (`arXiv:2006.07088`, Section 9, p. 23), an upper-bound linear-sieve weight
   `lamPlus` is decomposed *for each factorization `Q = Q₁ * Q₂`* into a sum of `J` bounded
   Dirichlet convolutions (`∀ Q₁ Q₂` outside `∃ α β : Fin J → ℕ → ℝ`), whereas
   `IsOddWellFactorableSum J Q lam` placed `∃ f : Fin J → ℕ → ℝ` outside `∀ Q₁ Q₂`.
   - `IsOddSplitWellFactorable J Q lam` formalizes the exact `∀ Q₁ Q₂, ... → ∃ α β : Fin J → ℕ → ℝ`
     quantifier order (strictly weaker than `IsOddWellFactorableSum`, proved via
     `IsOddWellFactorableSum.toIsOddSplitWellFactorable`, and monotone in `Q` via
     `IsOddSplitWellFactorable.mono`);
   - On **100% of `b ∈ triprimeTopBandBoxes`**, the explicit box-adaptive split
     `topBandMaynardSplitQ₁ ε_loc N b = triQ₂(N, b) * x_b^{-2 ε_loc}`,
     `topBandMaynardSplitQ₂ θ_switch ε_loc N b = N^{θ_switch} / topBandMaynardSplitQ₁ ε_loc N b`
     satisfies `1 ≤ Q₁`, `1 ≤ Q₂`, `N^{θ_switch} = Q₁ * Q₂`, and
     `MaynardIIConvolutionExponents ε_loc ν_b (log Q₁ / log x_b) (log Q₂ / log x_b) 0`;
   - `abs_topBandDiscrepancy_le_of_isOddSplitWellFactorable` chooses `(Q₁ b, Q₂ b)` independently
     on each top-band box `b` and bounds the total switched-triprime discrepancy directly from
     single-convolution `IsOddBoundedConvolution (Q₁ b) (Q₂ b)` bounds (`≤ J * ∑_b E_box_conv b`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Exact Reverse-Engineered Twin-Prime Identity & Quantitative Lower-Bound Equivalence -/

/-- **Exact Reverse-Engineered Quarter-Rough Identity Eliminating `siftedSemiprimeShifts`**:
For `2 ≤ z`, `1 ≤ E₀`, `z ≤ D`, and `N + 2 < z ^ 4`,
`2 * |twinPrimesInWindow D N| = (|siftedTwinCandidates z D N| - 2 * |siftedTriprimeShifts z D N|)
  - (R₀ + R₁ + R₂ + R₃) - (RegI₀ + RegI₁ + RegI₂ + RegI₃) - M₁`. -/
theorem two_mul_twinPrimes_eq_sieveSurplus_sub_roughPartSlices_sub_regI_sub_mOne
    {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (hN : N + 2 < z ^ 4) :
    2 * ((twinPrimesInWindow D N).card : ℝ) =
      (((siftedTwinCandidates z D N).card : ℝ) -
        2 * ((siftedTriprimeShifts z D N).card : ℝ)) -
      (crossingCollarRoughPartSlice 0 z E₀ D N +
        crossingCollarRoughPartSlice 1 z E₀ D N +
        crossingCollarRoughPartSlice 2 z E₀ D N +
        crossingCollarRoughPartSlice 3 z E₀ D N) -
      (regimeIShiftedPrimeSlice 0 z E₀ D N +
        regimeIShiftedPrimeSlice 1 z E₀ D N +
        regimeIShiftedPrimeSlice 2 z E₀ D N +
        regimeIShiftedPrimeSlice 3 z E₀ D N) -
      crossingCollarMOnePrimeSum z E₀ D N := by
  have hqr_z := two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville hD hN
  have hliouv_z := sum_siftedTwinCandidates_liouville_eq_signed_omega_counts hD hN
  have hqr_r :
      2 * ((twinPrimesInWindow D N).card : ℝ) =
        ((siftedTwinCandidates z D N).card : ℝ) -
          2 * ((siftedTriprimeShifts z D N).card : ℝ) -
          (-((twinPrimesInWindow D N).card : ℝ) +
            ((siftedSemiprimeShifts z D N).card : ℝ) -
            ((siftedTriprimeShifts z D N).card : ℝ)) := by
    have hcomb :
        (2 * ((twinPrimesInWindow D N).card : ℤ)) =
          ((siftedTwinCandidates z D N).card : ℤ) -
            2 * ((siftedTriprimeShifts z D N).card : ℤ) -
            (-((twinPrimesInWindow D N).card : ℤ) +
              ((siftedSemiprimeShifts z D N).card : ℤ) -
              ((siftedTriprimeShifts z D N).card : ℤ)) := by
      rw [hqr_z, hliouv_z]
    exact_mod_cast hcomb
  have hdual := crossingCollarRoughPartSlices_global_duality (E₀ := E₀) hz hE₀ hD N
  linarith only [hqr_r, hdual]

/-- **Quantitative Twin-Prime Lower Bound Forced by Any One-Sided 4-Slice Bound**:
Under any sieve surplus lower bound
`c_net * W - E_sieve ≤ |siftedTwinCandidates z D N| - 2 * |siftedTriprimeShifts z D N|`
and Regime-I / `m = 1` upper bound `(∑_{k=0}^3 RegI_k) + M₁ ≤ δ * W`, the one-sided 4-slice bound
`(∑_{k=0}^3 R_k) + E_sieve ≤ κ * W` is *equivalent* to the explicit twin-prime lower bound
`((c_net - κ - δ) / 2) * W ≤ |twinPrimesInWindow D N|` in the forward direction (and therefore any
valid proof of `(∑_{k=0}^3 R_k) + E_sieve ≤ κ * W` necessarily forces at least
`((c_net - κ - δ) / 2) * W` twin primes in `(D, N]`). -/
theorem twinPrimesInWindow_lower_bound_of_sieveSurplus_and_roughPartSlices
    {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (hN : N + 2 < z ^ 4)
    {W c_net κ δ E_sieve : ℝ}
    (hsieve : c_net * W - E_sieve ≤
      ((siftedTwinCandidates z D N).card : ℝ) -
        2 * ((siftedTriprimeShifts z D N).card : ℝ))
    (hregI_m1 :
      (regimeIShiftedPrimeSlice 0 z E₀ D N +
        regimeIShiftedPrimeSlice 1 z E₀ D N +
        regimeIShiftedPrimeSlice 2 z E₀ D N +
        regimeIShiftedPrimeSlice 3 z E₀ D N) +
        crossingCollarMOnePrimeSum z E₀ D N ≤ δ * W)
    (hslices :
      (crossingCollarRoughPartSlice 0 z E₀ D N +
        crossingCollarRoughPartSlice 1 z E₀ D N +
        crossingCollarRoughPartSlice 2 z E₀ D N +
        crossingCollarRoughPartSlice 3 z E₀ D N) + E_sieve ≤ κ * W) :
    ((c_net - κ - δ) / 2) * W ≤ ((twinPrimesInWindow D N).card : ℝ) := by
  have hid := two_mul_twinPrimes_eq_sieveSurplus_sub_roughPartSlices_sub_regI_sub_mOne
    (E₀ := E₀) hz hE₀ hD hN
  linarith

/-- **Reverse Obstruction Against Circular Duality Bounds on `∑_{k=0}^3 R_k`**:
Conversely, whenever `|siftedTwinCandidates z D N| - 2 * |siftedTriprimeShifts z D N| ≥ c_net * W - E_sieve`
and `(∑_{k=0}^3 RegI_k) + M₁ ≤ δ * W`, if `(twinPrimesInWindow D N).card < τ * W` (for instance
`τ = 0` in the hypothetical absence of twin primes in `(D, N]`), then the 4-slice Regime-II sum
must violate the one-sided bound by satisfying
`(c_net - 2 * τ - δ) * W < (∑_{k=0}^3 R_k) + E_sieve`. -/
theorem roughPartSlices_lower_bound_of_twinPrimes_upper_bound
    {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : z ≤ D) (hN : N + 2 < z ^ 4)
    {W c_net τ δ E_sieve : ℝ}
    (hsieve : c_net * W - E_sieve ≤
      ((siftedTwinCandidates z D N).card : ℝ) -
        2 * ((siftedTriprimeShifts z D N).card : ℝ))
    (hregI_m1 :
      (regimeIShiftedPrimeSlice 0 z E₀ D N +
        regimeIShiftedPrimeSlice 1 z E₀ D N +
        regimeIShiftedPrimeSlice 2 z E₀ D N +
        regimeIShiftedPrimeSlice 3 z E₀ D N) +
        crossingCollarMOnePrimeSum z E₀ D N ≤ δ * W)
    (htwins_lt : ((twinPrimesInWindow D N).card : ℝ) < τ * W) :
    (c_net - 2 * τ - δ) * W <
      (crossingCollarRoughPartSlice 0 z E₀ D N +
        crossingCollarRoughPartSlice 1 z E₀ D N +
        crossingCollarRoughPartSlice 2 z E₀ D N +
        crossingCollarRoughPartSlice 3 z E₀ D N) + E_sieve := by
  have hid := two_mul_twinPrimes_eq_sieveSurplus_sub_roughPartSlices_sub_regI_sub_mOne
    (E₀ := E₀) hz hE₀ hD hN
  linarith

/-! ### Part 2: Split-Dependent Well-Factorability (`∀ Q₁ Q₂` Outside `∃ α β : Fin J → ℕ → ℝ`) -/

/-- **Single Odd-Supported `1`-Bounded Dirichlet-Convolution Factor Pair at Scales `(Q₁, Q₂)`**:
`α` is `1`-bounded and supported on odd integers `m ∈ [1, Q₁]`, and `β` is `1`-bounded and
supported on odd integers `n ∈ [1, Q₂]`. -/
def IsOddBoundedConvolution (Q₁ Q₂ : ℝ) (α β : ℕ → ℝ) : Prop :=
  (∀ m : ℕ, |α m| ≤ 1 ∧ ((m = 0 ∨ Q₁ < (m : ℝ) ∨ Even m) → α m = 0)) ∧
  (∀ n : ℕ, |β n| ≤ 1 ∧ ((n = 0 ∨ Q₂ < (n : ℝ) ∨ Even n) → β n = 0))

/-- Scale monotonicity `(Q₁ ≤ Q₁', Q₂ ≤ Q₂')` for `IsOddBoundedConvolution`. -/
theorem IsOddBoundedConvolution.mono
    {Q₁ Q₁' Q₂ Q₂' : ℝ} (h₁ : Q₁ ≤ Q₁') (h₂ : Q₂ ≤ Q₂')
    {α β : ℕ → ℝ} (h : IsOddBoundedConvolution Q₁ Q₂ α β) :
    IsOddBoundedConvolution Q₁' Q₂' α β := by
  refine ⟨fun m => ⟨(h.1 m).1, ?_⟩, fun n => ⟨(h.2 n).1, ?_⟩⟩
  · rintro (hm0 | hgt | hev)
    · exact (h.1 m).2 (Or.inl hm0)
    · exact (h.1 m).2 (Or.inr (Or.inl (lt_of_le_of_lt h₁ hgt)))
    · exact (h.1 m).2 (Or.inr (Or.inr hev))
  · rintro (hn0 | hgt | hev)
    · exact (h.2 n).2 (Or.inl hn0)
    · exact (h.2 n).2 (Or.inr (Or.inl (lt_of_le_of_lt h₂ hgt)))
    · exact (h.2 n).2 (Or.inr (Or.inr hev))

/-- **Split-Dependent `J`-Piece Odd Well-Factorable Weight (`arXiv:2006.07088`, Section 9, p. 23)**:
Matches the exact quantifier order of Maynard II Section 9: `lam` is supported on odd integers
`1 ≤ d ≤ Q`, and **for every factorization `Q = Q₁ * Q₂`** (`1 ≤ Q₁`, `1 ≤ Q₂`), there exist `J`
odd-supported `1`-bounded convolution pairs `(α j, β j)` at scales `(Q₁, Q₂)` whose Dirichlet
convolutions sum to `lam d` on all `d ≥ 1`. -/
def IsOddSplitWellFactorable (J : ℕ) (Q : ℝ) (lam : ℕ → ℝ) : Prop :=
  (∀ d : ℕ, (d = 0 ∨ Q < (d : ℝ) ∨ Even d) → lam d = 0) ∧
  ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q = Q₁ * Q₂ →
    ∃ α β : Fin J → ℕ → ℝ,
      (∀ j : Fin J, IsOddBoundedConvolution Q₁ Q₂ (α j) (β j)) ∧
      ∀ d : ℕ, 1 ≤ d →
        lam d = ∑ j : Fin J, ∑ mn ∈ d.divisorsAntidiagonal, α j mn.1 * β j mn.2

/-- Support vanishing outside `(0, Q]` and on even integers for `IsOddSplitWellFactorable`. -/
theorem IsOddSplitWellFactorable.support_or_even_zero
    {J : ℕ} {Q : ℝ} {lam : ℕ → ℝ} (h : IsOddSplitWellFactorable J Q lam)
    (d : ℕ) (hd : d = 0 ∨ Q < (d : ℝ) ∨ Even d) :
    lam d = 0 :=
  h.1 d hd

/-- **Strict Weakening Over `IsOddWellFactorableSum`**:
Every `IsOddWellFactorableSum J Q lam` satisfies `IsOddSplitWellFactorable J Q lam` (obtained by
moving `∀ Q₁ Q₂` outside `∃ α β` and zeroing each factor on even integers, which leaves odd
Dirichlet convolutions unchanged and vanishes on even `d` matching `lam d = 0`). -/
theorem IsOddWellFactorableSum.toIsOddSplitWellFactorable
    {J : ℕ} {Q : ℝ} {lam : ℕ → ℝ} (h : IsOddWellFactorableSum J Q lam) :
    IsOddSplitWellFactorable J Q lam := by
  classical
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases hd with hd0 | hgt | hev
    · exact h.support_zero d (Or.inl hd0)
    · exact h.support_zero d (Or.inr hgt)
    · exact h.even_zero d hev
  · intro Q₁ Q₂ hQ₁ hQ₂ hQeq
    rcases h with ⟨f, hf, hsum⟩
    have hex : ∀ j : Fin J,
        ∃ αj βj : ℕ → ℝ,
          IsOddBoundedConvolution Q₁ Q₂ αj βj ∧
          ∀ d : ℕ, 1 ≤ d →
            f j d = ∑ mn ∈ d.divisorsAntidiagonal, αj mn.1 * βj mn.2 := by
      intro j
      rcases (hf j).1.2 Q₁ Q₂ hQ₁ hQ₂ hQeq with ⟨γ₁, γ₂, hγ₁, hγ₂, hconv⟩
      let αj : ℕ → ℝ := fun m => if Even m then 0 else γ₁ m
      let βj : ℕ → ℝ := fun n => if Even n then 0 else γ₂ n
      refine ⟨αj, βj, ⟨fun m => ⟨?_, ?_⟩, fun n => ⟨?_, ?_⟩⟩, fun d hd1 => ?_⟩
      · dsimp [αj]; split_ifs
        · norm_num
        · exact (hγ₁ m).1
      · dsimp [αj]
        rintro (hm0 | hgt | hev)
        · split_ifs
          · rfl
          · exact (hγ₁ m).2 (Or.inl hm0)
        · split_ifs
          · rfl
          · exact (hγ₁ m).2 (Or.inr hgt)
        · split_ifs
          rfl
      · dsimp [βj]; split_ifs
        · norm_num
        · exact (hγ₂ n).1
      · dsimp [βj]
        rintro (hn0 | hgt | hev)
        · split_ifs
          · rfl
          · exact (hγ₂ n).2 (Or.inl hn0)
        · split_ifs
          · rfl
          · exact (hγ₂ n).2 (Or.inr hgt)
        · split_ifs
          rfl
      · by_cases hevd : Even d
        · rw [(hf j).2 d hevd]
          symm
          refine Finset.sum_eq_zero fun mn hmn => ?_
          have hmul : mn.1 * mn.2 = d := (Nat.mem_divisorsAntidiagonal.mp hmn).1
          rw [← hmul, Nat.even_mul] at hevd
          dsimp [αj, βj]
          rcases hevd with hev1 | hev2
          · split_ifs <;> ring
          · split_ifs <;> ring
        · rw [hconv d hd1]
          refine Finset.sum_congr rfl fun mn hmn => ?_
          have hmul : mn.1 * mn.2 = d := (Nat.mem_divisorsAntidiagonal.mp hmn).1
          have hne1 : ¬ Even mn.1 := fun h1 => hevd (hmul ▸ h1.mul_right mn.2)
          have hne2 : ¬ Even mn.2 := fun h2 => hevd (hmul ▸ h2.mul_left mn.1)
          dsimp [αj, βj]
          split_ifs
          rfl
    choose α β hαβ using hex
    refine ⟨α, β, fun j => (hαβ j).1, fun d hd1 => ?_⟩
    rw [hsum d]
    exact Finset.sum_congr rfl fun j _ => (hαβ j).2 d hd1

/-- Explicit diverging-scale witness: `brunPairSieveWeight y` satisfies
`IsOddSplitWellFactorable J Q` for every `1 ≤ J`, `1 ≤ y`, and `y ^ 4 ≤ Q`. -/
theorem isOddSplitWellFactorable_brunPairSieveWeight
    {J : ℕ} (hJ : 1 ≤ J) {y : ℕ} {Q : ℝ} (hy : 1 ≤ y) (hQ : ((y : ℝ) ^ 4) ≤ Q) :
    IsOddSplitWellFactorable J Q (brunPairSieveWeight y) :=
  (isOddWellFactorableSum_brunPairSieveWeight hJ hy hQ).toIsOddSplitWellFactorable

/-- Level monotonicity `1 ≤ Q → Q ≤ Q'` for `IsOddSplitWellFactorable J`. -/
theorem IsOddSplitWellFactorable.mono
    {J : ℕ} {Q Q' : ℝ} (hQ1 : 1 ≤ Q) (hle : Q ≤ Q') {lam : ℕ → ℝ}
    (h : IsOddSplitWellFactorable J Q lam) :
    IsOddSplitWellFactorable J Q' lam := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases hd with hd0 | hgt | hev
    · exact h.1 d (Or.inl hd0)
    · exact h.1 d (Or.inr (Or.inl (lt_of_le_of_lt hle hgt)))
    · exact h.1 d (Or.inr (Or.inr hev))
  · intro Q₁' Q₂' hQ₁' hQ₂' hQ'eq
    let Q₁ : ℝ := min Q₁' Q
    have hQ₁_ge1 : 1 ≤ Q₁ := le_min hQ₁' hQ1
    have hQ₁_pos : 0 < Q₁ := lt_of_lt_of_le zero_lt_one hQ₁_ge1
    let Q₂ : ℝ := Q / Q₁
    have hQ₂_ge1 : 1 ≤ Q₂ := (one_le_div hQ₁_pos).mpr (min_le_right Q₁' Q)
    have hQ_prod : Q = Q₁ * Q₂ := (mul_div_cancel₀ Q hQ₁_pos.ne').symm
    have hQ₂_le : Q₂ ≤ Q₂' := by
      by_cases hcmp : Q₁' ≤ Q
      · have hmin : Q₁ = Q₁' := min_eq_left hcmp
        dsimp [Q₂]
        rw [hmin, div_le_iff₀ (lt_of_lt_of_le zero_lt_one hQ₁')]
        linarith [hQ'eq, mul_comm Q₁' Q₂']
      · have hmin : Q₁ = Q := min_eq_right (le_of_not_ge hcmp)
        dsimp [Q₂]
        rw [hmin, div_self (lt_of_lt_of_le zero_lt_one hQ1).ne']
        exact hQ₂'
    rcases h.2 Q₁ Q₂ hQ₁_ge1 hQ₂_ge1 hQ_prod with ⟨α, β, hconv, hrep⟩
    exact ⟨α, β, fun j => (hconv j).mono (min_le_left Q₁' Q) hQ₂_le, hrep⟩

/-! ### Part 3: Box-Adaptive Maynard II Proposition 8.2 Splits & Per-Box Convolution Transfer -/

/-- Explicit box-adaptive first convolution factor scale `Q₁(N, b) = triQ₂(N, b) * x_b^{-2 ε_loc}`
on top-band switched-triprime box `b` (`x_b = triQ₂(N, b) * triL₂(N, b)`). -/
noncomputable def topBandMaynardSplitQ₁ (ε_loc : ℝ) (N b : ℕ) : ℝ :=
  (triQ₂ N b : ℝ) * (((triQ₂ N b * triL₂ N b : ℕ) : ℝ)) ^ (-2 * ε_loc)

/-- Explicit box-adaptive second convolution factor scale
`Q₂(N, b) = N^{θ_switch} / topBandMaynardSplitQ₁ ε_loc N b`. -/
noncomputable def topBandMaynardSplitQ₂ (θ_switch ε_loc : ℝ) (N b : ℕ) : ℝ :=
  ((N : ℝ) ^ θ_switch) / topBandMaynardSplitQ₁ ε_loc N b

/-- **100% Top-Band Box-Adaptive Maynard II Split Certification**:
For every `θ_switch ∈ [54/100, 545/1000]` and `0 < ε_loc ≤ 1/1000`, eventually for all `N` and
every `b ∈ triprimeTopBandBoxes ⌊N^{27/100}⌋₊ ⌊N^{27/100}⌋₊ N`:
`Q₁ = topBandMaynardSplitQ₁ ε_loc N b` and `Q₂ = topBandMaynardSplitQ₂ θ_switch ε_loc N b`
satisfy `1 ≤ Q₁`, `1 ≤ Q₂`, `(N : ℝ) ^ θ_switch = Q₁ * Q₂`, and
`MaynardIIConvolutionExponents ε_loc ν_b (log Q₁ / log x_b) (log Q₂ / log x_b) 0`. -/
theorem eventually_triprimeTopBandBoxes_explicit_split_maynardII
    {θ_switch ε_loc : ℝ}
    (hθ_lo : 54 / 100 ≤ θ_switch) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε_loc) (hε_hi : ε_loc ≤ 1 / 1000) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        let x_b : ℝ := ((triQ₂ N b * triL₂ N b : ℕ) : ℝ)
        let ν_b : ℝ := Real.log (triQ₂ N b : ℝ) / Real.log x_b
        let Q₁ : ℝ := topBandMaynardSplitQ₁ ε_loc N b
        let Q₂ : ℝ := topBandMaynardSplitQ₂ θ_switch ε_loc N b
        1 ≤ Q₁ ∧ 1 ≤ Q₂ ∧ (N : ℝ) ^ θ_switch = Q₁ * Q₂ ∧
          Real.log Q₁ / Real.log x_b = ν_b - 2 * ε_loc ∧
          Real.log Q₂ / Real.log x_b =
            (Real.log ((N : ℝ) ^ θ_switch) / Real.log x_b) - ν_b + 2 * ε_loc ∧
          MaynardIIConvolutionExponents ε_loc ν_b
            (Real.log Q₁ / Real.log x_b) (Real.log Q₂ / Real.log x_b) 0 := by
  have hrpow27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4, hrpow27.eventually_ge_atTop 2,
    eventually_triprimeTopBandBoxes_localScale_maynardII_doubleFactorable
      hθ_lo hθ_hi hε_pos hε_hi]
    with N hN4 hN27 hmay_all b hb
  dsimp only
  rcases hmay_all b hb with ⟨hxb_lo, _, _, _, _, hmay⟩
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set x_b : ℝ := ((triQ₂ N b * triL₂ N b : ℕ) : ℝ)
  set ν_b : ℝ := Real.log (triQ₂ N b : ℝ) / Real.log x_b
  set θ_b : ℝ := Real.log ((N : ℝ) ^ θ_switch) / Real.log x_b
  set Q₁ : ℝ := topBandMaynardSplitQ₁ ε_loc N b
  set Q₂ : ℝ := topBandMaynardSplitQ₂ θ_switch ε_loc N b
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hxb_gt1 : (1 : ℝ) < x_b :=
    lt_of_lt_of_le (Real.one_lt_rpow hN_gt1 (by norm_num : (0 : ℝ) < 99 / 100)) hxb_lo.le
  have hxb_pos : (0 : ℝ) < x_b := lt_trans zero_lt_one hxb_gt1
  have hlog_xb_pos : (0 : ℝ) < Real.log x_b := Real.log_pos hxb_gt1
  have hz_ge2 : 2 ≤ z := Nat.le_floor hN27
  have hQ₂_nat_ge2 : 2 ≤ triQ₂ N b := le_trans hz_ge2 (Finset.mem_filter.mp hb).2.1
  have htriQ_pos : (0 : ℝ) < (triQ₂ N b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ₁_pos : 0 < Q₁ := by
    dsimp [Q₁, topBandMaynardSplitQ₁]
    exact mul_pos htriQ_pos (Real.rpow_pos_of_pos hxb_pos _)
  have hNθ_pos : (0 : ℝ) < (N : ℝ) ^ θ_switch := Real.rpow_pos_of_pos hN_pos _
  have hQ₂_pos : 0 < Q₂ := by
    dsimp [Q₂, topBandMaynardSplitQ₂]
    exact div_pos hNθ_pos hQ₁_pos
  have hprod : (N : ℝ) ^ θ_switch = Q₁ * Q₂ := by
    dsimp [Q₂, topBandMaynardSplitQ₂]
    exact (mul_div_cancel₀ _ hQ₁_pos.ne').symm
  have hq₁_eq : Real.log Q₁ / Real.log x_b = ν_b - 2 * ε_loc := by
    dsimp [Q₁, topBandMaynardSplitQ₁]
    rw [Real.log_mul htriQ_pos.ne' (Real.rpow_pos_of_pos hxb_pos _).ne',
      Real.log_rpow hxb_pos, add_div, mul_div_cancel_right₀ _ hlog_xb_pos.ne']
    dsimp [ν_b]; ring
  have hq₂_eq : Real.log Q₂ / Real.log x_b = θ_b - ν_b + 2 * ε_loc := by
    dsimp [Q₂, topBandMaynardSplitQ₂]
    rw [Real.log_div hNθ_pos.ne' hQ₁_pos.ne', sub_div, hq₁_eq]
    dsimp [θ_b]; ring
  have hQ₁_ge1 : 1 ≤ Q₁ := by
    have hq₁_nn : 0 ≤ Real.log Q₁ / Real.log x_b := hq₁_eq ▸ hmay.1
    have hlog_nn : 0 ≤ Real.log Q₁ := by
      have := mul_nonneg hq₁_nn hlog_xb_pos.le
      rwa [div_mul_cancel₀ _ hlog_xb_pos.ne'] at this
    rw [← Real.exp_log hQ₁_pos]
    exact Real.one_le_exp hlog_nn
  have hQ₂_ge1 : 1 ≤ Q₂ := by
    have hq₂_nn : 0 ≤ Real.log Q₂ / Real.log x_b := hq₂_eq ▸ hmay.2.1
    have hlog_nn : 0 ≤ Real.log Q₂ := by
      have := mul_nonneg hq₂_nn hlog_xb_pos.le
      rwa [div_mul_cancel₀ _ hlog_xb_pos.ne'] at this
    rw [← Real.exp_log hQ₂_pos]
    exact Real.one_le_exp hlog_nn
  refine ⟨hQ₁_ge1, hQ₂_ge1, hprod, hq₁_eq, hq₂_eq, ?_⟩
  rwa [hq₁_eq, hq₂_eq]

/-- **Box-Adaptive Per-Convolution Discrepancy Transfer for `IsOddSplitWellFactorable J`**:
Choosing an independent factorization `Q = Q₁ b * Q₂ b` (`1 ≤ Q₁ b`, `1 ≤ Q₂ b`) on each box
`b ∈ B`, any `IsOddSplitWellFactorable J Q lam` weight expands on box `b` into `J` odd bounded
convolutions at scale `(Q₁ b, Q₂ b)`, transferring single-convolution per-box bounds `E_box b`
with factor `(J : ℝ)`:
`|∑_{d=1}^{D_max} lam d * ∑_{b ∈ B} disc b d| ≤ (J : ℝ) * ∑_{b ∈ B} E_box b`. -/
theorem abs_topBandDiscrepancy_le_of_isOddSplitWellFactorable
    {J D_max : ℕ} {Q : ℝ} {lam : ℕ → ℝ}
    (hwf : IsOddSplitWellFactorable J Q lam)
    (B : Finset ℕ) (disc : ℕ → ℕ → ℝ)
    (Q₁ Q₂ E_box : ℕ → ℝ)
    (hsplit : ∀ b ∈ B, 1 ≤ Q₁ b ∧ 1 ≤ Q₂ b ∧ Q = Q₁ b * Q₂ b)
    (hconv_bd : ∀ b ∈ B, ∀ α β : ℕ → ℝ,
      IsOddBoundedConvolution (Q₁ b) (Q₂ b) α β →
        |∑ d ∈ Finset.Icc 1 D_max,
          (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) * disc b d| ≤ E_box b) :
    |∑ d ∈ Finset.Icc 1 D_max, lam d * ∑ b ∈ B, disc b d| ≤
      (J : ℝ) * ∑ b ∈ B, E_box b := by
  have hswap :
      (∑ d ∈ Finset.Icc 1 D_max, lam d * ∑ b ∈ B, disc b d) =
        ∑ b ∈ B, ∑ d ∈ Finset.Icc 1 D_max, lam d * disc b d := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hper_box : ∀ b ∈ B,
      |∑ d ∈ Finset.Icc 1 D_max, lam d * disc b d| ≤ (J : ℝ) * E_box b := by
    intro b hb
    rcases hsplit b hb with ⟨h1, h2, hprod⟩
    rcases hwf.2 (Q₁ b) (Q₂ b) h1 h2 hprod with ⟨α, β, hαβ, hrep⟩
    have hrew :
        (∑ d ∈ Finset.Icc 1 D_max, lam d * disc b d) =
          ∑ j : Fin J, ∑ d ∈ Finset.Icc 1 D_max,
            (∑ mn ∈ d.divisorsAntidiagonal, α j mn.1 * β j mn.2) * disc b d := by
      have hd_eq : ∀ d ∈ Finset.Icc 1 D_max,
          lam d * disc b d =
            ∑ j : Fin J,
              (∑ mn ∈ d.divisorsAntidiagonal, α j mn.1 * β j mn.2) * disc b d := by
        intro d hd
        rw [hrep d (Finset.mem_Icc.mp hd).1, Finset.sum_mul]
      rw [Finset.sum_congr rfl hd_eq]
      exact Finset.sum_comm
    rw [hrew]
    calc
      |∑ j : Fin J, ∑ d ∈ Finset.Icc 1 D_max,
          (∑ mn ∈ d.divisorsAntidiagonal, α j mn.1 * β j mn.2) * disc b d|
          ≤ ∑ j : Fin J,
              |∑ d ∈ Finset.Icc 1 D_max,
                (∑ mn ∈ d.divisorsAntidiagonal, α j mn.1 * β j mn.2) * disc b d| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin J, E_box b :=
            Finset.sum_le_sum fun j _ => hconv_bd b hb (α j) (β j) (hαβ j)
      _ = (J : ℝ) * E_box b := by simp
  calc
    |∑ b ∈ B, ∑ d ∈ Finset.Icc 1 D_max, lam d * disc b d|
        ≤ ∑ b ∈ B, |∑ d ∈ Finset.Icc 1 D_max, lam d * disc b d| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ B, (J : ℝ) * E_box b := Finset.sum_le_sum hper_box
    _ = (J : ℝ) * ∑ b ∈ B, E_box b := (Finset.mul_sum _ _ _).symm

/-! ### Part 4: Upgraded Master Theorem With `IsOddSplitWellFactorable` & Box-Adaptive Splits -/

/-- **Upgraded Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$) With Split-Dependent
Well-Factorability (`IsOddSplitWellFactorable J`, Exact Maynard II Section 9 Quantifier Order),
Box-Adaptive Proposition 8.2 Convolution Splits, and Weighted 2-Point Mean-Square Dispersion**:
Replaces `IsOddWellFactorableSum J` by the strictly weaker `IsOddSplitWellFactorable J`
(`∀ Q₁ Q₂` outside `∃ α β : Fin J → ℕ → ℝ`) and gates the top-band triprime discrepancy by
single odd bounded convolutions `(α * β)` at each box `b`'s certified local-scale Maynard-II split
`(topBandMaynardSplitQ₁ ε N b, topBandMaynardSplitQ₂ θ_switch ε N b)`. -/
theorem twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices
    {C₂ C_BV C_ms θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ) (E_box_conv : ℕ → ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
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
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            E_box_conv N b) ∧
      weightedLongInnerTwoPointSqSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N +
          (J : ℝ) * ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, E_box_conv N b)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 2] with N hN
    exact Nat.le_floor hN
  have hev_split := eventually_triprimeTopBandBoxes_explicit_split_maynardII
    (by linarith : 54 / 100 ≤ θ_switch) hθ_hi hε_pos hε_hi
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 2000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hev_typeI := vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 2000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv_liouville
  have hev_tri_unc := eventually_triprimeShortPrimeUncovered_card_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_tri_sub := eventually_triprimeSubTopBoxes_triples_card_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num) Dfn Dfn
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_np := eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_slices := eventually_subBV_shiftedPrimeSum_eq_roughPartSlices
  have hCd : (0 : ℝ) ≤ (2 : ℝ) ^ 19 := pow_nonneg zero_le_two 19
  have hCl : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ 18 :=
    mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)
  have hCunc : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ 18 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_subBVFineBoxes_mass,
      eventually_subBVFineBoxes_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
    calc
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ subBVFineBoxes N, ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            simp only [Nat.sub_zero]
            calc (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
                ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
                    ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
                    ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        (concreteU₂ N b : ℝ) ≤ (1 : ℝ) * ((concreteU₂ N b - 0 : ℕ) : ℝ) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
        1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧ subBVCutoff N ≤ N ∧ 1 ≤ subBVCutoff N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVCutoff_UV₀]
      with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd zero_le_one) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    (1 + 2 * 9) subBVFineBoxes (fun _ _ => 0) concreteU₂ concreteV₁ concreteV₂
    hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ zero_le_one hCd hCl (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    1 9 Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ eventually_subBVFineBoxes_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (10 / 100 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2000)
    Dfn Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hU₀_geom eventually_subBVFineBoxes_cover
  have hev_wdisp := eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq
  have hev_wbud := eventually_weightedTwoPointBudget_lt
    (C₂ := C₂) (C_avg := C_ms) (ε₀ := (1 / 2000 : ℝ)) hC₂ hCms (by norm_num)
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := C₂)
    (by norm_num) (by norm_num) hC₂ ?_
  have hev_all :=
    (Filter.eventually_ge_atTop 2).and
    (hev_split.and
    (hev_D2.and
    (eventually_subBVCutoff_UV₀.and
    (eventually_subBVFineBoxes_tiling.and
    (hev_pp.and
    (hev_typeI.and
    (hev_tri_unc.and
    (hev_tri_sub.and
    (hev_m1.and
    (hev_np.and
    (hev_slices.and
    (hev_diag.and
    (hev_logDisc.and
    (hev_unc.and
    (hev_wdisp.and hev_wbud)))))))))))))))
  refine (hfreq.and_eventually hev_all).mono ?_
  intro N ⟨⟨hDs_lo, hDs_hi, hwf_split, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hw2sq, hbud⟩,
    ⟨hN2, hsplitN, hD2_N, ⟨hU₀1, hU₀D, hV₀1, _⟩, ⟨hbox_sub, hbox_disj⟩,
      hpp_lt, htypeI_lt, htri_unc_lt, htri_sub_lt, ⟨_, hm1_lt⟩, hnp_lt, hslice_eq,
      hdiag_lt_raw, hlog_lt, hunc_lt, hwdisp_le, hwbud_lt⟩⟩
  have hdiag_lt :
      (∑ b ∈ subBVFineBoxes N,
        4 * Real.sqrt ((R_scale (10 / 100) N : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) <
        (1 / 2000 : ℝ) * twinSieveScale C₂ N := by
    simpa using hdiag_lt_raw
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hDs_ge1_r : (1 : ℝ) ≤ (D_switch N : ℝ) :=
    (Real.one_le_rpow hN1_r (by linarith : 0 ≤ θ_switch - ε)).trans hDs_lo
  have hDs1 : 1 ≤ D_switch N := Nat.one_le_cast.mp hDs_ge1_r
  have hDs_le_fl : D_switch N ≤ ⌊(N : ℝ) ^ θ_switch⌋₊ := Nat.le_floor hDs_hi
  have hwf_lift : IsOddSplitWellFactorable J ((N : ℝ) ^ θ_switch) (lamPlus N) :=
    hwf_split.mono hDs_ge1_r hDs_hi
  have hrem_eq :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) =
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) := by
    refine Finset.sum_subset
      (Finset.Icc_subset_Icc_right hDs_le_fl) fun d hd hnot => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hgt_nat : D_switch N < d := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
    have hzero : lamPlus N d = 0 :=
      hwf_split.support_or_even_zero d (Or.inr (Or.inl (Nat.cast_lt.mpr hgt_nat)))
    rw [hzero, zero_mul]
  let E_rem_sum : ℝ :=
    ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N, E_box_conv N b
  have hrem_hi :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes (Dfn N) (Dfn N) N,
            triprimeShortPrimeDiscrepancy (Dfn N) N b d) ≤
        (J : ℝ) * E_rem_sum := by
    rw [hrem_eq]
    refine (le_abs_self _).trans ?_
    refine abs_topBandDiscrepancy_le_of_isOddSplitWellFactorable hwf_lift
      (triprimeTopBandBoxes (Dfn N) (Dfn N) N)
      (triprimeShortPrimeDiscrepancy (Dfn N) N)
      (topBandMaynardSplitQ₁ ε N) (topBandMaynardSplitQ₂ θ_switch ε N)
      (E_box_conv N) ?_ ?_
    · intro b hb
      rcases hsplitN b hb with ⟨h1, h2, hprod, _, _, _⟩
      exact ⟨h1, h2, hprod⟩
    · intro b hb α β hconv
      exact hbfi b hb α β hconv
  have hT_dec := siftedTriprimeShifts_card_le_topBandMain_add_discrepancy
    (z := Dfn N) (D := Dfn N) (N := N) (by omega : 1 ≤ Dfn N) hDs1 (lamPlus N) hlam_nn hlam_pr
  have hT_hi :
      ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N +
          (2 / (θ_switch - ε)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale C₂ N +
          E_switch_main N + (J : ℝ) * E_rem_sum := by
    dsimp [Dfn, E_rem_sum] at htri_unc_lt htri_sub_lt hsw_main hrem_hi hT_dec ⊢
    linarith only [hT_dec, htri_unc_lt, htri_sub_lt, hsw_main, hrem_hi]
  have htypeII_box_hi :
      vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N := by
    have hL_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg hN1_r)
    have hCms_nn : (0 : ℝ) ≤ C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by positivity
    have hN_div_nn : (0 : ℝ) ≤ (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by positivity
    have hmono_w :
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (2 * weightedLongInnerTwoPointSqSum (Dfn N) (R_scale (10 / 100) N) N +
                (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) ≤
        4 * Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 *
            Real.sqrt (Real.sqrt
              (4 * (C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21) +
                2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
      dsimp [Dfn] at hw2sq ⊢
      have : 2 * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 =
          (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 + (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 := by ring
      linarith only [hw2sq, hCms_nn, hN_div_nn, this]
    have h1 := (le_abs_self _).trans hwdisp_le
    dsimp [Dfn] at h1 hmono_w hdiag_lt hwbud_lt ⊢
    linarith only [h1, hmono_w, hdiag_lt, hwbud_lt]
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale (10 / 100) N) (subBVCutoff N) (subBVCutoff N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (subBVFineBoxes N)
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_sub hbox_disj
  have hcollar := oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    (Dfn N) (Dfn N) N (one_le_R_scale (10 / 100) N)
  have hregII_split := crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
    (Dfn N) N (one_le_R_scale (10 / 100) N) (by omega : 1 ≤ Dfn N)
  have hregII_hi :
      crossingCollarRegimeIISum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
        E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_rem_sum) ≤
      (3 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hregII_split]
    dsimp [Dfn, E_rem_sum] at hslice_eq hm1_lt hnp_lt hbud ⊢
    rw [hslice_eq]
    have hnp_hi := (le_abs_self _).trans hnp_lt.le
    linarith only [hbud, hm1_lt, hnp_hi]
  have htypeI_hi : vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
      (subBVCutoff N) (subBVCutoff N) (Dfn N) N ≤ (1 / 2000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans htypeI_lt.le
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * (E_switch_main N + (J : ℝ) * E_rem_sum) ≤
        (6 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hcollar]
    dsimp [Dfn] at htypeI_hi htypeII_box_hi hlog_hi hunc_hi hpp_lo hregII_hi ⊢
    linarith only [htypeI_hi, htypeII_box_hi, hlog_hi, hunc_hi, hpp_lo, hregII_hi]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (1 / 1000 : ℝ) * twinSieveScale C₂ N +
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N +
        2 * (E_switch_main N + (J : ℝ) * E_rem_sum) := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith only [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith only [hnet_pos, hε_hi]
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T hliouv_upper ⊢
  linarith only [hcand_hi, h2T, hliouv_upper, hmargin_W]

end TruthMines.TwinPrimeParityBarrier
