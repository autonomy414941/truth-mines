import TruthMines.Frontier
import TruthMines.GoldbachExceptionalAndChenBarriers.CoprimeSieveAndSingularSeries
import TruthMines.GoldbachExceptionalAndChenBarriers.CircleBesselAndParsevalFloor
import TruthMines.GoldbachExceptionalAndChenBarriers.PintzAlthoeferZeroDensityPhase
import TruthMines.GoldbachExceptionalAndChenBarriers.ChenGoldbachModSixAndSieveBarriers

/-!
# Frontier Registry: Binary Goldbach Reductions, Conditional Exponents, and Chen–Sieve Barriers

Registers four settled pure-kernel theorem packages for `goldbach-conjecture`:
1. `GoldbachCoprimeSieveSufficiencyAndSingularSeriesMinima`
2. `GoldbachBesselParsevalAndDisjointMinorArcSquareRootBarrier`
3. `PintzAlthoeferConditionalExponentAndGuthMaynardCrossover`
4. `BinaryChenGoldbachModSixCollapseAndSiegelSieveBarriers`
-/

namespace TruthMines.GoldbachExceptionalAndChenBarriers

/-- **Question 1**: Unconditional Eratosthenes–Goldbach coprime reflection sufficiency criterion,
zero-obstruction primorial divisibility corollary, and strict power-of-`2` global minimization of
the Hardy–Littlewood odd-prime singular-series multiplier. -/
@[open_question, search_keys "binary Goldbach coprime sieve" "Hardy-Littlewood singular series"]
def GoldbachCoprimeSieveSufficiencyAndSingularSeriesMinima : Prop :=
  (∀ N : ℕ, (nonGoldbachCandidatePrimes N).card ≤
      ∑ q ∈ sieveWitnessPrimes N, (2 * N - 3 - q) / (2 * q)) ∧
  (∀ N : ℕ, ∑ q ∈ sieveWitnessPrimes N, (2 * N - 3 - q) / (2 * q) <
      (coprimeCandidatePrimes N).card → IsGoldbachSum (2 * N)) ∧
  (∀ n : ℕ, (1 : ℝ) ≤ localSingularMultiplier n) ∧
  (∀ n : ℕ, localSingularMultiplier n = 1 ↔ oddPrimeDivisors n = ∅) ∧
  (∀ k : ℕ, localSingularMultiplier (2 ^ k) = 1)

theorem goldbachCoprimeSieveSufficiencyAndSingularSeriesMinima_proved :
    GoldbachCoprimeSieveSufficiencyAndSingularSeriesMinima :=
  ⟨goldbach_nonrep_primes_le_sieve_multiples,
   fun _ h => goldbach_of_coprime_prime_count_gt_sieve_bound h,
   one_le_localSingularMultiplier,
   localSingularMultiplier_eq_one_iff,
   localSingularMultiplier_pow_two⟩

/-- **Question 2**: Circle-method proper-prime-power isolation on Goldbach exceptions, Bessel
exceptional-set cardinality bound, dyadic telescoping, and the `√(2 X)` minor-arc floor barrier
under pairwise-disjoint major arcs `2 P^2 < X`. -/
@[open_question, search_keys "Goldbach exceptional set Bessel" "disjoint major arcs minor arc"]
def GoldbachBesselParsevalAndDisjointMinorArcSquareRootBarrier : Prop :=
  (∀ n u v : ℕ, ¬ IsGoldbachSum n → u + v = n →
      IsPrimePowerNat u → IsPrimePowerNat v →
      IsProperPrimePowerNat u ∨ IsProperPrimePowerNat v) ∧
  (∀ (E U : Finset ℕ), E ⊆ U → ∀ (R v : ℕ → ℝ) (M η : ℝ), η ≤ M →
      (∀ n ∈ E, M ≤ |v n|) → (∀ n ∈ E, |R n| ≤ η) →
      (E.card : ℝ) * (M - η) ^ 2 ≤ ∑ n ∈ U, (R n - v n) ^ 2) ∧
  (∀ P X : ℝ, 0 < P → 2 * P ^ 2 < X → Real.sqrt (2 * X) < X / P)

theorem goldbachBesselParsevalAndDisjointMinorArcSquareRootBarrier_proved :
    GoldbachBesselParsevalAndDisjointMinorArcSquareRootBarrier :=
  ⟨fun _ _ _ hex hs hu hv =>
      vonMangoldt_support_on_exception_forces_proper_prime_power hex hs hu hv,
   fun _ _ hEU R v _ _ hηM hv_lo hR_hi =>
      bessel_exceptional_card_bound hEU R v hηM hv_lo hR_hi,
   fun _ _ hP hdisj =>
      disjoint_major_arcs_minor_spike_gt_sqrt_two_mul_sqrt hP hdisj⟩

/-- **Question 3**: Complete pure-kernel verification of Pintz and Althöfer's October 2026
conditional zero-density exponent `g(θ) = θ(5 - 4θ)/(2(2 - θ))` (`arXiv:2610.15559`), including
the `5/16` slope lower bound on `[1/2, 2/3]`, the exact quadratic `(61 - √201) / 80` threshold for
`g(θ) < 11/20`, the `4×` window amplification over total zero counts, and the Guth–Maynard
`σ > 7/10` crossover non-improvement barrier (`D_GM(σ) - D_Ing(σ) ≥ 3/76` on `[1/2, 2/3]`). -/
@[open_question, search_keys "Pintz Althoefer Goldbach exceptional set 7/12" "Guth Maynard zero density"]
def PintzAlthoeferConditionalExponentAndGuthMaynardCrossover : Prop :=
  (mprExceptionalExp (4 / 5) = 3 / 5 ∧ mprExceptionalExp (19 / 24) = 7 / 12) ∧
  (∀ θ₁ θ₂ : ℝ, 1 / 2 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ 2 / 3 →
      5 / 16 * (θ₂ - θ₁) ≤ pintzGoldbachExp θ₂ - pintzGoldbachExp θ₁) ∧
  (pintzGoldbachExp ((61 - Real.sqrt 201) / 80) = 11 / 20 ∧
      ∀ θ : ℝ, 1 / 2 ≤ θ → θ ≤ 2 / 3 →
        (pintzGoldbachExp θ < 11 / 20 ↔ θ < (61 - Real.sqrt 201) / 80)) ∧
  (∀ σ : ℝ, 1 / 2 ≤ σ → σ < 1 →
      (guthMaynardDensity σ < inghamDensity σ ↔ 7 / 10 < σ)) ∧
  (∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 2 / 3 →
      inghamDensity σ + 3 / 76 ≤ guthMaynardDensity σ)

theorem pintzAlthoeferConditionalExponentAndGuthMaynardCrossover_proved :
    PintzAlthoeferConditionalExponentAndGuthMaynardCrossover :=
  ⟨⟨mpr_exponent_transition_and_major_arc_margin.1,
    mpr_exponent_transition_and_major_arc_margin.2.1⟩,
   fun _ _ h1 h12 h2 => pintzGoldbachExp_linear_growth_lower_bound h1 h12 h2,
   ⟨pintzGoldbachExp_benchmarks_and_sub_055.2.2.2.2.2.2.2.1,
    pintzGoldbachExp_benchmarks_and_sub_055.2.2.2.2.2.2.2.2⟩,
   guthMaynard_vs_ingham_crossover_barrier.2.1,
   guthMaynard_vs_ingham_crossover_barrier.2.2⟩

/-- **Question 4**: Grimmelt–Teräväinen binary Chen–Goldbach mod-`6` `P_2 → P_1` parity collapse
(`arXiv:2508.16400v2`), Selberg vector-sieve soundness vs. signed self-convolution false-positive
barrier, and Siegel-zero character negativity with `P`-rough character-projector rescue. -/
@[open_question, search_keys "Grimmelt Teravainen Goldbach two Chen primes" "vector sieve Siegel zero"]
def BinaryChenGoldbachModSixCollapseAndSiegelSieveBarriers : Prop :=
  (∀ p : ℕ, Nat.Prime p → 3 < p → p % 6 = 1 →
      (IsChenPrime p ↔ Nat.Prime ((p + 2) / 3))) ∧
  (∀ p₁ p₂ : ℕ, IsSixRoughShiftChenPrime p₁ → IsSixRoughShiftChenPrime p₂ →
      p₁ % 6 = 5 ∧ p₂ % 6 = 5 ∧ (p₁ + p₂) % 6 = 4) ∧
  (∀ N : ℕ, 2 ≤ N → ∀ M : ℝ, 0 < M →
      ∃ F ω : ℕ → ℝ, (∀ n, 0 ≤ F n) ∧ (∀ n, ω n ≤ F n) ∧
        M ≤ ∑ n ∈ Finset.range (2 * N + 1), ω n ∧
        ∑ k ∈ Finset.range 3, F k * F (2 - k) = 0 ∧
        0 < ∑ k ∈ Finset.range 3, ω k * ω (2 - k)) ∧
  (∀ c₁ c₂ : ℝ, 0 < c₂ → c₂ < c₁ →
      (∀ η : ℝ, siegelChenModel c₁ c₂ η 1 (-1) < 0 ↔ (c₁ - c₂) / (c₁ + c₂) < η) ∧
      (∀ η χ₀ χ₂ : ℝ, 0 ≤ η → η < 1 → (χ₀ = 1 ∨ χ₀ = -1) → (χ₂ = 1 ∨ χ₂ = -1) →
        0 ≤ siegelProjMinus χ₀ * siegelChenModel c₁ c₂ η χ₀ χ₂ ∧
          0 ≤ siegelProjPlusPlus χ₀ χ₂ * siegelChenModel c₁ c₂ η χ₀ χ₂))

theorem binaryChenGoldbachModSixCollapseAndSiegelSieveBarriers_proved :
    BinaryChenGoldbachModSixCollapseAndSiegelSieveBarriers :=
  ⟨fun _ hp h3 hm => chenPrime_mod_six_eq_one_iff_prime_quotient hp h3 hm,
   fun _ _ h1 h2 => rough_chen_pair_unique_mod_six_eq_four h1 h2,
   signed_sieve_self_convolution_false_positive_barrier,
   fun _ _ hc₂ hc₁₂ =>
     ⟨(siegel_chen_model_negativity_and_rough_projector_rescue hc₂ hc₁₂).1,
      (siegel_chen_model_negativity_and_rough_projector_rescue hc₂ hc₁₂).2.1⟩⟩

end TruthMines.GoldbachExceptionalAndChenBarriers
