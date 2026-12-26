module

public import TruthMines.Results.SprungPositiveSlopeValuations.RootValuesAndContinuants
public import TruthMines.Results.SprungPositiveSlopeValuations.UniformPositiveSlopeValuations
public import TruthMines.Results.SprungPositiveSlopeValuations.CriticalSlopeFiniteInvariant
public import TruthMines.Results.SprungPositiveSlopeValuations.AlgebraicEigenformSignedBridge

/-!
# Headline Theorem: Period-Free Signed `p`-Adic `L`-Pairs and Deterministic Asymptotic
  Cyclotomic Valuations for All-Units Tame-Projected Positive-Slope Weight-Two Cusp Forms

This module exports `headline_sprung_positive_slope_valuations` (`0 sorry`, `0 native_decide`,
standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only), advancing the analytic
and cyclotomic valuation theory of **F. Sprung, *Algebra & Number Theory* 11(4), 885–928 (2017)**
([`doi:10.2140/ant.2017.11.885`](https://doi.org/10.2140/ant.2017.11.885), Remark 1.8,
Example 2.9, Definitions 8.1–8.4, Theorem 8.5, Corollary 8.6, Proposition 8.12, and
Lemmas 8.13–8.16) directly on Mathlib's `CuspForm (CongruenceSubgroup.Gamma0 N) 2` for arbitrary
primes `p ≥ 2` (`¬ p ∣ N`), arbitrary tame Dirichlet characters
`η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ`, and arbitrary positive-slope algebraic-integer Hecke
eigenvalues (`IsIntegral ℤ a_p`, `ι a_p ≠ 0`, `‖ι a_p‖ < 1`), without assuming period rationality
or finite-extension discrete-valuation coefficient rings:

1. **All-units tame-character projection (`p ≥ 2`)**: Replaces `±g^x` parity projection (which only
   covers `(ℤ/p^{c+n}ℤ)ˣ` at `p ∈ {2, 3}`) with the full multiplicative decomposition
   `(ZMod (p ^ canonicalC p))ˣ × ZMod (p ^ n) ≃ (ZMod (p ^ (canonicalC p + n)))ˣ`, so that
   `fullCharacterTwistSum p N f w η (n + 1) u_idx` sums over **every unit** in
   `(ℤ / p^{c(p) + n + 1} ℤ)ˣ` weighted by the multiplicative Dirichlet character
   `fullTwistChar p η (n + 1) u_idx`.
2. **Deterministic asymptotic valuation across all positive slopes**: Whenever at least one
   primitive wild twist `fullCharacterTwistSum p N f w η (m₀ + 1) u₀` is nonzero (a premise
   discharged unconditionally in Lean when `p = 2 ∨ p = 3`), resolves **both** Lemma 8.15's full
   critical-tie matrix-valuation locus (`v = v_p(ι a_p) = p⁻ᵏ / 2` with
   `v₂ = 2 v (1 + p⁻¹ - p⁻²) = p⁻ᵏ (1 + p⁻¹ - p⁻²)`) and its strict sub-regime in Definition 8.3's
   positive-slope sporadic exclusion (written in Sprung's level index `n_S` for roots of order
   `p^{n_S}`, corresponding to `n_S = n + 1` in our `0`-based wild level `n` for roots of order
   `p^{n+1}`: `n_S ≢ k (mod 2)` with `μ^♯ - μ^♭ > v - 2 v / (p³ + p²)` or
   `μ^♯ - μ^♭ = v - 2 v / (p³ + p²) ∧ λ^♯ > λ^♭`, or `n_S ≡ k (mod 2)` with
   `μ^♯ - μ^♭ < 2 v / (p³ + p²) - v` or `μ^♯ - μ^♭ = 2 v / (p³ + p²) - v ∧ λ^♯ ≤ λ^♭`; note that
   e.g. `μ^♯ = μ^♭` lies outside Definition 8.3's positive-slope sporadic exclusion even when both
   matrix equations hold, and Definition 8.3 also has a separate `v = 0` boundary clause
   `μ^♯ = μ^♭ ∧ λ^♯ = λ^♭ + p - 1`) into the single deterministic valuation equality
   `v_p(ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)) = closedFormPairVal p (ι a_p) k ℓ (coeff · V.1) (coeff · V.2) i j n`
   in terms of the unique critical threshold `k`, the explicit tower-independent finite-loss
   invariant `ℓ = offset D k`, and the attained leading indices `(i, j)` for all `n ≥ N₀` and all
   primitive wild frequencies `u_idx ∈ (ℤ/p^{n+1}ℤ)ˣ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open PowerSeries Matrix Filter Topology
open scoped PowerSeries.WithPiTopology BigOperators
open TruthMines.SprungChromaticConjectures
open TruthMines.SprungChromaticConjectures.BoundedKernel
open TruthMines.SprungChromaticConjectures.PeriodLift
open TruthMines.SprungChromaticConjectures.CuspSigned
open CongruenceSubgroup UpperHalfPlane

namespace TruthMines.SprungPositiveSlopeValuations

open CompactAlgebraicIntegerLift StepMatrixToCuspSignedBridge
open ClosedFormAsymptoticValuation AlgebraicEigenformPositiveSlope

private lemma table_closedForm_engine
    {p : ℕ} [Fact p.Prime] {F : Table p ℂ} {a_p : ℂ} {ι : ℂ →+* ℂ_[p]}
    {S : Set ℂ} (hS : S.Finite)
    (hF_span : ∀ n x, F n x ∈ Submodule.span ℤ S)
    (ha_int : IsIntegral ℤ a_p)
    (hdist : HeckeTrace.Distribution p a_p F)
    (ha_nz : ι a_p ≠ 0) (ha_lt : ‖ι a_p‖ < 1) :
    ∃ (V : SeriesPair p) (Λ_per : Set ℂ_[p]),
      IsCompact Λ_per ∧
      InterpolationPos F ι (ι a_p) V ∧
      (∀ U, InterpolationPos F ι (ι a_p) U → U = V) ∧
      (∀ m : ℕ, coeff m V.1 ∈ Λ_per ∧ coeff m V.2 ∈ Λ_per) ∧
      (∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
        UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n
          (fun m ↦ coeff m (-V.1)) (fun m ↦ coeff m (-V.2)) =
            ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) ∧
      ((∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          FrickeInterpolation.dft (F (m₀ + 1)) u₀ ≠ 0) →
        ∃ (k i j N₀ : ℕ) (ℓ : ℝ),
          IsCriticalThreshold p (RootValues.v (ι a_p)) k ∧
          0 ≤ ℓ ∧
          (1 / (p : ℝ) ^ k < 2 * RootValues.v (ι a_p) →
            ℓ = 2 * RootValues.v (ι a_p) - 1 / (p : ℝ) ^ k +
              1 / (((p : ℝ) + 1) * (p : ℝ) ^ k)) ∧
          (∀ Z : SprungStepValuation.Tower p,
            let D := SprungStepValuation.factors Z ha_nz
              (positive_slope_of_norm_lt_one ha_nz ha_lt) (norm_one (α := ℂ_[p]))
            FiniteInvariant.First D k ∧
            FiniteInvariant.offset D k = ℓ ∧
            (ℓ = 0 ↔ ∀ m : ℕ, CriticalDichotomy.Tie D (k + 2 * m))) ∧
          ((fun m ↦ coeff m V.1) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.1) i) ∧
          ((fun m ↦ coeff m V.2) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.2) j) ∧
          ∀ n ≥ N₀, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
            FrickeInterpolation.dft (F (n + 1)) u_idx ≠ 0 ∧
            RootValues.v (ι (FrickeInterpolation.dft (F (n + 1)) u_idx)) =
              closedFormPairVal p (ι a_p) k ℓ
                (fun m ↦ coeff m V.1) (fun m ↦ coeff m V.2) i j n) := by
  let aO : O p := ⟨ι a_p, norm_le_one_of_isIntegral_int ha_int ι⟩
  obtain ⟨d, hd, U, Λ_per, hΛ_compact, hU_data, hΛ_mem⟩ :=
    lift_table_algebraic hS hF_span ha_int hdist ι
  have hI : InterpolationPos F ι (ι a_p) (upPair d U) :=
    (iff_dataPos (F := F) (ι := ι) (a := aO) (U := U) hd).mpr hU_data
  have hP_eval : ∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
      UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n
        (fun m ↦ coeff m (-(upPair d U).1)) (fun m ↦ coeff m (-(upPair d U).2)) =
          ι (FrickeInterpolation.dft (F (n + 1)) u_idx) :=
    fun n u_idx hu ↦ uniformValuationP_eq_dft_of_interpolationPos hI n u_idx hu
  exact ⟨upPair d U, Λ_per, hΛ_compact, hI,
    fun W hW ↦ interpolationPos_unique ha_lt hW hI,
    fun m ↦ ⟨(hΛ_mem m).1, (hΛ_mem m).2.1⟩,
    hP_eval,
    table_closedForm_valuation_law ha_nz ha_lt hΛ_compact hI
      (fun m ↦ (hΛ_mem m).2.2.1) (fun m ↦ (hΛ_mem m).2.2.2) hP_eval⟩

/-- **Headline Theorem (Period-Free Signed `p`-Adic `L`-Pairs and Deterministic Closed-Form
Cyclotomic Valuations for All-Units Tame-Projected Positive-Slope Weight-Two Cusp Forms)**:
for every prime `p`, every level `N` (`[NeZero N]`, `¬ p ∣ N`), every Fricke sign `w ∈ {1, -1}`,
every normalized Fricke weight-2 cusp form `f : CuspForm (CongruenceSubgroup.Gamma0 N) 2`
(`f(-1 / (N z)) = -w N z^2 f(z)`, `coeff 1 (qExpansion 1 f) = 1`, polynomial Fourier growth
`‖coeff m (qExpansion 1 f)‖^8 ≤ C^8 m^5`, and good-prime `T_p` Fourier recurrence with
algebraic-integer eigenvalue `IsIntegral ℤ a_p`), every tame Dirichlet character
`η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ`, and every ring embedding `ι : ℂ →+* ℂ_[p]` at which `a_p`
has positive finite `p`-adic slope (`ι a_p ≠ 0` and `‖ι a_p‖ < 1`):
1. There exists a unique uniformly bounded signed power-series pair `V : ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧`
   interpolating the tame-projected modular-symbol table `tameCuspTable p N f w η`, with all
   coefficients contained in a single compact period subset `Λ_per ⊆ ℂ_[p]`, and at every level
   `n + 1` and primitive wild frequency `u_idx : ZMod (p ^ (n + 1))` (`IsUnit u_idx`),
   `UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n (coeff · (-V.1)) (coeff · (-V.2))`
   equals `ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)` summed over **all** units of
   `ℤ / p^{c(p) + n + 1} ℤ`;
2. When `p = 2 ∨ p = 3`, there exists unconditionally a primitive twist `(m₀, u₀)` (`IsUnit u₀`)
   with `fullCharacterTwistSum p N f w η (m₀ + 1) u₀ ≠ 0`;
3. Whenever at least one primitive twist `fullCharacterTwistSum p N f w η (m₀ + 1) u₀` (`IsUnit u₀`)
   is nonzero, the unique critical slope threshold `k ≥ 1` (`IsCriticalThreshold p (v (ι a_p)) k`),
   the explicit tower-independent finite-loss invariant `ℓ = offset D k ≥ 0`, and the attained first
   norm-maximum indices `(i, j)` of `(V.1, V.2)` determine a single deterministic asymptotic valuation
   `v_p(ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)) = closedFormPairVal p (ι a_p) k ℓ (coeff · V.1) (coeff · V.2) i j n`
   (together with nonvanishing) across all `(p - 1) p^n` primitive wild twists of level `p ^ (n + 1)`
   for all `n ≥ N₀`, covering arbitrary fractional positive slopes, Lemma 8.15's full critical-tie
   matrix locus, and its strict sub-regime in Definition 8.3's positive-slope sporadic exclusion. -/
theorem headline_sprung_positive_slope_valuations
    {p N : ℕ} [Fact p.Prime] [NeZero N] (hN : ¬ p ∣ N)
    {w a_p : ℂ} (hw : FrickeInterpolation.Sign w)
    {f : CuspForm (Gamma0 N) 2} (hf_fricke : FrickeForms.Fricke f w)
    (hf_norm : coeff 1 (qExpansion 1 f) = 1)
    {C : ℝ} (hC_pos : 0 < C)
    (hf_grow : ∀ m : ℕ, m ≠ 0 → ‖coeff m (qExpansion 1 f)‖ ^ 8 ≤ C ^ 8 * (m : ℝ) ^ 5)
    (ha_int : IsIntegral ℤ a_p)
    (hf_hecke : ∀ m : ℕ, m ≠ 0 →
      coeff (p * m) (qExpansion 1 f) =
        a_p * coeff m (qExpansion 1 f) -
          if p ∣ m then (p : ℂ) * coeff (m / p) (qExpansion 1 f) else 0)
    (η : (ZMod (p ^ canonicalC p))ˣ →* ℂˣ)
    (ι : ℂ →+* ℂ_[p]) (ha_nz : ι a_p ≠ 0) (ha_lt : ‖ι a_p‖ < 1) :
    ∃ (V : SeriesPair p) (Λ_per : Set ℂ_[p]),
      IsCompact Λ_per ∧
      InterpolationPos (tameCuspTable p N f w η) ι (ι a_p) V ∧
      (∀ U, InterpolationPos (tameCuspTable p N f w η) ι (ι a_p) U → U = V) ∧
      (∀ m : ℕ, coeff m V.1 ∈ Λ_per ∧ coeff m V.2 ∈ Λ_per) ∧
      (∀ (n : ℕ) (u_idx : ZMod (p ^ (n + 1))), IsUnit u_idx →
        UniformValuation.P (ι a_p) 1 (ι (ZMod.stdAddChar u_idx)) n
          (fun m ↦ coeff m (-V.1)) (fun m ↦ coeff m (-V.2)) =
            ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)) ∧
      ((p = 2 ∨ p = 3) →
        ∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          fullCharacterTwistSum p N f w η (m₀ + 1) u₀ ≠ 0) ∧
      ((∃ (m₀ : ℕ) (u₀ : ZMod (p ^ (m₀ + 1))), IsUnit u₀ ∧
          fullCharacterTwistSum p N f w η (m₀ + 1) u₀ ≠ 0) →
        ∃ (k i j N₀ : ℕ) (ℓ : ℝ),
          IsCriticalThreshold p (RootValues.v (ι a_p)) k ∧
          0 ≤ ℓ ∧
          (1 / (p : ℝ) ^ k < 2 * RootValues.v (ι a_p) →
            ℓ = 2 * RootValues.v (ι a_p) - 1 / (p : ℝ) ^ k +
              1 / (((p : ℝ) + 1) * (p : ℝ) ^ k)) ∧
          (∀ Z : SprungStepValuation.Tower p,
            let D := SprungStepValuation.factors Z ha_nz
              (positive_slope_of_norm_lt_one ha_nz ha_lt) (norm_one (α := ℂ_[p]))
            FiniteInvariant.First D k ∧
            FiniteInvariant.offset D k = ℓ ∧
            (ℓ = 0 ↔ ∀ m : ℕ, CriticalDichotomy.Tie D (k + 2 * m))) ∧
          ((fun m ↦ coeff m V.1) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.1) i) ∧
          ((fun m ↦ coeff m V.2) = 0 ∨ TailEstimate.Leading (fun m ↦ coeff m V.2) j) ∧
          ∀ n ≥ N₀, ∀ u_idx : ZMod (p ^ (n + 1)), IsUnit u_idx →
            fullCharacterTwistSum p N f w η (n + 1) u_idx ≠ 0 ∧
            RootValues.v (ι (fullCharacterTwistSum p N f w η (n + 1) u_idx)) =
              closedFormPairVal p (ι a_p) k ℓ
                (fun m ↦ coeff m V.1) (fun m ↦ coeff m V.2) i j n) := by
  have ha_coeff : SplitSymbol.Coeff (FrickeForms.coeffs f) C :=
    coeff_of_qExpansion_growth hC_pos hf_norm hf_grow
  obtain ⟨S_η, hS_η, hF_span⟩ := tameCuspTable_finite_span hf_fricke ha_coeff hN η
  obtain ⟨V, Λ_per, hΛ_compact, hI, hV_uniq, hΛ_mem, hP_dft, hval_dft⟩ :=
    table_closedForm_engine (F := tameCuspTable p N f w η)
      hS_η hF_span ha_int (tameCuspTable_distribution ha_coeff hN η hf_hecke) ha_nz ha_lt
  refine ⟨V, Λ_per, hΛ_compact, hI, hV_uniq, hΛ_mem,
    fun n u_idx hu ↦ ?_,
    fun hp23 ↦ exists_nonzero_fullCharacterTwistSum_of_two_or_three hp23 hN hw hf_fricke ha_coeff η,
    fun ⟨m₀, u₀, hu₀, hnz₀⟩ ↦ ?_⟩
  · rw [hP_dft n u_idx hu, dft_tameCuspTable_eq_fullCharacterTwistSum]
  · have hdft_nz₀ : FrickeInterpolation.dft (tameCuspTable p N f w η (m₀ + 1)) u₀ ≠ 0 := by
      rwa [dft_tameCuspTable_eq_fullCharacterTwistSum]
    obtain ⟨k, i, j, N₀, ℓ, hcrit, hℓ_nn, hℓ_str, hZ, hV1, hV2, hval⟩ :=
      hval_dft ⟨m₀, u₀, hu₀, hdft_nz₀⟩
    refine ⟨k, i, j, N₀, ℓ, hcrit, hℓ_nn, hℓ_str, hZ, hV1, hV2, fun n hn u_idx hu ↦ ?_⟩
    obtain ⟨hnz_n, hv_n⟩ := hval n hn u_idx hu
    rw [dft_tameCuspTable_eq_fullCharacterTwistSum] at hnz_n hv_n
    exact ⟨hnz_n, hv_n⟩

end TruthMines.SprungPositiveSlopeValuations
end
