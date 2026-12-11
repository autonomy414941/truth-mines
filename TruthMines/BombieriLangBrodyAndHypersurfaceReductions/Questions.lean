/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.BombieriLangBrodyAndHypersurfaceReductions.BrodyChainMetricAndEntireCurveReduction
import TruthMines.BombieriLangBrodyAndHypersurfaceReductions.HypersurfaceAndDivisorialBombieriLangReductions

/-!
# Named Questions and Frontier for Bombieri–Lang, Kobayashi–Brody Chains, and Hypersurface Reductions

This module registers the settled complex-analytic reductions, cross-file Diophantine deductions,
and structural obstructions across Levent Alpöge's December 7, 2026 `BombieriLangConjecture.lean`,
`BombieriLangHypersurface.lean`, and `BombieriLangHeights.lean`, together with the open
Bombieri–Lang conjecture (`AlpogeBombieriLangGeneralTypeConjecture`) in `@[open_question]` format.
-/

set_option autoImplicit false

namespace TruthMines.BombieriLangBrodyAndHypersurfaceReductions

/-! ## 1. Settled questions -/

/-- Settled Question 1: Exact Poincaré step positivity, zero-length projective-ray characterization,
additive concatenation, entire-curve disk-rescaling Brody–Green dichotomy, and projective-line
obstruction for `AlpogeChain` and `AlpogeHyperbolicModulo` (`BombieriLangHeights.lean`). -/
@[open_question, search_keys "vojta-conjecture" "Bombieri-Lang conjecture"]
def KobayashiBrodyChainMetricAndEntireCurveDichotomy : Prop :=
  (∀ {N : ℕ} {S : Set (AlpogeSpace N)} {L : ℝ} {p q : AlpogeSpace N},
      AlpogeChain S L p q → 0 ≤ L) ∧
    (∀ {N : ℕ} {S : Set (AlpogeSpace N)} (p q : AlpogeSpace N),
      AlpogeChain S 0 p q ↔ ∃ c : ℂ, c ≠ 0 ∧ q = c • p) ∧
    (∀ {N : ℕ} {S : Set (AlpogeSpace N)} {L₁ L₂ : ℝ} {p q r : AlpogeSpace N},
      AlpogeChain S L₁ p q → AlpogeChain S L₂ q r → AlpogeChain S (L₁ + L₂) p r) ∧
    (∀ {N : ℕ} {S Δ : Set (AlpogeSpace N)},
      AlpogeHyperbolicModulo S Δ →
      ∀ {f : ℂ → AlpogeSpace N}, Differentiable ℂ f → (∀ z : ℂ, f z ∈ S) →
        (∀ z : ℂ, f z ∈ Δ) ∨ (∀ z w : ℂ, ∀ i j : Fin N, f z i * f w j = f z j * f w i)) ∧
    (∀ {N : ℕ} {S : Set (AlpogeSpace N)},
      AlpogeHyperbolicModulo S ∅ → AlpogeNoEntireCurve S) ∧
    (∀ {N : ℕ} {S Δ : Set (AlpogeSpace N)} (p v : AlpogeSpace N),
      (∀ z : ℂ, p + z • v ∈ S) →
      ∀ {i j : Fin N}, p i * v j ≠ p j * v i →
      ∀ {z₀ : ℂ}, p + z₀ • v ∉ Δ →
        ¬ AlpogeHyperbolicModulo S Δ)

theorem kobayashiBrodyChainMetricAndEntireCurveDichotomy_proved :
    KobayashiBrodyChainMetricAndEntireCurveDichotomy :=
  ⟨fun h => alpogeChain_nonneg h,
   fun p q => alpogeChain_zero_iff_ray p q,
   fun h₁ h₂ => alpogeChain_trans h₁ h₂,
   fun hhyp _ hf hmem => hyperbolicModulo_imp_entireCurve_dichotomy hhyp hf hmem,
   fun hhyp => hyperbolicModulo_empty_imp_noEntireCurve hhyp,
   fun p v hline _ _ hnoncol _ hnotΔ =>
     not_alpogeHyperbolicModulo_of_line_not_in_boundary p v hline hnoncol hnotΔ⟩

/-- Settled Question 2: Two independent non-weakening cross-file deductions of
`BombieriLangConjecture.BombieriLang` from `BombieriLangHypersurface` (`AlpogeSizedDataExist`
combined with either `AlpogeOneHypersurface G` or `AlpogeOneHypersurfaceOver G` for arbitrary
`G : ℕ → ℕ`), curve-dimension simplification of `AlpogeIsDivisorial k 1 O`, and
`AlpogeBigDivisorial` $\implies$ `AlpogeIsGeneralType`. -/
@[open_question, search_keys "vojta-conjecture" "Bombieri-Lang conjecture"]
def BombieriLangHypersurfaceToConjectureDeductions : Prop :=
  (∀ (G : ℕ → ℕ), AlpogeSizedDataExist → AlpogeOneHypersurface G → AlpogeBombieriLang) ∧
    (∀ (G : ℕ → ℕ), AlpogeSizedDataExist → AlpogeOneHypersurfaceOver G → AlpogeBombieriLang) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (O : ValuationSubring K),
      AlpogeIsDivisorial k 1 O ↔ (∀ a : k, algebraMap k K a ∈ O) ∧ O ≠ ⊤) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] {n : ℕ},
      AlpogeHasTrdeg k K n →
      ∀ (m : ℕ) (t : Fin n → K) (f : Fin (n + 1) → K),
        AlpogeBigDivisorial k m t f → AlpogeIsGeneralType k K n)

theorem bombieriLangHypersurfaceToConjectureDeductions_proved :
    BombieriLangHypersurfaceToConjectureDeductions := by
  refine ⟨sizedDataExist_and_oneHypersurface_imp_bombieriLang,
    sizedDataExist_and_oneHypersurfaceOver_imp_bombieriLang, ?_, ?_⟩
  · intro k K _ _ _ O
    exact alpogeIsDivisorial_one_iff k O
  · intro k K _ _ _ n htr m t f hbig
    exact alpogeBigDivisorial_imp_isGeneralType k htr m t f hbig

/-- Settled Question 3: Sharp dimension-`0` point counterexample (`projPointVariety k`, `ℙ⁰_k`)
demonstrating necessity of `0 < n` in `AlpogeBombieriLang` (`AlpogeIsGeneralType` holds vacuously
at `n = 0` while `PointsNotDense F` fails for every extension `F / k`), together with the
all-weight (`∀ m : ℕ`) genus-`0` obstruction to `AlpogeBigDivisorial ℚ m ![RatFunc.X] f` on
`RatFunc ℚ` via Kähler derivation contraction at all finite places and `inftyValuation`. -/
@[open_question, search_keys "vojta-conjecture" "Bombieri-Lang conjecture"]
def BombieriLangDimensionZeroNecessityAndGenusZeroAllWeightsBarrier : Prop :=
  (∀ (k : Type) [Field k],
      (projPointVariety k).functionField = ⊥ ∧
        (∀ O : ValuationSubring (projPointVariety k).functionField,
          ¬ AlpogeIsDivisorial k 0 O) ∧
        AlpogeIsGeneralType k (projPointVariety k).functionField 0 ∧
        ∀ (F : Type) [Field F] [Algebra k F],
          ¬ (projPointVariety k).PointsNotDense F) ∧
    (∀ (m : ℕ) (f : Fin 2 → RatFunc ℚ),
      ¬ AlpogeBigDivisorial ℚ m ![(RatFunc.X : RatFunc ℚ)] f)

theorem bombieriLangDimensionZeroNecessityAndGenusZeroAllWeightsBarrier_proved :
    BombieriLangDimensionZeroNecessityAndGenusZeroAllWeightsBarrier := by
  refine ⟨?_, not_alpogeBigDivisorial_ratFunc_all_weights⟩
  intro k _
  obtain ⟨h1, h2, h3, h4⟩ := projPointVariety_isGeneralType_zero_and_not_pointsNotDense k
  exact ⟨h1, h2, h3, fun F _ _ => h4 F⟩

/-! ## 2. Open frontier question -/

/-- Open Frontier Question: The Bombieri–Lang Conjecture (`BombieriLangConjecture.BombieriLang`) —
for every projective variety `V` of positive dimension `n > 0` over a number field `k` whose
function field `V.functionField` is of general type (`AlpogeIsGeneralType k V.functionField n`),
the `F`-rational points of `V` are not Zariski-dense (`V.PointsNotDense F`) for every number field
extension `F / k`. -/
@[open_question, search_keys "vojta-conjecture" "Bombieri-Lang conjecture"]
def AlpogeBombieriLangGeneralTypeConjecture : Prop :=
  AlpogeBombieriLang

end TruthMines.BombieriLangBrodyAndHypersurfaceReductions
