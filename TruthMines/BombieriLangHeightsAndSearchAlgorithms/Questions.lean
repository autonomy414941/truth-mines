import TruthMines.Frontier
import TruthMines.BombieriLangHeightsAndSearchAlgorithms.HeightTransferPairToSiteAndBoundaryBarriers

set_option autoImplicit false

/-!
# Frontier Registry — Bombieri–Lang Heights, Search Algorithms, and Pair-to-Site Reductions

Registers three settled structural reduction / barrier suites and the reduced two-clause open
conjecture for Levent Alpöge's `BombieriLangHeights` hierarchy (December 7, 2026 41-statement
archive).
-/

namespace TruthMines.BombieriLangHeightsAndSearchAlgorithms

/-- **Settled Suite 1 — Straight-Line `SearchProcedure` Compilation, Computable Turing Reduction,
and Top-Level Three-Clause Collapse**:
1. Straight-line `AlpogeSearchProcedure` ASTs compile into bounded `MvPolynomial (Fin 1) ℤ`
   annihilators (`aeval_searchProcToUnivMvPoly`, `bounded_searchProcToUnivMvPoly`), certifying
   `AlpogeExceptional g ![t]` for every root `t : F` of an irreducible `ℚ[X]` output of complexity
   `procBound w ≤ g`;
2. Complex cone invariance preserves `alpogeZerosOf` on non-zero tuples under weighted
   homogenization (`zerosAt_homogenizedSet_eq_zerosOf_diff_zero`) and `AlpogeHyperbolicModulo`
   is monotone in its exceptional boundary (`alpogeHyperbolicModulo_mono_boundary`);
3. `(Computable G₀ ∧ AlpogeProjectiveHyperbolicWith G₀) → AlpogeHyperbolicAlgorithm`,
   `AlpogeProjectiveHyperbolic → AlpogeExplicitlyComputed`, and the full three-clause
   `BombieriLangHeights.Statement` collapses unconditionally to the two-clause conjunction
   `AlpogeWithForms ∧ AlpogeFromEquations` (`bombieriLangHeightsStatement_iff_two_clauses`). -/
@[open_question, search_keys "BombieriLangHeights" "SearchProcedure" "HyperbolicAlgorithm" "ExplicitlyComputed" "Alpoge"]
def SearchAlgorithmCompilationAndExplicitlyComputedCollapse : Prop :=
  (∀ {F : Type} [CommRing F] {w : AlpogeSearchProcedure},
      Irreducible (alpogeSearchVal (fun _ => (Polynomial.X : Polynomial ℚ)) w) →
      ∀ {t : F}, alpogeSearchVal (fun _ => t) w = 0 →
      ∀ {g : ℕ}, procBound w ≤ g → AlpogeExceptional g ![t]) ∧
  (∀ {M : ℕ} (θ : ℂ) (G : List AlpogeSearchProcedure),
      (∀ c : ℂ, ∀ y ∈ alpogeZerosOf θ (M + 1) G, c • y ∈ alpogeZerosOf θ (M + 1) G) →
      alpogeZerosAt θ (homogenizedProcSet M G) = alpogeZerosOf θ (M + 1) G \ {0}) ∧
  (∀ {G₀ : ℕ → ℕ}, Computable G₀ → AlpogeProjectiveHyperbolicWith G₀ →
      AlpogeHyperbolicAlgorithm) ∧
  (AlpogeProjectiveHyperbolic → AlpogeExplicitlyComputed) ∧
  (AlpogeBombieriLangHeightsStatement ↔ AlpogeWithForms ∧ AlpogeFromEquations)

/-- Proof settling `SearchAlgorithmCompilationAndExplicitlyComputedCollapse`. -/
theorem searchAlgorithmCompilationAndExplicitlyComputedCollapse_holds :
    SearchAlgorithmCompilationAndExplicitlyComputedCollapse := by
  exact ⟨exceptional_of_irreducible_searchProc_root,
    zerosAt_homogenizedSet_eq_zerosOf_diff_zero,
    projectiveHyperbolicWith_imp_hyperbolicAlgorithm,
    projectiveHyperbolic_imp_explicitlyComputed,
    bombieriLangHeightsStatement_iff_two_clauses⟩

/-- **Settled Suite 2 — Characteristic-Zero `PairBounded → Site` Jacobian Transfer and
Unconditional `LevelWith → LangVojtaWith` Deductions**:
1. Every `AlpogePairBounded g P T` witness yields a transcendence basis `P.x ∘ T` of `P.K / ℚ`
   with invertible Jacobian coordinate matrix `pairCoordMatrix P T`, inducing an `AlpogeSite P.M`
   with `volume u = P.logJacobian u * (pairCoordMatrix P T)⁻¹.det` and transferring every
   `AlpogeIsDivisorialForm P m 0 f` to a divisorial `IsSection` of weight `(m, 0)`;
2. For every growth schedule `G : ℕ → ℕ`, `AlpogeProjectiveLevelWith G` unconditionally implies
   `AlpogeLangVojtaPosWeightWith G` (`0 < m`) across all dimensions `P.n` without needing
   `AlpogeQuotOfSize`;
3. On curves (`P.n = 1`), weight-`0` divisorial forms are integral over `ℚ`, algebraic
   independence of weight-`0` ratios is impossible, and `AlpogeProjectiveLevelWith G` implies
   `AlpogeLangVojtaCurveWith G` across all weights `m : ℕ` (`m = 0` included). -/
@[open_question, search_keys "BombieriLangHeights" "PairBounded" "IsDivisorialForm" "LangVojtaWith" "LevelWith"]
def PairBoundedToSiteJacobianTransferAndLangVojtaDeduction : Prop :=
  (∀ {g m : ℕ} {P : AlpogeAbcPair} {T : Fin P.n → Fin (P.M + 1)}
      (hPair : AlpogePairBounded g P T) (f : P.K),
      AlpogeIsDivisorialForm P m 0 f →
      IsTranscendenceBasis ℚ (P.x ∘ T) ∧
      (pairCoordMatrix P T).det ≠ 0 ∧
      (siteOfPairBounded hPair).IsSection P.g m 0 (((pairCoordMatrix P T)⁻¹.det) ^ m * f)) ∧
  (∀ {G : ℕ → ℕ}, AlpogeProjectiveLevelWith G → AlpogeLangVojtaPosWeightWith G) ∧
  (∀ {P : AlpogeAbcPair}, P.n = 1 → ∀ (f : Fin (P.n + 1) → P.K),
      (∀ i, AlpogeIsDivisorialForm P 0 0 (f i)) →
      ¬ AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0)) ∧
  (∀ {G : ℕ → ℕ}, AlpogeProjectiveLevelWith G → AlpogeLangVojtaCurveWith G)

/-- Proof settling `PairBoundedToSiteJacobianTransferAndLangVojtaDeduction`. -/
theorem pairBoundedToSiteJacobianTransferAndLangVojtaDeduction_holds :
    PairBoundedToSiteJacobianTransferAndLangVojtaDeduction := by
  exact ⟨fun hPair _ hf =>
      ⟨pairBounded_isTranscendenceBasis hPair,
       pairCoordMatrix_det_ne_zero hPair,
       isSection_siteOfPairBounded_of_isDivisorialForm hPair hf⟩,
    levelWith_imp_langVojtaWith_posWeight,
    not_isDivisorialForm_zero_weight_indep_dim_one,
    levelWith_imp_langVojtaWith_dim_one⟩

/-- **Settled Suite 3 — Unit-Boundary Collapse and Sharp `ℙ¹_ℚ` (`RatFunc ℚ`) Degenerate-Boundary
Barrier for `IsLogGeneralType`**:
1. At the constant unit boundary `B = ![1]` and degree `0`, `alpogeCount` and
   `alpogeBrodyBoundary` vanish identically and `AlpogeLogGeneral X (![1]) 0` implies
   `AlpogeIsGeneralType ℚ X.K X.n`;
2. Whenever `∀ j, aeval x (g j) = 0` and `x 0 = 1`, `AlpogeOffBoundary g d x O` fails at every
   valuation subring `O`;
3. Without the boundary properness guard `∃ j, aeval X.x (B j) ≠ 0`, `ℙ¹_ℚ` (`K = RatFunc ℚ`)
   satisfies `AlpogeIsLogGeneralType B d (![1, RatFunc.X]) 1` for every degree `d : ℕ` via
   `ω₀ = dX / X` and `ω₁ = d(X - 1) / (X - 1)`, proving strict necessity of the properness guard
   in `LogGeneralWith` and `ProjectiveHeights.LevelWith`. -/
@[open_question, search_keys "BombieriLangHeights" "LogarithmicHeights" "IsLogGeneralType" "OffBoundary" "RatFunc"]
def LogarithmicBoundaryPropernessAndRatFuncCollapse : Prop :=
  (∀ {M : ℕ} (X : AlpogeSite M),
      AlpogeLogGeneral X (![(1 : MvPolynomial (Fin (M + 1)) ℤ)]) 0 →
      AlpogeIsGeneralType ℚ X.K X.n) ∧
  (∀ {k K : Type} [Field k] [Field K] [Algebra k K]
      {M s : ℕ} (g : Fin s → MvPolynomial (Fin (M + 1)) k) (d : ℕ)
      (x : Fin (M + 1) → K),
      x 0 = 1 → (∀ j : Fin s, MvPolynomial.aeval x (g j) = 0) →
      ∀ O : ValuationSubring K, ¬ AlpogeOffBoundary g d x O) ∧
  (∀ {s : ℕ} (B : Fin s → MvPolynomial (Fin 2) ℚ) (d : ℕ),
      (∀ j : Fin s, MvPolynomial.aeval (![(1 : RatFunc ℚ), RatFunc.X]) (B j) = 0) →
      AlpogeIsLogGeneralType B d (![(1 : RatFunc ℚ), RatFunc.X]) 1)

/-- Proof settling `LogarithmicBoundaryPropernessAndRatFuncCollapse`. -/
theorem logarithmicBoundaryPropernessAndRatFuncCollapse_holds :
    LogarithmicBoundaryPropernessAndRatFuncCollapse := by
  exact ⟨logGeneral_const_one_imp_isGeneralType,
    not_alpogeOffBoundary_of_forall_aeval_eq_zero,
    ratFunc_isLogGeneralType_of_vanishing_boundary⟩

/-- **Open Reduced Frontier Target — Two-Clause Effective Bombieri–Lang & Log-Vojta Height
Conjecture (`AlpogeWithForms ∧ AlpogeFromEquations`)**:
by `bombieriLangHeightsStatement_iff_two_clauses`, Levent Alpöge's three-clause
`BombieriLangHeights.Statement` (`WithForms ∧ FromEquations ∧ ExplicitlyComputed`) is
unconditionally equivalent to this two-clause effective height hierarchy. -/
@[open_question, search_keys "BombieriLangHeights" "WithForms" "FromEquations" "ProjectiveHeights" "Alpoge"]
def AlpogeBombieriLangHeightsReducedConjecture : Prop :=
  AlpogeWithForms ∧ AlpogeFromEquations

end TruthMines.BombieriLangHeightsAndSearchAlgorithms
