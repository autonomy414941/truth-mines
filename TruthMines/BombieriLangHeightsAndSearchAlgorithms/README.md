# Bombieri–Lang Heights, Straight-Line Search Algorithms, and Pair-to-Site Reductions

Pure-kernel Lean 4 (`v4.35.0`) formalization of unconditional non-weakening reductions, Turing-computable search-algorithm collapses, characteristic-zero Jacobian coordinate transfers, and degenerate-boundary obstructions for Levent Alpöge's `BombieriLangHeights` problem suite (from the December 7, 2026 41-statement archive: `http://alpo.ge/statements_only.tar.gz`, mirror `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`).

## Scope & Main Verified Theorems

### 1. `SearchAlgorithmsAndTopLevelCollapse.lean`
- **Straight-line `SearchProcedure` polynomial compiler with certified `Bounded g` bounds**:
  `searchProcToMvPoly` and `searchProcToUnivMvPoly` compile arbitrary loop-free ring procedures (`AlpogeSearchProcedure`: constants, variable `0`, negation, addition, multiplication) into explicit `MvPolynomial` witnesses satisfying `brodyValue_searchProcToMvPoly`, `aeval_searchProcToUnivMvPoly`, `bounded_searchProcToMvPoly`, and `bounded_searchProcToUnivMvPoly`. Consequently, any root `θ : ℂ` of an irreducible `ℚ[X]` output of a search procedure with `procBound p ≤ g` satisfies `AlpogeExceptional θ g` (`exceptional_of_irreducible_searchProc_root`).
- **Weighted-homogeneous cone extraction & boundary monotonicity**:
  under `ℂ`-cone invariance, passing to weighted-homogeneous `(1, …, 1, 0)` components (`homogenizedProcSet`) preserves `AlpogeBounded g` with zero complexity blow-up (`weightedComponent_isForm`), equals `alpogeZerosOf θ (M + 1) G \ {0}` (`zerosAt_homogenizedSet_eq_zerosOf_diff_zero`), and satisfies boundary monotonicity `alpogeHyperbolicModulo_mono_boundary`.
- **Galois root-transport & computable Turing reductions (`ProjectiveHeights.Hyperbolic → SearchHeights.HyperbolicAlgorithm`, `ProjectiveHeights.Hyperbolic → BombieriLangHeights.ExplicitlyComputed`)**:
  combines `exists_complex_embedding_sending_root_to_root` (`σ : F →+* ℂ` sending a rational-point parameter `t : F` to its complex conjugate `θ : ℂ` for an irreducible search-procedure polynomial) with primitive-recursive complexity indexing (`primrec_procBound`, `primrec_hyperbolicSearchIndex`) and `Partrec.rfind` (`partrec_hyperbolicSearchFunction`) to prove `projectiveHyperbolicWith_imp_hyperbolicAlgorithm` and `projectiveHyperbolic_imp_explicitlyComputed`.

### 2. `HeightTransferPairToSiteAndBoundaryBarriers.lean`
- **Top-level three-clause → two-clause equivalence (`bombieriLangHeightsStatement_iff_two_clauses`)**:
  proves `AlpogeBombieriLangHeightsStatement ↔ AlpogeWithForms ∧ AlpogeFromEquations` on the full verbatim two-clause `WithForms` (`ExplicitHeights.Statement ∧ DivisorialModels.LangVojta`) and seven-clause `FromEquations` (`LogarithmicHeights.Statement` plus the four `ProjectiveHeights` clauses and two `SearchHeights` clauses), eliminating `ExplicitlyComputed` unconditionally.
- **Characteristic-zero `PairBounded → Site` Jacobian coordinate transfer**:
  proves `pairBounded_isTranscendenceBasis` (`AlpogePairBounded g P T → IsTranscendenceBasis ℚ (P.x ∘ T)`), `pairCoordMatrix_det_ne_zero` (invertibility of the `P.n × P.n` Jacobian matrix `B_{i,j} = P.D i (P.x (T j))` via `minpoly` separability in characteristic `0`), constructs `siteOfPairBounded` with dual derivation basis `dualDerivationBasis` (`D' i (x (T j)) = δ_{i,j}`), proves `siteOfPairBounded_volume_eq_logJacobian_mul` (`volume u = P.logJacobian u * (B⁻¹).det`), and transfers divisorial forms via `isSection_siteOfPairBounded_of_isDivisorialForm`.
- **Non-weakening `ProjectiveHeights.LevelWith G → DivisorialModels.LangVojtaWith G` deductions & weight-`0` curve vacuity**:
  proves `alpogeCount_nonneg` and `levelWith_imp_langVojtaWith_posWeight` across all dimensions for `0 < m` (without needing `AlpogeQuotOfSize`), proves `isDivisorialForm_zero_weight_dim_one_isIntegral` (via `iInf_valuationSubring_superset`) and `not_isDivisorialForm_zero_weight_indep_dim_one` on curves (`P.n = 1`), and concludes `levelWith_imp_langVojtaWith_dim_one` across all weights `m : ℕ` (`m = 0` included) on curves.
- **Unit-boundary collapse & sharp `ℙ¹_ℚ` (`RatFunc ℚ`) degenerate-boundary barrier**:
  proves `alpogeCount_const_one_eq_zero`, `alpogeBrodyBoundary_const_one_eq_zero`, `logGeneral_const_one_imp_isGeneralType`, `not_alpogeOffBoundary_of_forall_aeval_eq_zero`, and `ratFunc_isLogGeneralType_of_vanishing_boundary` — exhibiting two algebraically independent logarithmic `1`-forms `ω₀ = dX / X` and `ω₁ = d(X - 1) / (X - 1)` on `RatFunc ℚ` (`ℙ¹_ℚ`) that satisfy `AlpogeIsLogGeneralType B d ![1, RatFunc.X] 1` for every degree `d` whenever `∀ j, aeval ![1, RatFunc.X] (B j) = 0`.

### 3. `Questions.lean`
Registers three settled `@[open_question]` suites (`SearchAlgorithmCompilationAndExplicitlyComputedCollapse`, `PairBoundedToSiteJacobianTransferAndLangVojtaDeduction`, `LogarithmicBoundaryPropernessAndRatFuncCollapse`) and the reduced open conjecture `AlpogeBombieriLangHeightsReducedConjecture`.
