---
status: active
related: [vojta-conjecture, effective-mordell-conjecture, abc-conjecture]
---

# Bombieri–Lang Heights, Straight-Line Search Algorithms, and Pair-to-Site Reductions

Checked on 2026-12-11 against Levent Alpöge's December 7, 2026 41-statement archive (`BombieriLangHeights.lean` in `http://alpo.ge/statements_only.tar.gz`, mirror `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`) and prior-art venues via `tools/check_prior_art.py`.

Alpöge's `BombieriLangHeights.Statement` (`BombieriLangHeights.lean`, lines 412–426) is the three-clause conjunction `WithForms ∧ FromEquations ∧ ExplicitlyComputed`, where:
1. `WithForms := (DivisorialModels.LangVojtaWith fun g => ack 17 (g + 5)) ∧ LogFormsAreDivisorial`,
2. `FromEquations := ProjectiveHeights.Level ∧ ProjectiveHeights.General ∧ ProjectiveHeights.Special ∧ ProjectiveHeights.Hyperbolic ∧ LogarithmicHeights.General ∧ LogarithmicHeights.Special ∧ LogarithmicHeights.Hyperbolic` (four projective and three logarithmic effective height clauses), and
3. `ExplicitlyComputed := SearchHeights.HyperbolicAlgorithm` (asserting a partial-recursive `SearchProcedure` height-bound algorithm on cones hyperbolic modulo a boundary).

## Verified unconditional reductions (`TruthMines/BombieriLangHeightsAndSearchAlgorithms/`)

1. **Top-level three-to-two reduction (`bombieriLangHeightsStatement_iff_two_clauses`) deriving `ExplicitlyComputed` (`SearchHeights.HyperbolicAlgorithm`) from `ProjectiveHeights.Hyperbolic`**:
   - Every loop-free straight-line ring procedure `p : SearchProcedure` compiles to an explicit integer polynomial witness `searchProcToUnivMvPoly p` whose evaluation matches `alpogeSearchVal` (`aeval_searchProcToUnivMvPoly`) and whose total degree and support coefficient norm are bounded by `procBound p` (`bounded_searchProcToUnivMvPoly`).
   - Under `ℂ`-cone invariance, extracting weighted-homogeneous `(1, …, 1, 0)` components preserves `Bounded g` without blow-up (`weightedComponent_isForm`) and preserves the Brody zero locus on non-zero projective tuples (`zerosAt_homogenizedSet_eq_zerosOf_diff_zero`).
   - Combining Galois root transport (`exists_complex_embedding_sending_root_to_root`), primitive-recursive complexity indexing (`primrec_hyperbolicSearchIndex`), and `Partrec.rfind` (`partrec_hyperbolicSearchFunction`) proves `(Computable G₀ ∧ ProjectiveHeights.HyperbolicWith G₀) → SearchHeights.HyperbolicAlgorithm` (`projectiveHyperbolicWith_imp_hyperbolicAlgorithm`) and `ProjectiveHeights.Hyperbolic → BombieriLangHeights.ExplicitlyComputed` (`projectiveHyperbolic_imp_explicitlyComputed`), eliminating `ExplicitlyComputed` (`SearchHeights.HyperbolicAlgorithm`) via the projective hyperbolic clause of `FromEquations` and reducing `BombieriLangHeights.Statement` unconditionally to `WithForms ∧ FromEquations`.
2. **Characteristic-zero `PairBounded → Site` Jacobian transfer and `LevelWith → LangVojtaWith` deductions**:
   - Every `PairBounded g P T` witness forces `P.x ∘ T` to be a transcendence basis of `P.K / ℚ` (`pairBounded_isTranscendenceBasis`) with non-vanishing Jacobian determinant `det(P.D i (P.x (T j))) ≠ 0` (`pairCoordMatrix_det_ne_zero` via characteristic-`0` `minpoly` separability). Inverting that Jacobian matrix produces a dual derivation basis on an `AlpogeSite P.M` whose volume satisfies `volume u = P.logJacobian u * det(B⁻¹)` (`siteOfPairBounded_volume_eq_logJacobian_mul`) and transfers every `IsDivisorialForm P m 0 f` to a divisorial `Site.IsSection` (`isSection_siteOfPairBounded_of_isDivisorialForm`).
   - Because `alpogeCount B e y ≥ 0` (`alpogeCount_nonneg`), `ProjectiveHeights.LevelWith G` unconditionally implies `DivisorialModels.LangVojtaWith G` for all positive weights `0 < m` in every dimension (`levelWith_imp_langVojtaWith_posWeight`) without needing the `QuotOfSize` hypothesis of `FormsBounded`.
   - On curves (`P.n = 1`), any weight-`0` divisorial form `IsDivisorialForm P 0 0 f` lies in the intersection of all valuation subrings of `P.K`, hence is integral over `ℚ` (`isDivisorialForm_zero_weight_dim_one_isIntegral`), ruling out algebraically independent ratios at `m = 0` (`not_isDivisorialForm_zero_weight_indep_dim_one`) and extending `LevelWith G → LangVojtaWith G` to all `m : ℕ` on curves (`levelWith_imp_langVojtaWith_dim_one`).

## Geometric vanishing-boundary behavior and valuation gap

- **Vanishing-boundary `IsLogGeneralType` on the rational function field `RatFunc ℚ` (`ratFunc_isLogGeneralType_of_vanishing_boundary`)**:
  Whenever all boundary polynomials vanish identically on `x` (`∀ j, aeval x (B j) = 0` with `x 0 = 1`), `OffBoundary` fails at every valuation subring (`not_alpogeOffBoundary_of_forall_aeval_eq_zero`), making the off-boundary logarithmic pole condition vacuous. On `K = RatFunc ℚ`, the two logarithmic `1`-forms `ω₀ = dX / X` and `ω₁ = d(X - 1) / (X - 1)` have transcendental ratio `X / (X - 1)` over `ℚ` and certify `IsLogGeneralType B d ![1, RatFunc.X] 1` for every degree `d : ℕ`.
- **Dimension `n ≥ 2` weight-`0` valuation gap**:
  On curves (`n = 1`), every non-trivial valuation subring of `K` has transcendence degree `0` residue field and is therefore divisorial (`IsDivisorial ℚ 1 V`), allowing `iInf_valuationSubring_superset` to force integrality of weight-`0` divisorial forms. For `n ≥ 2`, divisorial valuation rings form a strict subset of all valuation rings of `K` (those of residue transcendence degree `n - 1`), so extending `LevelWith G → LangVojtaWith G` at `m = 0` in dimension `n ≥ 2` requires Zariski–Nagata divisorial normality on a normal projective model bounded via `QuotOfSize`.

## Next open hypotheses

1. Use the `QuotOfSize` clause of `FormsBounded` to construct an integrally closed affine chart assembly whose height-one prime localizations are divisorial (`HasTrdeg ℚ (ResidueField O) (n - 1)`), extending `not_isDivisorialForm_zero_weight_indep_dim_one` from `P.n = 1` to arbitrary dimension `P.n ≥ 2` so that `DivisorialModels.LangVojtaWith` in `WithForms` follows from `ProjectiveHeights.LevelWith` across all dimensions and weights.
