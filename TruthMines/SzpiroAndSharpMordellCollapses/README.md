# `SzpiroConjecture` & `SharpMordellConjecture` Clause Collapses, Global Minimal Models, and Released `Type 1` Specializations

Pure-kernel Lean 4 formalization analyzing `SzpiroConjecture.lean` (lines 1–195), its cross-file
deduction from `SzpiroConjectureSharp.lean` (lines 1–255), and the released `Type 1` smooth-curve
`PsiHeight`, `discHeight`, and `MilnorWood.nestedBound` architecture of
`SharpMordellConjecture.lean` (lines 1–787) from Levent Alpöge's December 7, 2026
41-statement release.

## Module Overview

- `SzpiroConjectureCollapseAndMinimalModels.lean`:
  - **Unconditional settlement of `SzpiroConjecture.ConstantComputable` & 3-to-2 collapse**:
    primitive-recursive proof that `alpogeSzpiroFieldSharpConst alpogeSharpConstant` is `Primrec₂`
    and hence `Computable₂` (`primrec₂_alpogeTower`, `primrec₂_alpogeSharpConstant`,
    `primrec₂_alpogeSzpiroFieldSharpConst`, `alpogeSzpiroConstantComputable_holds`), collapsing
    `SzpiroConjecture.Statement` without weakening into
    `AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals` (`alpogeSzpiroStatement_iff_two_clauses`).
  - **Pure-kernel formalization of `SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`
    (Waterloo commentary §8(a–b))**:
    symbolic proof for all `(d, m : ℕ)` (with zero `native_decide` or numerical approximation) that
    `7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72 ≤
     7 * alpogeTower (100 * (d + 1)) (d + (36 * m + 40)) + 72`
    (`szpiroSharpExplicitConst_le_szpiroTowerConst`), proving
    `alpogeSzpiroSharpOverField_imp_szpiroOverField`,
    `alpogeSzpiroSharpOverRationals_imp_szpiroOverRationals`, and
    `alpogeSzpiroSharpStatement_imp_szpiroStatement`.
  - **Unconditional existence of globally minimal integral Weierstrass models over `ℤ`**:
    proves `c₄³ - c₆² = 1728 Δ` (`weierstrass_c4_cube_sub_c6_sq`),
    `1728 * |W.Δ| ≤ 2 * max (|W.c₄| ^ 3) (W.c₆ ^ 2)` (`discriminant_term_le_two_mul_max_c4_c6`),
    and shows every elliptic curve `E : WeierstrassCurve ℚ` with `E.Δ ≠ 0` admits an integral model
    `W_min : WeierstrassCurve ℤ` with `W_min.Δ ≠ 0`, `ℚ`-isomorphic to `E`, satisfying
    `AlpogeIsGloballyMinimal W_min` (`exists_isGloballyMinimal_over_int`).
  - **All-prime Kodaira Type `I₀` / `I_{n+1}` Tate–Ogg laws & `ε = 1 / 5` `sizeRoot` singularity**:
    proves over `ℤ_[p]` for every prime `p` (`p = 2, 3` included) that `AlpogeIsTateForm W (.typeI 0)`
    forces `alpogeConductorExponent E = 0` (`isTateForm_typeI_zero_conductorExponent_eq_zero`) and
    `AlpogeIsTateForm W (.typeI (n + 1))` contributes exact Ogg value `1 ∈ alpogeOggValues E` with
    `alpogeConductorExponent E ≤ 1` (`isTateForm_typeI_succ_ogg_eq_one`), while at `ε = 1 / 5` the
    formula `alpogeSizeRoot (1 / 5) K N = 6` degenerates independently of `K` and `N`
    (`alpogeSizeRoot_degenerate_at_one_fifth`), explaining the `n + 5` shift
    (`alpogeSizeRoot_denom_pos_shifted`).
- `SharpMordellPsiHeightAndTopLevelCollapses.lean`:
  - **Unconditional computability of `MilnorWood.nestedBound` & Ackermann schedule domination**:
    proves `alpogeJump` preserves `Computable` (`computable_alpogeJump`), settles
    `Computable (alpogeNestedBound n)` for all `n : ℕ` (discharging both
    `Computable (nestedBound 22)` in `PointHeightDiagonal` and `Computable (nestedBound 23)` in
    `PairHeightDiagonal`), and proves `ack 19 (s + 5) ≤ alpogeNestedBound n s`
    (`ack_nineteen_le_alpogeNestedBound`).
  - **Unconditional non-negativity of `SmoothCurve.Pair.conductor`**:
    proves `0 ≤ alpogePairConductor F bad` across every number field `F` and arbitrary subset
    `bad : Set (HeightOneSpectrum (𝓞 F))` without assuming `FiniteBad`
    (`alpogePairConductor_nonneg`).
  - **Universe-polymorphic 19-to-7 collapse & concrete `Type 1` instantiation on Alpöge's released
    geometric declarations**:
    makes `AlpogeSmoothCurveSystem.{u, v}` universe-polymorphic and instantiates it at `.{1, 1}`
    (`releasedSmoothCurveSystem`) directly on the verbatim `Scheme.{0}`-backed declarations
    `SmoothCurve.Pair F : Type 1` and `SmoothCurve.WeilFamily : Type 1` of
    `SharpMordellConjecture.lean`. Decomposes `SplittingProperties` into
    `ReleasedSplittingDegreePart ∧ ReleasedSplittingExtensionExistence`
    (`releasedSplittingProperties_iff`), proves `releasedCoreSeven_iff_originalHeightSuite` showing
    that `ReleasedSmoothCurveCoreSeven` (`Complete ∧ ReleasedSplittingDegreePart ∧ FiniteBad ∧
    WeilOfDiscs ∧ DiscsOfWeil ∧ Least ∧ DiscMordell (fun s => ack 19 (s + 5))`) is equivalent (`↔`)
    to all of `ExplicitInequalities`, `SharpInequality`, `Comparisons`, `ExplicitConstantsForm`,
    `SharpMordellWith (fun s => ack 19 (s + 5))`, `DiscMordell (fun s => ack 19 (s + 5))`,
    `WeilOfDiscs`, `SharpMordell`, `SharpMordellDisc (fun s => ack 19 (s + 5))`, and
    `ReleasedSplittingDegreePart`, and proves the full top-level equivalence
    `releasedStatement_iff_reducedRemainder` (`SharpMordellReleased.Statement ↔
    ReleasedStatementRemainder`, eliminating 13 atomic conjuncts while explicitly keeping
    `ReleasedSplittingExtensionExistence` in the remainder).
  - **Conditional fixed-conductor unbounded-sequence lemmas**:
    proves `not_sharpMordell_at_euler_boundary_three`,
    `released_conditional_sharpMordell_at_one_one`, and
    `released_conditional_sharpMordellAll_at_one_one` strictly as **conditional** lemmas: *given* a
    height `h` (satisfying `IsPsiHeight 1 1 h` or `IsHeightOfPsi 1 1 h`, neither of which is proved
    here) and a supplied fixed-conductor sequence of `(γ = 1, deg Δ = 0)` pairs along which `h` is
    unbounded, a linear conductor bound cannot hold at `(γ = 1, deg Δ = 0)`.
- `Questions.lean`: Frontier registry recording the three settled suites and the reduced open
  two-clause effective Szpiro target `AlpogeSzpiroReducedTwoClauseConjecture`.
