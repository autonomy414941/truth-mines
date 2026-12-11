# `SzpiroConjecture` & `SharpMordellConjecture` Clause Collapses, Global Minimal Models, and Boundary Barriers

Pure-kernel Lean 4 formalization analyzing `SzpiroConjecture.lean` (lines 1–195), its cross-file
deduction from `SzpiroConjectureSharp.lean` (lines 1–255), and the top-level smooth-curve
`PsiHeight`, `discHeight`, and `MilnorWood.nestedBound` architecture of
`SharpMordellConjecture.lean` (lines 7–76 and 570–787) from Levent Alpöge's December 7, 2026
41-statement release.

## Module Overview

- `SzpiroConjectureCollapseAndMinimalModels.lean`:
  - **Unconditional settlement of `SzpiroConjecture.ConstantComputable` & 3-to-2 collapse**:
    primitive-recursive proof that `alpogeSzpiroFieldSharpConst alpogeSharpConstant` is `Primrec₂`
    and hence `Computable₂` (`primrec₂_alpogeTower`, `primrec₂_alpogeSharpConstant`,
    `primrec₂_alpogeSzpiroFieldSharpConst`, `alpogeSzpiroConstantComputable_holds`), collapsing
    `SzpiroConjecture.Statement` without weakening into
    `AlpogeSzpiroOverField ∧ AlpogeSzpiroOverRationals` (`alpogeSzpiroStatement_iff_two_clauses`).
  - **Cross-file deduction `SzpiroConjectureSharp.Statement → SzpiroConjecture.Statement`**:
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
  - **All-prime Kodaira Type `I₀` / `I_{n+1}` Tate–Ogg laws & `ε = 1 / 5` `sizeRoot` barrier**:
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
    `Computable (alpogeNestedBound n)` for all `n : ℕ` (`computable_alpogeNestedBound`,
    `computable_alpogeNestedBound_22`), and proves `ack 19 (s + 5) ≤ alpogeNestedBound n s`
    (`ack_nineteen_le_alpogeNestedBound`).
  - **Unconditional non-negativity of `SmoothCurve.Pair.conductor`**:
    proves `0 ≤ alpogePairConductor F bad` across every number field `F` and arbitrary subset
    `bad : Set (HeightOneSpectrum (𝓞 F))` without assuming `FiniteBad`
    (`alpogePairConductor_nonneg`).
  - **Master non-weakening 19-to-7 top-level `PsiHeight` & `discHeight` collapse**:
    proves `sharpMordellCoreSeven_iff_fullNineteen`, eliminating twelve top-level `PsiHeight` and
    `discHeight` clauses (`DiscIsPsi`, `Comparable`, `PsiOfOne`, `PsiExists`,
    `SharpMordellDisc (fun s => ack 19 (s + 5))`, `SharpMordellDisc (alpogeNestedBound 24)`,
    `SharpMordellExplicit (fun s => ack 19 (s + 5))`,
    `SharpMordellAllWith (fun s => ack 19 (s + 5))`, `SharpMordellAllWith (alpogeNestedBound 24)`,
    `SharpMordellWith (fun s => ack 19 (s + 5))`, `SharpMordellAll`, and `SharpMordell`) from the
    seven-clause core `Complete ∧ SplittingDegreeLaw ∧ FiniteBad ∧ WeilOfDiscs ∧ DiscsOfWeil ∧
    Least ∧ DiscMordell (fun s => ack 19 (s + 5))`.
  - **Euler-characteristic boundary barrier at `2 * γ + n = 3`**:
    proves `not_sharpMordell_at_euler_boundary_three` at `(γ = 1, n = 1)` (`deg Δ = 0`), establishing
    strict necessity of `3 < 2 * γ + n` in `SharpMordell` and `SharpMordellAll`.
- `Questions.lean`: Frontier registry recording the three settled suites and the reduced open
  two-clause effective Szpiro target `AlpogeSzpiroReducedTwoClauseConjecture`.
