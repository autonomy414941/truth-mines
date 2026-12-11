# Steinitz Projective Wedge Indices and `SzpiroConjectureSharp` Reductions

Pure-kernel Lean 4 formalizations settling the non-free Steinitz projective `wedgeIndex` identity
(`BogomolovMiyaokaYau.lean`, lines 178–211), the non-weakening 3-to-1 `OverField` reduction at
Alpöge's prescribed constant function, and wild $p \in \{2, 3\}$ Type-II `szpiroOggValues`
membership and global $p$-adic discriminant minimality (`SzpiroConjectureSharp.lean`, lines 31–252)
from Levent Alpöge's December 7, 2026 41-statement archive (`statements_only.tar.gz`).

## Modules

- **`SteinitzProjectiveWedgeAndClassShift.lean`**
  - Formalizes `alpogeWedgeIndex`, proves `dedekind_ideal_alternating_fin2_eq_zero` and
    `dedekind_ideal_exteriorPower_two_subsingleton` ($\bigwedge^2_{\mathcal{O}_E} I = 0$ for every
    ideal $I$ of a Dedekind domain), constructs `steinitzExteriorPowerTopEquiv`
    ($\bigwedge^{m+1}_{\mathcal{O}_E}((\mathrm{Fin}\ m \to \mathcal{O}_E) \times I) \simeq I$),
    and proves `steinitz_alpogeWedgeIndex_ringOfIntegers_eq_quotient_card` over **arbitrary** number
    fields $E$ (without assuming `Module.Free (𝓞 E) M`):
    $$\mathrm{wedgeIndex}(\mathcal{O}_E, \xi) = \#\bigl(M / \mathrm{Span}_{\mathcal{O}_E}(\xi)\bigr) = \frac{|N_{E/\mathbb{Q}}(\det \xi)|}{N(I)} = \frac{\prod_{\sigma : E \hookrightarrow \mathbb{C}} \|\sigma(\det \xi)\|}{N(I)}.$$
  - Provides an explicit class-number-$2$ non-free witness in $\mathbb{Z}[\sqrt{-5}]$:
    `zSqrtNegFiveIdealTwo_not_principal` and `zSqrtNegFiveIdealTwo_not_free_rank_one`.
- **`SzpiroOverFieldAndWildTateGap.lean`**
  - Formalizes `SzpiroConjectureSharp.Corollaries` (`szpiroMinDiscOrd`, `szpiroCondExp`,
    `szpiroLogMinDisc`, `szpiroLogTameCond`, `szpiroJInv`, `szpiroNaiveCurveHeight`,
    `SzpiroFieldSharpWith`, `JInvariantHeightFieldSharpWith`, `GeneralisedSzpiroFieldSharpWith`,
    `szpiroOverFieldConst`, `SzpiroOverField`) and proves local minimal-model attainment
    (`exists_isModelAt_attaining_minDiscOrd`), finite support (`szpiroMinDiscOrd_finite_support`),
    place-by-place height domination (`szpiro_logMinDisc_and_jHeight_le_naiveCurveHeight`), the
    fixed-`C` 3-to-1 equivalence `szpiro_overField_iff_generalised`, and its instantiation at
    Alpöge's prescribed constant function `szpiroOverField_iff_generalised_prescribed`
    (`SzpiroOverField ↔ GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst`).
  - Formalizes `SzpiroConjectureSharp.ConductorCount` (`SzpiroKodairaSymbol`, `SzpiroIsTateForm`,
    `szpiroOggValues`), proving `szpiroCondExp v W ≤ 2` everywhere (`szpiroCondExp_le_two`), Type-II
    membership $6 \in \mathrm{szpiroOggValues}(y^2 = x^3 + 2)$ over $\mathbb{Q}_2$ with discriminant
    minimality $6 \le W'.\Delta.\mathrm{valuation}$ across all $\mathbb{Z}_2$-models $W'$
    (`wildTwoCubic_oggValue_six_and_minimal`), and Type-II membership
    $5 \in \mathrm{szpiroOggValues}(y^2 = x^3 + 3)$ over $\mathbb{Q}_3$ with discriminant minimality
    $5 \le W'.\Delta.\mathrm{valuation}$ across all $\mathbb{Z}_3$-models $W'$
    (`wildThreeCubic_oggValue_five_and_minimal`).
- **`Questions.lean`**
  - Registers 3 settled questions (`SteinitzProjectiveWedgeClassShiftTheorem`,
    `SzpiroOverFieldThreeToOneReduction`, `WildTypeIIOggMembershipAndDiscriminantMinimality`) and 1
    open frontier question (`AlpogeGeneralisedSzpiroFieldSharpConjecture`, instantiated at
    `szpiroOverFieldConst`).
