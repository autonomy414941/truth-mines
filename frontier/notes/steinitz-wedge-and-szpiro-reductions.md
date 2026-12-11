---
status: active
related: [parshin-bmy-slopes-and-wedge-determinants, divisor-disc-weil-hyperelliptic, logarithmic-pluriform-shtuka-barriers]
summary: Lean-verified non-free Steinitz projective wedgeIndex formula over arbitrary number fields, non-weakening 3-to-1 SzpiroConjectureSharp.OverField reduction, and wild p=2,3 Ogg-Tate conductor gap.
---

# Steinitz Projective Wedge Indices and `SzpiroConjectureSharp` Reductions

Checked on 2026-12-11 against `BogomolovMiyaokaYau.lean` (lines 178–211) and `SzpiroConjectureSharp.lean` (lines 23–252) from Levent Alpöge's 7 December 2026 statement archive (`statements_only.tar.gz`).

## Verified structural theorems

- **Non-free Steinitz projective `wedgeIndex` identity (`SteinitzProjectiveWedgeAndClassShift.lean`).** Over any Dedekind domain $R$, every nonzero ideal $I \subseteq R$ satisfies $\bigwedge^2_R I = 0$ (`dedekind_ideal_alternating_fin2_eq_zero`, `dedekind_ideal_exteriorPower_two_subsingleton`). For every rank-$(m+1)$ Steinitz module $M = (\mathrm{Fin}\ m \to \mathcal{O}_E) \times I$ over the ring of integers $\mathcal{O}_E$ of an arbitrary number field $E$ (without assuming `Module.Free (𝓞 E) M`), $\bigwedge^{m+1}_{\mathcal{O}_E} M \simeq_{\mathcal{O}_E} I$ (`steinitzExteriorPowerTopEquiv`), and every $\mathcal{O}_E$-linearly independent tuple $\xi : \mathrm{Fin}\ (m+1) \to M$ satisfies $\mathrm{wedgeIndex}(\mathcal{O}_E, \xi) = \#(M / \mathrm{Span}_{\mathcal{O}_E}(\xi)) \ne 0$ and $\mathrm{wedgeIndex}(\mathcal{O}_E, \xi) \cdot N(I) = |N_{E/\mathbb{Q}}(\det \xi)| = \prod_{\sigma : E \hookrightarrow \mathbb{C}} \|\sigma(\det \xi)\|$ (`steinitz_alpogeWedgeIndex_ringOfIntegers_eq_quotient_card`). The non-principal ideal $I_2 = (2, 1 + \sqrt{-5}) \subset \mathbb{Z}[\sqrt{-5}]$ provides a verified non-free rank-$1$ witness (`zSqrtNegFiveIdealTwo_not_principal`, `zSqrtNegFiveIdealTwo_not_free_rank_one`).
- **Non-weakening 3-to-1 `SzpiroConjectureSharp.OverField` reduction (`SzpiroOverFieldAndWildTateGap.lean`).** For every number field $F$ and every non-singular Weierstrass curve $W / F$ ($W.\Delta \ne 0$), clearing denominators across $a_1, a_2, a_3, a_4, a_6$ yields a local integral model attaining `minDiscOrd v W` (`exists_isModelAt_attaining_minDiscOrd`), `minDiscOrd v W = 0` outside a finite set of primes (`szpiroMinDiscOrd_finite_support`), and place-by-place `j`-invariant valuation bounds yield `szpiroLogMinDisc W ≤ szpiroNaiveCurveHeight W` and `szpiroAbsoluteLogHeight (szpiroJInv W) ≤ szpiroNaiveCurveHeight W` (`szpiro_logMinDisc_and_jHeight_le_naiveCurveHeight`). Hence `SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C ↔ GeneralisedSzpiroFieldSharpWith C` holds with the exact same constant `C d m` (`szpiro_overField_iff_generalised`).
- **Wild $p \in \{2, 3\}$ Ogg–Tate conductor gap vs. tame `condExp ≤ 2` cap (`SzpiroOverFieldAndWildTateGap.lean`).** While `szpiroCondExp v W ≤ 2` at every prime `v` (`szpiroCondExp_le_two`), the $p$-adic Ogg–Tate conductor set `szpiroOggValues` attains $f_2 = 6 > 2$ on `wildTwoCubic` ($y^2 = x^3 + 2$ over $\mathbb{Z}_2$) and $f_3 = 5 > 2$ on `wildThreeCubic` ($y^2 = x^3 + 3$ over $\mathbb{Z}_3$), with global $p$-adic minimality $6 \le W'.\Delta.\mathrm{valuation}$ (resp. $5 \le W'.\Delta.\mathrm{valuation}$) across all $\mathbb{Z}_p$-models $W'$ (`wildTwoCubic_oggValue_six_and_minimal`, `wildThreeCubic_oggValue_five_and_minimal`).

## Open hypotheses

- **`AlpogeGeneralisedSzpiroFieldSharpConjecture`.** Existence of $C : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ satisfying `GeneralisedSzpiroFieldSharpWith C` over all number fields $F$, which by `szpiro_overField_iff_generalised` is equivalent to all three clauses of `SzpiroConjectureSharp.OverField`.
