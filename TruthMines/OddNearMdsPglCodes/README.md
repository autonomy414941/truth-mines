# Odd-characteristic `PGL(2, q)`-invariant near-MDS codes

This directory formalizes the complete resolution of Problem 1(2) (`prob:classify(2)`) of Jae-Hyun Baek and Jon-Lark Kim, *A second infinite family of near-MDS codes holding 4-designs* (`arXiv:2611.39596`). Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Source problem

Problem 1(2) of `arXiv:2611.39596` asks:

> Determine the near-MDS codes of length `q + 1` and dimension `6` over `𝔽_q`, `q` odd, on which `PGL(2, q)` acts by monomial maps inducing its natural action on `PG(1, q)`, and decide whether any of them holds a `4`-design.

We resolve both parts completely:

1. **Classification**: Over any finite field `F` of odd order, a `6`-dimensional near-MDS linear code `C ⊆ F^{PG(1, F)}` is invariant under a monomial `PGL(2, F)`-action inducing the natural Möbius action on `PG(1, F)` if and only if `|F| = 9` and `C` is diagonally rescaling-equivalent (hence monomially equivalent) to the canonical `[10, 6, 4]` evaluation code
   ```text
   canonicalCodeNine F = span {m_0, m_1, m_2, m_3, m_4, m_6}
   ```
   (evaluated on `PG(1, F)` as degree-`4` homogeneous functions in the `det^2`-twisted representation, where `m_6` evaluates to `t^6` on affine points and `0` at `∞`). Its dual is the `[10, 4, 6]` code `dualSpanNine F = span {m_0, m_1, m_3, m_4}`.
2. **Absence of `4`-designs**: Neither `canonicalCodeNine F` nor its dual holds any nontrivial `4`-design in any weight shell. For `canonicalCodeNine F`, the shells `w ∈ {6, 7, 8, 9, 10}` are complete, `w ∈ {1, 2, 3}` are empty, and at `w = 4` and `w = 5` the block counts containing a Baer subline `{∞, 0, 1, -1}` versus a non-Baer `4`-subset `{∞, 0, 1, i}` disagree (`1` vs `0` at `w = 4`; `0` vs `≥ 1` at `w = 5`). For the dual, `w ∈ {8, 9, 10}` are complete, `w ∈ {1, 2, 3, 4, 5, 7}` are empty, and at `w = 6` the block counts containing `{∞, 0, 1, -1}` versus `{∞, 0, 1, i}` are `3` versus `2`.

## Proof architecture

1. **Reduction to canonical twisted actions (`InducedAndLucas.lean`)**: For any odd finite field `F`, any monomial `PGL(2, F)`-action inducing the natural action on `PG(1, F)` is diagonally conjugate to a canonical twisted action `canonicalPglAction deg detPow hmod` with `Even deg`, `deg < |F| - 1`, and `2 * detPow ≡ deg [MOD |F| - 1]` (`exists_diagRescale_canonical_invariant`).
2. **Fourier decomposition and Lucas's theorem (`InducedAndLucas.lean`)**: Diagonal-torus projections decompose any `6`-dimensional invariant code (for `|F| ≥ 7` odd) as the span of `monomEval deg exp` over a `6`-element exponent set `S ⊆ {0, ..., |F| - 2}` containing `0` and `deg`, closed under the involution `a ↦ (deg - a) mod (|F| - 1)`, downward-closed under the base-`p` digitwise order `DigitLe p`, and having `deg` maximal under `DigitLe p`.
3. **Pure base-`p` combinatorial classification (`BasePClassification.lean`)**: The unique prime power `p^h ≥ 7` (with `p` odd prime), even degree `deg ∈ [1, p^h - 2]`, and `6`-element subset `S` satisfying those axioms is `(p, h, deg, S) = (3, 2, 4, {0, 1, 2, 3, 4, 6})` (`baseP_weightSet_classification`).
4. **Conceptual analysis of `canonicalCodeNine F` (`CodeOverNine.lean`)**: Constructs `FieldNine = 𝔽_3[i]/(i^2 + 1)` with explicit isomorphism `fieldNineRingEquiv : FieldNine ≃+* F` for any `9`-element field `F`, proves `PGL(2, F)`-invariance via the Bruhat decomposition, derives `[10, 6, 4]` and `[10, 4, 6]` near-MDS parameters and empty weight-`7` dual shell via `3`-transitivity of `PGL(2, F)`, proves completeness of the high-weight shells via dual-distance surjectivity and `2`-transitivity, and separates Baer versus non-Baer `4`-subsets at weights `4`, `5` (primal) and `6` (dual).

## Main results

- `odd_pgl_invariant_dimSix_nearMds_unique` and `odd_pgl_invariant_dimSix_nearMds_unique_monomial` (in `MainTheorems.lean`): over any odd finite field `F`, every `6`-dimensional near-MDS code on `PG(1, F)` invariant under a monomial `PGL(2, F)`-action inducing the natural action on `PG(1, F)` satisfies `|F| = 9` and is diagonally rescaling-equivalent (hence monomially equivalent) to `canonicalCodeNine F`.
- `exists_pgl_invariant_dimSix_nearMds_over_nine` (in `MainTheorems.lean`): whenever `|F| = 9`, `canonicalCodeNine F` has dimension `6`, is near-MDS, and is invariant under `canonicalPglActionNine`.
- `odd_pgl_invariant_dimSix_nearMds_no_nontrivial_fourDesign` (in `MainTheorems.lean`): for any odd finite field `F`, any such `6`-dimensional near-MDS code `C`, and any `wt : ℕ`, neither `weightShell C wt` nor `weightShell (dualCode C) wt` is a nontrivial `4`-design.

## File inventory

- `Defs.lean`: projective line `PG(1, F)`, Möbius action and cocycle of `GL(2, F)` and `PGL(2, F)`, Bruhat decomposition (`glTwo_bruhat`), `PglMonomialAction`, `canonicalPglAction`, `canonicalCodeNine`, coding-theoretic and `t`-design predicates, and `DigitLe`.
- `BasePClassification.lean`: pure base-`p` digit combinatorics, Frobenius-shift symmetry, involution fixed-point parity analysis, and the uniqueness theorem `baseP_weightSet_classification`.
- `InducedAndLucas.lean`: diagonal conjugation to canonical twisted actions (`exists_diagRescale_canonical_invariant`), torus Fourier projections, Lucas's theorem (`prime_dvd_choose_iff_not_digitLe`), and the general odd-characteristic classification for `q ≥ 7` (`odd_pgl_invariant_dimSix_classification`).
- `CodeOverNine.lean`: concrete field `FieldNine`, isomorphism `fieldNineRingEquiv`, dimension and duality of `canonicalCodeNine F`, `PGL(2, F)`-invariance, `3`-transitivity, near-MDS parameters, and complete weight-shell `4`-design refutation for primal and dual codes.
- `MainTheorems.lean`: small-field exclusion (`q ∈ {3, 5}`) and re-export of the headline classification, existence, and `4`-design non-existence theorems.
- `Questions.lean`: registers two proved questions (`OddPglMonomialNearMdsDimSixClassification`, `OddPglMonomialNearMdsDimSixNoFourDesign`) and one open follow-up question (`CharTwoMooreExponentTripleArithmeticProgression`) for `#frontier` and `#frontier_json`.

## Open question recorded in `Questions.lean`

- `CharTwoMooreExponentTripleArithmeticProgression`: Problem 1(1) of `arXiv:2611.39596` (`prob:classify(1)`), asking whether for every `height ≥ 5` and `2 ≤ exp ≤ height - 2`, `{0, 1, exp}` is a Moore exponent set for `q = 2` and `n = height` only if `{0, 1, exp}` is an arithmetic progression modulo `height`.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines
python3 -B tools/verify_lean.py --json TruthMines/OddNearMdsPglCodes/*.lean
python3 -B -m mining
python3 -B -m unittest discover -s experiments/odd-near-mds-pgl-codes -p "test_*.py"
```
