# Verification

## Blind mathematical rederivation

A Claude Opus 5.5 session received Hansen's original TeX and the proposed support and degree statements. It had read-only access to the source and received neither the manuscript nor the author's verifier. It confirmed both conclusions for the non-normalized presentation, including Euler number zero. Its proof expressed the signed moments through periodic Bernoulli polynomials. It obtained the support and sign from an interval recursion for spherical polygons and used finite differences to cancel the polynomial remainder. It also checked the endpoint weight and the restriction to individual labels when several labels share a phase.

The blind review identified an odd-base-integer normalization test with multiplicities 3, 3, 5. The original signed sum computed on the unshifted angles has a nonzero constant coefficient, even though the normalized target is minus the identity. Absorbing the base integer into a fiber changes its angle and makes that coefficient zero. Both product tests and both coefficients are now exact controls in the verifier.

## Author's verifier

Run `python3 -E -B -O verify.py` in this directory. The script uses exact integers and fractions. It checks 240 evaluations of the kernel split, 891 signed moments on empty chambers, 896 products by both recursive angle intervals and odd-subset inequalities, and 366 regular leading coefficients. For three or four noncentral factors it also checks against the exact triangle indicator or quadrilateral overlap length. It checks the two worked examples directly from both the raw endpoint-weighted sum and the Bernoulli expression. Its negative controls alter the endpoint weight, remove nonzero integer shifts, or change a central holonomy or the presentation.

## Clean-room verifier

A separate Claude Opus 5.5 session received the mathematical statement and Hansen's source. It derived the coefficients of the original residue by expanding the trigonometric factors and applying a Walsh transform to the finite signed moments. It had no access to the author's files. The shipped script retains its exact tests, omits an optional floating-point comparison, and adds a four-noncentral-factor control at a signed wall.

Run `python3 -E -B -O independent.py`. The script checks 16 hand cases and agreement of two class-product tests on 5,585 angle tuples. In six Seifert tables it certifies the full zero polynomial on all 345 infeasible off-wall labels and exact degree on all 293 feasible off-wall labels. It separates 22 wall labels from this count. The six deliberately altered statements or formulas have 19, 293, 49, 172, 271 and 1 certified violations, respectively. The last control uses four fibers of order 10. A product that is feasible on the wall has zero linear coefficient; a nearby off-wall product has a nonzero one. Neither verifier requires third-party packages.

## Manuscript review

A third Claude Opus 5.5 session compared the manuscript to Hansen's source. It independently checked the phase sign, the regular-value argument, the multiplier in the leading coefficient, and both examples, including the cubic residue at zero Euler number. It traced the odd-base-integer discrepancy to the evaluation of the translated variable in §5. The text now gives that substitution explicitly. The author's exact verifier enumerates every polar label at the distinguishing phase in both presentations.

The reviewer accepted the revised mathematical manuscript. Its final bibliographic correction distinguishes Charles’s paper, inspected directly, from the items retrieved by the supplementary query. The reviewer did not assess priority or execute the verifiers.
