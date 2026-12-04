# Independent reviews

Two separate, tool-disabled Claude Opus 5.5 sessions examined the three statements in the [manuscript](README.md).

## Blind rederivation

The first reviewer received the statements and permission to use the spherical zone theorem of Jiang and Polyanskii, without the manuscript, scripts or a suggested local argument. The reviewer derived all three comparisons by a different estimate. Follow the signed sequence of normals from the first normal to its antipode by shortest arcs. Near the regular orbit, the excess of the length of this path over \(\pi\) bounds below a constant times the square of the greatest angular displacement \(\tau\) from the plane spanned by the first normal and a middle normal. This follows by splitting the path at the middle normal and applying the spherical cosine formula to each half.

When the length of the planar projection of the input direction exceeds \(C_n\tau\), a neighbouring wedge has the correct signs throughout its sector, and distinct wedges have disjoint interiors. In the remaining directions the wedge minimum is at most \((C_n+1)\tau\). Convexity in the wedge angle therefore gives a gain proportional to the excess length, while the loss is bounded by a Gaussian tail, a high power, or zero, respectively. The reviewer obtained one fixed neighbourhood in each comparison, strictness throughout the stated regimes, and the same compactness argument off the regular orbit. The blind reviewer identified the exact equality clause of the zone theorem and the nonnumerical nature of the global cutoffs as the dependencies to check.

## Manuscript audit

The second reviewer read the proof, including the signed-cycle spectral estimate, sector disjointness, the uniform estimates for arbitrarily small positive deficits, integration over all thresholds, and strictness of the spherical comparison. The reviewer requested confirmation that Jiang and Polyanskii's equality clause places the normal lines in a common plane in every dimension used. The revision gives the specialization to equal widths and derives the gap \(\pi/n\) between consecutive normal lines. The reviewer checked the revised manuscript against the original statement of Theorem 1 and returned **ACCEPT**. [Jiang and Polyanskii](https://arxiv.org/pdf/1703.10550)

The reviewer also asked whether optimization mode could disable the finite checks. The verifier contains zero Python `assert` statements. Its check function raises `ArithmeticError` on a false condition, including a deliberately injected failure under `python3 -E -B -O`. The finite controls exercise identities and boundary cases. The proof for general dimensions and thresholds is analytic. [Exact controls](verify.py)
