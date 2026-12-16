# Small complex quotient square for the one-primary limit

This addendum continues the [cubic quotient](coorbital-five-mixed-cubic-quotient-addendum.md) for the last distinct-site mixed-phase pole of the one-primary, five-satellite limit. It excludes the entire square
`max(|Re d|,|Im d|) <= 1/4`. The region outside this square, except for the previously excluded real axis, annulus ends, and singular-projection neighbourhoods, is still open. This is not finiteness for all positive masses.

## Polynomial positive-moment test

With reciprocal coordinates `w_i=1/t_i^2`, take the cyclic null normal
`B_i=Im(w_j conj(w_k))` to their two real rows. Multiply by the common positive scalar `prod |t_i|^4`; the equivalent normal is
`C_i=|t_i|^4 Im(conj(t_j^2)t_k^2)`.
A rank-two physical triple must have all three entries of the same strict sign, and a candidate preserving the mixed first-coefficient equality must satisfy
`|C_i t_i|^2=|C_j t_j +/- C_k t_k|^2`
for some minority label and relative sign. Both are necessary, regardless of the overall potential sign. The rank-deficient positive-moment case has already been excluded in the [finite-exception reduction](coorbital-five-mixed-phase-finite-addendum.md). No second critical-value coefficient is applied here.

## Complete coverage

Conjugation reduces the square to its upper half. The square of half-width `2^-21` lies inside the previously excluded disk `|d| <= 10^-6`. The three closed rectangles in each dyadic shell `2^j <= max(|Re d|,|Im d|) <= 2^(j+1)`, for `j=-21,...,-3`, cover the rest, including boundaries. The only skipped boxes lie strictly within a previously certified neighbourhood of the degree-seven discriminant root near `-.0235254340651`; the replay obtains the same centre as the earlier verifier. Both projection and reconstruction polynomials are cubic everywhere else on these shells. Each tested rectangle is either excluded or split at its dyadic midpoint; the verifier fails on any unresolved descendant.

A numerical root seed is never an exclusion by itself. For (d=d_0+delta), the certificate bounds the residual at the affine predictor `k=k_0+L delta` by direct power expansion in `delta`. The change in `F_k` along that predictor with an additional disk displacement `eta` is bounded by
`sup|F_dk+L F_kk| |delta| + sup|F_kk| |eta|`.
Strict linear-term domination on each boundary gives a Rouché disk containing exactly one root. Three pairwise disjoint disks count the full cubic. The reconstruction uses the same argument with an affine `t`-predictor; the additional uncertainty in `k` is included both in the residual and the change of derivative. Each `t_i` therefore has an enclosure `t_i,0 + T_i delta + E_i` with a certified disk error. The polynomial positive-moment and phase tests use the correlated form `a+b delta+c conjugate(delta)+E`; in a product the nonlinear remainder terms are retained by the triangle inequality. All bounds are outward in binary64.

Replay from this directory with `python3 verify-coorbital-mixed-small-square.py` (Node.js, NumPy and SymPy). This replays the symbolic quotient and its prior branch-point certificate before the shell test. This is an author certificate, not a Lean proof or independent review.


The replay completed 11,853 rectangle tests across 19 shells, with no unresolved leaves and two rectangles transferred to the existing branch-point neighbourhood certificate.
