# Independent proof and arithmetic checks

The mathematical reviews used tool-disabled Claude Opus 5.5 sessions. The field-specific arguments, confidence bookkeeping and finite calculations were checked separately.

## Variable-confidence recursion

One reviewer received the proposed scaling and excerpts from Urschel's proof. It rederived the spectral budget, the base and extension estimates, the truncation rank, and the moment upper bound. It identified two parameters that must both change as the requested failure probability shrinks. Keeping the original rank makes the wide-block loss grow too quickly, and keeping the original quadratic scale for the recursion leaves the row-selection union bound unpaid. The review was conditional on the stated versions of Lemmas 4.4–4.6. We checked their complete statements and Lemma 5.2 directly in the primary paper. [Urschel, §§4–5](https://arxiv.org/html/2610.06785v1)

## Manuscript review

A separate referee checked the growth block, the panel Jacobian, near-endpoint path estimates, the fixed-order annulus probabilities, the smoothed comparison, the confidence argument and the Haar consequence. The referee requested explicit conditioning on the chosen pivot block, the exact probability in the wide-block lemma, the all-stage union bound, the order of quantifiers in (5), the dependence of the smoothed dimension threshold on the center bound, and a detailed estimate for one path term. A second review checked the six revisions against the full statements of the cited lemmas and accepted each one. It also raised two questions about the moment corollary. The final text explicitly defines the maximum over the whole upper triangular factor and points to the complex proof of (5). A final referee checked both moment bounds for both fields under this definition and returned **ACCEPT**.

## Circular Gaussian inputs

A separate review derived the normalization and small-eigenvalue bounds from the Laguerre density and checked the use of complex adjoints and row conditioning. The revised appendix specifies modulus pivoting, proves the general wide-block factorial ratio bound and its two uses, and spells out the complex QR argument. A further review of those changes and the real and complex growth-block construction returned **ACCEPT**. The reviewer supplied the independent verifier [independent_wishart.py](independent_wishart.py), which uses fraction-free elimination of factorial Hankel matrices. Its 310 exact checks pass under optimized Python.

## Blind endpoint derivation

One supplementary attempt to reconstruct the entire argument in a single response reached the review service's output limit and supplied no verdict. The scoped reviews above and below returned their arguments.

With only the statements of the edge-deficit inequality and the smoothed macroscopic upper bound, a separate reviewer derived both in the two Gaussian fields. It counted each specified interior edge on exactly a fraction \(2^{-(i-j+1)}\) of the paths, with twice that fraction at the terminal vertex. It also derived the macroscopic cost by iterating conditional negative half-moments, using the deterministic doubling bound backwards from a large active row, and comparing the pivot product to the determinant on a Frobenius ball.

## Independent elimination arithmetic

A tool-disabled reviewer received the problem of checking the signed path expansion, a Wilkinson-type band and a rectangular panel differential, without the manuscript or the first verifier. The resulting [independent.py](independent.py) passed 169 checks. In dimensions 3 through 9 it compares forward substitution with explicit signed paths, band counts by inclusion–exclusion, and partial pivoting. Changing the path sign or one subdiagonal sign produces the predicted failures. On two rectangular panels, exact dual-number differentiation agrees with the closed differential in all 23 input directions. Omitting the pivot permutation disagrees in 17. These are finite arithmetic checks of the proof ingredients.
