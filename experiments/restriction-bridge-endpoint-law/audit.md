# Mathematical and computational audit

## Exact checks

All three programs run without arguments using the Python standard library under optimized execution. They test finite arithmetic and the finite counterparts of the identities. The limiting arguments are proved in the manuscript.

| Program | Independent routes compared | Negative controls |
| --- | --- | --- |
| [Window compensation](verify_window_compensation.py) | Direct intersection of every half-integer level with each of 81 concatenated polylines, compared with a convolution of a one-piece window kernel against pre-jump endpoint probabilities. Some sections have three crossings. All 108 positive window probabilities agree as fractions. The normalized slit derivative is checked at rational prevertices. The map expansion and differentiation at the moving tip give the same first ten odd gap coefficients. | Accepting just one crossing in the window, or dropping the last pre-jump endpoint, changes the result. Omitting the linear term of the slit map changes its gap coefficient. |
| [Square-lattice renewal](verify_square_lattice_bridges.py) | Direct enumeration of all 6,673 bridges of length at most ten, including the empty bridge, compared coefficient by coefficient in length, signed transverse position and height with convolution of irreducibles identified by counting upcrossings. A separate test tries every vertex as a factor boundary on 192 paths from the tall and flat constructions. For (8), direct enumeration checks the weights and injectivity of all 72 marked padding images for a four-piece alphabet. | Folding the horizontal sign and removing the single vertical step each change the coefficients. A path with a genuine interior cut fails the irreducibility test. Allowing an oversized outer bridge gives coincident marked images. |
| [Endpoint transforms](verify_endpoint_transform.py) | An exchangeable seating recurrence computes the moments of a mean of atomic slope marks, using discount $d$ and strength $d$ for the occupation slope or strength zero for the ordinary clock. A separate binomial series checks the reciprocal and logarithmic derivative through degree ten for six rational models (symmetric and asymmetric). At $d=1/2$ symmetric unit jumps give uniform occupation and arcsine ordinary-clock moments through degree twelve. | Using the ordinary-clock weights in the occupation transform fails. Dropping the complex boundary phase fails on exact interior samples. The half-index inverse also checks exterior samples, with 31 rational boundary configurations in total. |

For the half-index check, rationalizing the denominator gives
\[
 \frac{2}{\sqrt{z+1}+\sqrt{z-1}}=\sqrt{z+1}-\sqrt{z-1}
 =\frac12\int_{-1}^{1}(z-w)^{-1/2}\,dw .
\]
The logarithmic derivative gives the ordinary Cauchy transform $1/\sqrt{z^2-1}$, with the branch asymptotic to $1/z$ for the reciprocal square root. On $-1<x<1$ the stop-power $L(x)$ is $\sqrt{1-x}/2$. These elementary examples check the difference between the three measures in a case with atoms.

Run the three programs from this directory.

```sh
python3 -E -B -O verify_window_compensation.py
python3 -E -B -O verify_square_lattice_bridges.py
python3 -E -B -O verify_endpoint_transform.py
```

## Independent derivations and manuscript review

Independent sessions received a mathematical question or a manuscript, as specified below. Question-only derivations had no access to the manuscript, verifier programs or the other responses. The subsequent referee sessions received the manuscript text separately. These were model-assisted checks, with primary texts and computations checked directly for this record.

- **Window occupation and inversion.** Given the published bridge decomposition and the one-window profile up to a constant, Claude independently derived the one-piece convolution, its dilation exponent, finiteness by a positive compact test and Fatou's lemma, and the identification of the endpoint potential. A separate question-only Claude calculation inverted the reciprocal transform by fractional integration and recovered the jump-tail coefficient. The manuscript obtains the final tail by monotone difference quotients.
- **Lattice renewal.** A question-only Gemini derivation recovered the renewal transform, the passage to the endpoint process and the possible contribution of low-height pieces with large horizontal displacements. Its ancillary statement that the critical Kesten relation was unproved for the square lattice was incorrect. Proposition 2.1 of Dyhr et al. supplies that relation. A separate Claude referee returned **ACCEPT** on the two-marginal theorem, including the conditional tall-piece limit. The final proof spells out the stopping-index filtration.
- **Bias and computations.** From the proposed identity alone, Claude recovered the inverse-height normalization and uniform integrability for integer heights. In a fresh session with no verifier or manuscript, Claude derived the exchangeable-partition moment recurrence and the uniform half-index test. These furnish the independent arithmetic route in the coefficient verifier.
- **Initial manuscript revisions.** Two Claude referees checked the occupation inversion, the fixed-clock slope law and their tail constants. Both returned **REVISE** on the original draft because the small-window constant copied from Proposition 3.9 failed an independent slit-map calculation. The revision proves the slit derivative explicitly, names the closedness and regeneration inputs, identifies the known Poisson–Dirichlet mean formulas and states the distinction from Gilbert's whole-curve conjecture. The endpoint law and its constants are invariant under the small-window scalar correction.

A separate Claude referee returned **ACCEPT** on the one-piece equivalence (6)–(7). The review checked regular variation at rescaled heights, the largest-jump necessity argument in the Skorokhod topology, the small-increment bound, and the normalization of the flat contribution.

A fresh question-only Claude calculation gave the exact centered derivative in the equivalent parametrization $\Phi'(0)=\tanh^2 u$, $\pi\delta=\sinh(2u)+2u$, and independently recovered $\pi^2/16$. A separate full referee returned **ACCEPT** on the corrected continuum and square-lattice manuscript, including its exact uniformization and both square-lattice criteria. A Gemini referee independently returned **ACCEPT** on (6)–(7) and the sharpness example, including the three-column construction at height two. The bounded-hull justification in the window section uses attached vertical segments at the truncation points.

For the honeycomb consequence, a question-only Claude calculation derived (9) independently by identifying the first large-diameter piece, using a small prefix and summing unrestricted suffixes at a fixed total height. It identified free concatenation and monotonicity of diameter under inclusion as the necessary geometric inputs. The manuscript uses small-diameter bridges on both sides and sums over the total height.

A separate Gemini manuscript referee returned **ACCEPT** for the honeycomb section under the two stated strip estimates. It checked the injectivity of the marked concatenation, both powers of height, the range of the exponential estimate, and the union bound in renewal time. Its suggested clarifications of integer height, real diameter threshold, and the order of the limits are incorporated above in the manuscript.
