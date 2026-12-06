# Primary sources and verification

## Comparison with previous results

The inscription convention is containment of four vertices of a directly similar copy. The conclusions in this note count distinct vertex sets in a single specified annulus of an embedded arc, including shapes that cannot be inscribed in a circle.

| Source checked | Result relevant to this note |
| --- | --- |
| [Jerrard, p. 234, original article](https://doi.org/10.1090/S0002-9947-1961-0120604-3) | The example at the start joins the endpoints of one Archimedean turn by a segment. Its sole square uses the segment. The example only treats one turn. |
| [Stromquist, §6, Theorem 3, scanned article](https://math.ou.edu/~jalbert/courses/oldpresentations/lerner_pearce.pdf) | A locally monotone simple closed plane curve contains an inscribed square. |
| [Tao, Theorem 1.2](https://arxiv.org/pdf/1611.07441) and [Greene–Lobb, Theorem A and Corollaries B–C](https://arxiv.org/pdf/2407.07798) | For two graphs meeting at their endpoints, the sufficient Lipschitz threshold for a square rose from strictly below 1 to strictly below $1+\sqrt2$. Greene and Lobb also obtain every rectangle similarity class at Lipschitz constant 1. |
| [Greene–Lobb, smooth rectangles](https://arxiv.org/pdf/2005.09193) and [smooth cyclic quadrilaterals](https://arxiv.org/pdf/2011.05216) | A smooth Jordan curve contains a copy of every rectangle, and more generally of every cyclic quadrilateral. A circle itself excludes noncyclic templates. |
| [Greene–Lobb, Floer homology and square pegs](https://arxiv.org/pdf/2404.05179) and [positive measure of rectangles, Theorem A](https://arxiv.org/pdf/2604.17116) | Spectral invariants yield an interval of rectangle shapes on rectifiable curves. The later theorem guarantees a set of diagonal angles of measure at least enclosed area divided by squared half-diameter on any Jordan curve. Positive measure alone does not specify an individual angle. |
| [Asano–Ike, Theorem 1.3 and Corollary 1.4](https://arxiv.org/pdf/2412.21057v4) and [Li–Pan, Theorem 1.1](https://arxiv.org/pdf/2609.04918) | A continuous Legendrian lift suffices for rectangles of every shape; in particular all rectifiable Jordan curves qualify. The finite $p$-variation theorem covers $1\le p<2$. |
| [Asano–Ike, §6.1–6.2](https://arxiv.org/pdf/2609.11598v3) | Theorem 6.3 classifies Liouville regularity of the power-logarithmic arm. Lemma 6.5 and Proposition 6.6 construct finite coils with a large intermediate primitive. Our scale-by-scale inscription counts apply directly to the displayed arms. |
| [2021 Archimedean spiral question and answers](https://mathoverflow.net/questions/398072) | For the open spiral the contributors gave near-square coordinates, equations, and numerical patterns for winding indices. Our power law with exponent 1 yields a proof and a cubic count for all four-point templates. |

The journal papers and preprints were checked in their primary PDFs. For Jerrard the archive supplied the original eight-page journal PDF, and for Stromquist we read the scanned theorem and definition. The MathOverflow comparison uses the original posts and their live TeX expressions.

### Closest unpublished overlap

Paloviita's December preprint proves a square near the center of every monotone spiral $r^2=g(\theta)$ satisfying its divergence condition, including infinite swept area. In the infinite-area case the rectangle theorem covers shorter-to-longer side ratios strictly greater than $2\sqrt3-\sqrt{10}$. Theorem M and the rectangle theorem allow many profiles outside our hypotheses. For the inverse-power limit covered here, all fixed aspect ratios and all four-point shapes occur in every sufficiently small annulus, with a cubic lower bound. The companion preprint treats square exclusions for logarithmic spirals and constructs square-free thin annular arcs. A third preprint claims the finite $2$-variation endpoint for Liouville regularity. We checked their revision-2 TeX against the statements in the three papers. [Monotone spirals, Theorem M and rectangle theorem](https://github.com/ollipal/a-gap-conjecture-for-inscribed-squares/blob/2e38226ffbe5887cdceb1c861687a8ed2d20d9ca/papers/spirals/sp_monotone.tex) · [Spirals without inscribed squares](https://github.com/ollipal/a-gap-conjecture-for-inscribed-squares/blob/2e38226ffbe5887cdceb1c861687a8ed2d20d9ca/papers/nosquare/nosquare.tex) · [Finite 2-variation preprint](https://github.com/ollipal/a-gap-conjecture-for-inscribed-squares/blob/2e38226ffbe5887cdceb1c861687a8ed2d20d9ca/papers/variation/variation.tex)

Benjamin John Schulz's research notes already state square existence for every inverse-power spiral, provide four-arc degree certificates for specific powers, and use three turn labels to describe square resonances on a two-arm spiral. The annular estimates here count distinct copies on one arm for every fixed template, including thin rectangles and collinear templates, with perturbations in the uniform topology. [All-exponent power-spiral result](https://github.com/HiroSakuraba/Toeplitz.-Round-peg/blob/da6947511e14cdff195be829f41c04754c273390/related/power-spiral-v99-v102/handoff_v100_power_spiral_all_exponents.md) · [Four-arc degree certificate](https://github.com/HiroSakuraba/Toeplitz.-Round-peg/blob/da6947511e14cdff195be829f41c04754c273390/research/v231-blind-spiral-discovery-and-exact-degree.md) · [Three winding labels on a half-turn spiral](https://github.com/HiroSakuraba/Toeplitz.-Round-peg/blob/da6947511e14cdff195be829f41c04754c273390/research/v382-tilted-squares-exist.md)

The public square-peg research notes by zzstoatzz already describe placing squares by solving integer phase conditions. They give a square on nonexceptional limiting radial profiles and accumulation for monotone inward spirals with divergent swept area. They also discuss four-strand square placement in a noninvariant smooth foliation and distinguish heuristic counts from existence statements. Their two exceptional laws for squared radius as a function of angle agree, after inversion, with our reciprocal-derivative criterion for rectangles. Their proof that an arm of affine squared radius misses squares uses the same opposite-product identity; the exclusion is prior work. We checked the original mathematical text of the dated repository versions. [Phase and winding arguments](https://tangled.org/zzstoatzz.io/notes/blob/bd1daa7761bbe44c52cf2f8f7cc8791106227dbd/math/geometry/phase-degree-method.md) · [Affine arm and bursts](https://tangled.org/zzstoatzz.io/notes/blob/bd1daa7761bbe44c52cf2f8f7cc8791106227dbd/math/geometry/squares-on-bursts.md)

Our contributions are the all-template rank theorems (including four collinear points for circular power phases), the rigorous local counts with three or four independent winding indices, and the asymptotic total count for *every nonsquare rectangle* on the square-free Fermat arm, with its positive area coefficient and uniform control over every rectangle size. The square-only phase principle, the first existence of spiral squares, and the affine-arm square exclusion are not priority claims of this note. The checks locate relevant prior work; they cannot certify an exhaustive priority search. [Initial uncached 12-venue report](prior-work.md) · [Spiral-specific uncached report](prior-work-spirals.md) · [Fermat-specific uncached report](prior-work-fermat.md)

## Exact verification

Run from this directory:

```sh
python3 -E -B -O verify_spiral_inscriptions.py
python3 -E -B -O independent_collinear_rank.py
python3 -E -B -O independent_square_certificate.py
```

The first verifier starts from the real-coordinate action of a complex similarity. It computes exact Jacobian witnesses for 127 templates, tests the rank losses, checks a rational nonsquare Fermat placement and the leading angular obstruction on its four unbounded branches, tests the same-parity lattice condition, and reconstructs the explicit square certificate including the inverse norm, sharp quadratic remainder on its box, and integer label count. Negative controls include a circular metric, collinear points, quadratic phase on a square, and a box exceeding its certified error budget.

The second verifier obtains the collinear determinant slope from the generalized binomial formula and multilinearity, independently of the Taylor coefficients in the manuscript. Seven rational evaluations determine the identity at every real exponent by the degree-six bound. It rejects a reversed cubic sign. The third script retains the central-difference reconstruction from an independent Claude clean-room implementation. Given only the spiral, square chart, and box dimensions, it recovered the inverse norm $1$, sharp remainder $1/80$, cutoff $400$, and $201^4$ labels. The original independent run also rejected a corrupted Jacobian, circular metric, excessive label width and doubled parameter box. All three scripts use only standard-library exact arithmetic. Brouwer's theorem, local invertibility, and the analytic arguments are verified in the manuscript.

## Independent mathematical review

The private checks used separate Claude and Gemini sessions. The blind derivations received statements or questions in coordinates, without the manuscript or the author's scripts. The manuscript reviewers received the proofs in separate sessions. These are model reviews.

| Check | Independent result |
| --- | --- |
| Circular power-phase rank, Claude, blind | Derived an equivalent four-by-four determinant by lifting the four points to a surface of revolution. Recovered rank three for $b\ne0,2$, including the collinear case by a divided-difference argument. |
| Elliptical rank, Claude, blind | Tested infinitesimal similarities against four ellipse tangents and used the pencil of conics through the template. Recovered full rank for every noncollinear template in every open radial interval. |
| Rectangle phase criterion, Gemini, blind | Recovered the affine reciprocal-derivative obstruction, the need for injectivity to count vertex sets for perturbed arcs, and the distinct roles of labels and geometric copies. Its independent reduction of the exact Fermat model gave two indices and a matching upper bound using compact analytic families. We use a real-variable upper bound in the manuscript. |
| Fermat spectrum, Claude, blind | Derived the positive opposite-product constraint, excluded squares including the zero vertex, and produced nonsquare rectangles through a different angular parametrization and a two-dimensional lattice sector. |
| Full annular manuscript, Claude | **ACCEPT.** Checked both rank arguments, Brouwer stability, the four-window criterion, local asymptotics, the rough-arc length proof, and the explicit integer count. |
| Revised manuscript with Fermat spectrum, separate Claude session | **ACCEPT** for the two-index construction, the square obstruction, perturbation and counting conventions, and examples. This session treated the two general rank theorems as inputs; the other two blind derivations and the full manuscript referee checked those theorems. |

A further Claude referee gave **ACCEPT** for the global upper bound, independently checking exhaustion by four branches, algebraicity and nonvanishing of the second derivative, Rolle’s bound including repeated roots, and the finite number of integer pairs even for tiny rectangles.

A separate final Claude referee gave **ACCEPT** for the leading coefficient. It rederived the index-two parity lattice, the two direct labelings per nonsquare rectangle, the zero-area boundary of the difference regions, and the uniform multiplicity control through the small-diameter limit. In particular, the area formula counts unordered rectangles across the entire annulus.

An initial manuscript referee requested minor revision. We supplied the original finite-coil formula, localized uniform convergence to the compact chart interval, inserted the large-turn threshold, made the small-error quantifiers explicit, gave the midpoint neighborhood for the reciprocal-derivative test and the exact squared-radius bounds, and removed an unsupported geometric aside. Source attributions were checked separately from the mathematical reviews.

In addition to the scripts' internal negative controls, five changes were tested under the same optimized interpreter. Changing the label count by one, reversing a Jacobian entry, substituting $b+2$ for $b-2$, switching the Fermat parity condition, and replacing the ellipse by a circle in the clean-room script each produced the corresponding nonzero failure.
