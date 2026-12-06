# Source comparison and verification

The closest predecessor is Kevin Dao's November 2026 preprint. Its
Theorem 1.2 (v2) proves mixed very ampleness for $s=1$, $k\ge r+2$.
Duality of Grassmannians also covers $s=r-1$ at length two. Its
equation (2.3) gives the obstruction $m\mu_{\min}(U)+\deg B\le
1+1/\operatorname{rk}U$ at length two. Proposition 2.4 supplies the
two estimates interpolated in the proof here. Chen, Küronya, Mustopa
and Stix give sharp results for global generation on projective
bundles. The contributions here are the colength estimate for arbitrary
finite schemes, the sharp mixed threshold for each Grassmannian type,
and the description of every failing scheme at the borderline for
length at least two. The search below located no statement of this
combination. [Dao, v2](https://arxiv.org/html/2611.09532v2) ·
[Chen, Küronya, Mustopa and Stix, Theorems 3.6 and 3.8](https://arxiv.org/html/2405.11099v1#S3.SS2)

## Primary sources checked against the statements used

| Source | Scope and relevant statement |
| --- | --- |
| Alzati, Bertolini and Besana | For projectivizations over an elliptic curve, they obtain numerical very-ampleness criteria, including separate rank-three cases according to the degree modulo three and decomposability. This is earlier overlap with the elliptic, length-two special case. [Original paper, introduction and Theorem 4.5](https://arxiv.org/pdf/alg-geom/9702013) |
| Park | For projective bundles, the paper proves Mukai-type syzygy bounds when the bundle rank is at least the genus and its minimal slope is integral. Its sharpness examples include higher-dimensional ruled varieties. [Original abstract](https://arxiv.org/abs/math/0401027) |
| Biswas and Parameswaran | Equation (3.5) defines the threshold using a Harder–Narasimhan block and the full degrees below it. Proposition 4.1 gives the two extremal nef rays. In characteristic zero the normalized threshold is the sum of the smallest $s$ slopes of $E$. [*Nef cone of flag bundles over a curve*](https://arxiv.org/pdf/1302.2390) |
| Atiyah and Chirvasitu | Atiyah's Theorem 7 gives indecomposable bundles on an elliptic curve for all ranks and degrees. Chirvasitu's Remark 1.4 recalls their semistability. Theorem 2.7(1) gives surjections between indecomposables when the source rank is larger and its slope is strictly smaller. [Atiyah](https://math.berkeley.edu/~nadler/atiyah.classification.pdf#page=21) · [Chirvasitu](https://arxiv.org/html/2407.07344v1) |
| Biswas, Hanumanthu, Nagaraj and Newstead | The paper computes Seshadri constants on Grassmann bundles for specified quotient ranks and Harder–Narasimhan data of a nonsemistable bundle. [Abstract and hypotheses](https://arxiv.org/abs/1803.08648) |
| Saha, Mukherjee and Barik (September 2026) | Their Ulrich bundle construction assumes a semistable $E$ and works “for every very ample polarization” of the specified Plücker form. Very ampleness is a hypothesis there. [Abstract](https://arxiv.org/abs/2609.15068) |
| Ye and Zhu (2020) | Their dimension-five theorem proves freeness of $K_X+6L$ for an ample $L$. [Original preprint](https://arxiv.org/abs/1511.09154) · [Published article](https://www.sciencedirect.com/science/article/pii/S000187082030236X) |
| Bangere and Lacini (2025) | Their Duke paper records that “The very ampleness of adjoint linear series is not known even for threefolds.” Its syzygy theorem assumes an ample base-point-free line bundle. [Published article](https://doi.org/10.1215/00127094-2024-0035) · [Authors' preprint](https://arxiv.org/abs/2302.02517) |
| Pilastro (November 2026 revision) | Theorem 0.1 concerns “a general element in any connected component” in the specified moduli spaces of polarized hyperkähler manifolds of $K3^{[n]}$ and generalized Kummer types. Under the stated degree and divisibility bounds it gives very ampleness of the $(n+2)$nd power, and under stronger bounds of the polarization itself. Here $n$ is half the dimension. [Theorem 0.1, v2](https://arxiv.org/html/2602.12439v2) |
| Siu (2026) and Lu (May 2026) | Siu proves prescribed jet separation at a dimension- and jet-dependent effective bound, described as “with a weaker bound” in the abstract. Lu's multipoint Newton–Okounkov criterion imposes simplex-containment hypotheses on the infinitesimal bodies. [Siu, published article](https://doi.org/10.1007/s10114-026-6229-8) · [Lu, abstract](https://arxiv.org/abs/2605.25185) |
| Han (September 2026) | Theorem 1.1 gives global generation for $m\ge\lceil C_0 n\rceil$ with $C_0=1.77629988\ldots$. Theorem 5.4 addresses “distinct closed points” and has an additional term depending on their count. [Theorems 1.1 and 5.4, v2](https://arxiv.org/html/2609.01574v2) |
| OpenAI (September 2026 manuscript) | The main theorem asserts global generation at $n+1$ and derives it for every larger integer. Its introduction explicitly says “it does not assert separation of points or tangent directions”. The proof here uses no part of that manuscript. [Original TeX, immediately after the main theorem](https://github.com/openai/math/blob/main/preprints/Fujitas-freeness-conjecture-September-23-2026/build/main.tex) |

## Registry and arithmetic checks

The [unedited registry report](prior-work.md) includes all twelve venues.
Its cache was populated during this search. The Zenodo request timed
out with the default client header. A retry of the same URL returned
HTTP 403, after which the checker's built-in DataCite search of the
Zenodo DOI prefix supplied the result. The unmodified checker then
produced the saved report. The arXiv and OpenAlex hits include Dao and
the related Grassmann-bundle papers listed above.

Run the numerical check from the repository root:

```sh
python3 -E -B -O experiments/grassmann-bundle-adjoints/verify_threshold.py
```

The script uses exact rational arithmetic to minimize over the
integral fibre degrees and base twists for each sampled slope profile.
It also checks when equality is possible one summand below the coprime threshold. Its negative controls restrict to an elliptic section or a Plücker line
and test the count one below the threshold. These are checks of the
numerical steps. The arguments about arbitrary curves, schemes and
vector bundles are in the [proof](README.md).

## Blind derivations and manuscript reviews

A Claude run received the Grassmann-bundle question at fixed ranks and
a suggestion to examine coprimality. It was given neither a threshold
nor a proof. For length at least two it predicted the exact formula
in the theorem and independently derived both sharpness constructions.
It left the elliptic quotient existence for interior ranks open and
proved only restricted upper bounds. Its calculation agrees with the
formula; the colength lemma in the manuscript supplies the missing
uniform upper bound.

A Claude reviewer received the proof and reconstructed the colength
inequality, both slope bounds and both sharpness examples. It recovered
equality in the colength bound on the elliptic section. Its main
dependency question concerned the elliptic surjection in arbitrary
ranks. The unequal-rank clause in Chirvasitu's Theorem 2.7(1) supplies
that surjection. The review prompted an explicit reference to the
interior of the nef cone and to semistability of tensor products.

Gemini independently reviewed the same threshold manuscript. It checked
the finite base change on mixed nonreduced schemes, the saturation and
slope argument, and the elliptic example. We clarified the fibre-length
inequality and the choice of a nonvanishing linear form.

A separate Claude review of the borderline criterion checked both
directions, including equality of the colengths. We made the passage
from the ambient section to a Grassmann section explicit by locally
trivializing the Plücker equations. The review also suggested that
the quadratic slope inequality might hold at length one. For
$\ell=1$ its left side is $2v+1$, which is at least $2v+2/r$ for
$r\ge2$. The borderline criterion above uses $\ell\ge2$.

A Claude run given only the broad Fujita problem independently recovered
very ampleness and the elliptic sharpness example for projective bundles
and repeated summands. Its polar-map argument also located length-two
failures at $k=r+1$ on sections of $L$-degree one. The projective-bundle
upper bound is already in Dao; the run did not derive the full
Grassmann-bundle or mixed-summand theorem.

In a blind construction task, Claude correctly obtained the elliptic
section obstruction at $k=r-s+\ell$ by taking both bundle degrees equal
to one. It missed the optimization over $\deg E$ and the base twist.
Its proposed fibre obstruction also overcounted by one: a Plücker line
of degree $\ell-1$ does separate length $\ell$. A fresh blind run was
then given the three integer constraints, with all degrees free and no
claimed optimum. It derived $-r<s\deg E-r\deg F<0$, minimized this
integer at $1-r$ using coprimality, and recovered $k=r+\ell-1$.

A blind attempt at the colength lemma identified degree-one evaluation
but took its image for $U$. That image is torsion on the curve and
cannot supply a positive-rank quotient. In the proof, $U$ instead
comes from the radical of the generic symmetric form. The evaluation
kernel controls the degree of the full-rank subsheaf $U'$ of $U$.

Two in-memory mutations of the arithmetic verifier tested its ability
to distinguish the thresholds. Removing the coprime correction failed
at $(r,s,\ell)=(2,1,1)$. Applying it to all ranks failed the sharpness
control at $(4,2,1)$.
