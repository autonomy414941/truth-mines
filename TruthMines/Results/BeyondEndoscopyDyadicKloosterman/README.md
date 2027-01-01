# Beyond Endoscopy Kloosterman Dirichlet series over arbitrary number fields

## Result and scope

The theorem `unconditional_beyond_endoscopy_kloosterman_dirichlet_series`
proves the exact statement frozen in [Statement.lean](Statement.lean). For
every number field, every nonzero integral principal determinant parameter
`c`, every choice of local uniformizers and every choice of residue-class
representatives, the modified-Hilbert-symbol Kloosterman series has the
unconditional (unordered) double sum
$$
4^{[K:\mathbf Q]}\frac{\zeta_K(2z)}{\zeta_K(z+1)}
\prod_{\mathfrak p\mid(c)}
\sum_{j=0}^{v_{\mathfrak p}(c)} N\mathfrak p^{-jz},
\qquad \Re z>1/2.
$$
It is unchanged by multiplying `c` by a global unit. The whole-plane
meromorphic continuation is analytic on `Re(z)>0` except for the simple
pole at `1/2`. Its nonzero residue is exactly
$$
\frac{4^{[K:\mathbf Q]}\kappa_K}{2\zeta_K(3/2)}
\prod_{\mathfrak p\mid(c)}\sum_{j=0}^{v_{\mathfrak p}(c)}
N\mathfrak p^{-j/2},
$$
where $\kappa_K$ is the Dedekind-zeta class number residue. The factor
`1/2` is the Jacobian of `2z`.

The removal is **(Hyp-split)** in the evaluation in Emory–Espinosa–Kundu–Wong,
not the unrelated ideal-class constraint **(Hyp-div)** in their original
global trace-formula setup. We do not assert a full beyond-endoscopy trace
formula, functorial transfer, or any nonprincipal determinant parametrization.
The local even-discriminant condition is the genuine square congruence
modulo $4\mathcal O_v$, not a congruence modulo the square of a dyadic
uniformizer. Thus it applies at arbitrary dyadic ramification and inertia.
The theorem also includes literal pointwise independence of the summands
before any residue sum, for all integral (c), and permits singular
discriminants $\Delta=0$.

## Fidelity of the corrected dyadic series

The version-2 [§7.1, Theorem 7.1](https://arxiv.org/html/2404.10139v2#S7.SS1)
prints the normalized discriminant condition as a square modulo the
square of the local uniformizer. Its proof points directly to
[Espinosa, Proposition 9](https://arxiv.org/html/2402.08013v1#S4)
(the published article is the reference [Esp26] in EEKW,
[DOI 10.1007/s40316-025-00259-6](https://doi.org/10.1007/s40316-025-00259-6)).
That proposition identifies the divisibility condition on the quadratic
order index with divisibility of the discriminant by the squared ideal
and the quotient being a square modulo **4** at each prime above 2.
This is the order-index condition used by the formalized sum. In the
regular elliptic case it is therefore the explicit congruence predicate
for the divisor-of-order-index sum preceding the Poisson summation, not
an arbitrary alternative choice of modulus.

The difference at ramified primes is genuine. For example, over
$K=\mathbf Q(\sqrt 2)$ let $\pi=\sqrt 2$, $c=3$, $\mu=\pi$,
$\mathfrak d=(\pi)$ and $\mathfrak a=(1)$. The normalized
discriminant is $-5$, a square modulo $\pi^2=2$ but not modulo 4.
If $(a+b\sqrt 2)^2\equiv-5\pmod 4$ for integral 2-adic $a,b$,
then $a^2+2b^2\equiv3\pmod4$ forces both odd, while the
coefficient $2ab$ of $\sqrt2$ cannot be divisible by 4. Thus this
trace contributes to the printed condition but not to the corrected
one. At an unramified prime above 2 the ideals $(\pi^2)$ and $(4)$
coincide; for residue degree greater than one the set of squares
modulo that ideal must not be replaced by the two classes 0 and 1.
For instance, the square of a primitive cubic root of unity in the
unramified quadratic extension of $\mathbf Q_2$ is not one of those
two classes. These are elementary checks of the specification, not
additional claimed theorems.

[Definitions 7.3 and 7.6](https://arxiv.org/html/2404.10139v2#S7.SS2)
use the Hilbert symbol of a unit with a local uniformizer, zero on
nonunits, with the normalized discriminant multiplied by
$\pi_v^{-2v(\mathfrak d)}$ and raised to the exponent of the
other ideal. [Definition 8.12](https://arxiv.org/html/2404.10139v2#S8)
uses this product in the primed residue sum modulo
$4\mathfrak a\mathfrak d^2$.
[Definition 9.2 and Theorem 9.3](https://arxiv.org/html/2404.10139v2#S9)
then use the two ideal norms to the powers $z+1$ and $2z+1$.
Those definitions and normalization are retained, replacing only
the printed primed predicate by the congruence actually stated
in the cited order-index proposition. We evaluate precisely that
corrected extension of the arithmetic series, and do not claim a
formalization of the subsequent trace formula.

## Proof structure

* `DyadicConicHensel`, `DyadicConicIntegral`, and `DyadicSquareShift`:
  the sign defined by the actual projective conic is identified with the
  integral square criterion for a unit congruent to a square modulo 4.
  The proof uses the normalized Hensel equation over the actual complete
  DVR, including at dyadic places.
* `DyadicPlaces`, `DyadicLocalValuation`, `DyadicSummandInvariance`:
  compare genuine global ideal powers with the local valuations and prove
  uniformizer and coset invariance summand by summand.
* `QuadraticIdealCount`, `QuadraticSimpleRoots`,
  `QuadraticPowerQuotient`, `QuadraticRepeatedRoots`,
  `QuadraticReducedCoefficients`: identify the degree-one monic-shift
  stratum of the genuine ideal count with roots modulo a DVR power.
  A unit discriminant gives simple-root lifts. A repeated residue root
  gives either no overorder step or the exact two-degree normalized
  recurrence. This includes `Δ = 0`.
* `CompletionResiduePowers`, `IdealZetaCompletionComparison`,
  `PointwiseQuadraticBridge`: identify actual global, localized, and
  completed residue powers, and prove that the rank-two reduced ideal
  coefficient equals the weighted restricted-conic sum at every trace
  and every prime power.
* `GlobalKloostermanFactorization`, `LocalKloostermanSum`,
  `LocalKloostermanGrouping`: exact CRT factorization and finite grouping,
  retaining the dyadic modulus $4\mathfrak a\mathfrak d^2$ and comparing
  with the existing rank-two averaged ideal-zeta coefficient.
* `LocalKloostermanEstimates`, `LocalPairEuler`, `AbsoluteEulerTail`,
  `GlobalPairEuler`: the actual local Kloosterman sums have crude bounds
  at all primes and a two-root support bound for positive overorder
  exponents at primes not dividing `2c`. The existing genuine first
  averaged coefficient gives exact cancellation there. These prove a
  summable total absolute mass outside `(0,0)` over all prime places.
  Two independent ideal exponents are encoded by finite-support pairs
  before the analytic Euler expansion, not assumed to converge after
  grouping.
* `KloostermanContinuation`: the finite geometric factors are entire
  polynomials in  $q^{-z}$, with the normalized zeta continuation and
  the ordinary class-number residue. `Solution.lean` joins all clauses
  without extra assumptions.

## Primary references and prior art

* Melissa Emory, Malors Espinosa-Lara, Debanjana Kundu, and Tian An Wong,
  [Beyond Endoscopy via Poisson Summation for GL(2, K)](https://arxiv.org/abs/2404.10139v2),
  Definitions 7.3, 7.6, 8.12, 9.2, Remark 7.7, Remark 9.1, Theorem 9.3,
  and §2.6.4. The rank-two double Dirichlet series in their completely split
  dyadic case, with the original series in the half-plane Re(z) > 1, is
  the starting point. Their §2.6.4 explains the unsolved computation at
  arbitrary primes above 2. The present proof replaces that computation
  by exact normalized quadratic overorder recurrences.
* Malors Espinosa,
  [The Multiplicative Formula of Langlands for Orbital Integrals in GL(2)](https://arxiv.org/abs/2402.08013v1),
  Proposition 9. The quadratic overorder discriminant congruence here
  uses the modulus 4 even at ramified dyadic primes.
* J.-P. Serre, *A Course in Arithmetic*, Ch. III, §1.1. The quadratic Hilbert
  symbol is defined by solvability of its projective conic.
* Hatice Boylan and Nils-Peter Skoruppa,
  [A classical approach to relative quadratic extensions](https://arxiv.org/abs/2208.03515),
  Theorems 14 and 17. Their quadratic-discriminant character and associated
  ideal-count formula are important prior art for the nonsingular local
  coefficient comparison. The present theorem uses the literal restricted
  Hilbert-conic BE summands, also at the singular discriminant.
* Warade,
  [Jacquet–Zagier treatment of the beyond endoscopy trace formula for GL2](https://arxiv.org/abs/2609.01990v1),
  Lemma 11.1. It evaluates the corresponding rational-field double
  series for integer determinant parameters. Its powers and zeta quotient
  match the rational specialization of this result after setting the
  present variable to twice Warade's variable minus one.
  We make no claim of novelty for that rational formula.
* Taiwang Deng and Malors Espinosa,
  [Yun's zeta function and the overorder zeta function for Gorenstein cubic orders](https://arxiv.org/abs/2608.22431v1),
  Theorems 1.1–1.2 and §10. Their uniform cubic local calculation uses
  overorder weights and averaged Hermite-normal-form congruences, and the
  authors point to the same strategy for the rational rank-two setting.
  Its explicit local series is defined through cubic orders over the
  p-adic integers, rather than the literal restricted-conic summands with
  arbitrary dyadic ramification considered here. This is relevant
  structural prior art; the general ideal-count machinery is not a new
  claim of this package.
* [HigherRankBeyondEndoscopy](../HigherRankBeyondEndoscopy/README.md),
  previously adopted in this repository, proves the genuine averaged
  monogenic ideal-zeta coefficients and their Euler series at every rank.
  We directly reuse its rank-two specialization, local ideal
  decompositions, first coefficient, and absolute Euler expansion.
  We do not claim novelty for that already evaluated grouped series:
  the additional mathematical content in this package is the pointwise
  conic/overorder bridge with arbitrary dyadic behavior, and the
  convergence of the original double ideal series without grouping.

### Coefficient comparison

For a nonzero quadratic discriminant, the weighted sum in
`localReducedIdealCoeff_two_eq_hilbert_sum` has the same prime-power
shape as the discriminant character in Boylan–Skoruppa, equation (6),
with the square divisor weight and the admissibility congruence
modulo 4. Their Theorems 14 and 17 are substantial prior work for
this comparison. We identify the terms directly with the projective
conic definition in the BE series. The zero discriminant is covered
by the same recurrence, not asserted to be independently novel.

As a check on the already known averaged factor, in the residue
ring modulo a uniformizer power $k$, the equation
$x^2-\mu x+c=0$ is equivalent to $xy=c$ with $y=\mu-x$.
If $q$ is the residue cardinality and $e=v(c)$, counting
the valuations of $x$ gives the normalized trace average of the
root count as $1+k(1-1/q)$ for $k\le e$ and
$(e+1)(1-1/q)$ for $k>e$. The reduced coefficient recurrence
in `QuadraticReducedCoefficients` is $C_{k+1}+C_k=\rho_{k+1}$.
Consequently the grouped factor is not a distinct new calculation.
The step not furnished by that averaging identity is its connection
to the individual conic weights and the absolute summability of
the *ungrouped* ideal pairs. In particular, at primes outside $2c$,
`localPairTail_good_bound` gives a total absolute local tail
$O_\sigma(q^{-1-\sigma}+q^{-2\sigma})$ for $\sigma=\Re z>1/2$.
This is the summable estimate used before the global Euler product.

The [statement](Statement.lean) is the source of truth for the exact scope.

The actual averaged local monogenic Dirichlet factor and evaluated prime Euler product are shared directly from `TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.PrimeEulerProduct`; the dyadic proof no longer imports another result package’s local or global proof modules.
