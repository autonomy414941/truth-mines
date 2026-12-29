# Free cumulants, free independence and the free central limit theorem

**Primary reference:** A. Nica and R. Speicher, *Lectures on the
Combinatorics of Free Probability*, London Mathematical Society Lecture
Note Series 335, Cambridge University Press (2006),
[authors' complete edition](https://rolandspeicher.com/wp-content/uploads/2020/06/nica-speicher-book.pdf).
The moment–cumulant relation (11.7), Proposition 11.15, Theorem 11.16
(p. 183), the adjacent-pair case of Theorem 11.12 (products as
arguments), and Proposition 12.3 (addition of free cumulants) are
formalized here, together with the complete scalar and multidimensional free
central limit theorems (Lemma 8.9, Theorems 8.10 and 8.17, pp. 123–129).

The ambient space is a genuine complex unital algebra with a complex
linear normalized expectation `φ` (the assumption `φ 1 = 1`).
No positivity or trace hypothesis is imposed. A family of unital
subalgebras is freely independent when every nonempty ordinary alternating
word of centered elements has vanishing expectation.

Noncrossing partitions are actual Mathlib `Finpartition`s of finite
linearly ordered sets with the usual no-alternating-crossing condition.
We use the native refinement order, block restriction and bind, finite
incidence algebra and its Möbius function. The moments of a partition
are products, over its actual blocks, of the expectation of each ordered
(noncommutative) product. The cumulants are **defined** by the genuine
Möbius inversion on this poset, rather than assumed to satisfy a
moment–cumulant relation. The order-zero empty-partition value is a
convenient empty product; the usual free cumulants are the positive-order
ones.

## Main results

* `cumulantPart_factor`, `momentPart_sum`: the actual partition
  cumulants factor over their blocks and invert the partition moments.
  The proof uses the refinement–block partition equivalence and
  Mathlib's exact incidence algebra inversion.
* `freeCum_update_add`, `freeCum_update_smul`, `freeCumulantML`:
  actual cumulants are multilinear; `freeCum_unit` proves that a unit
  argument annihilates every order at least two and `freeCum_centered`
  proves simultaneous centering invariance.
* `cumulantPart_adjacent_product`, `freeCum_adjacent_product`: exact
  adjacent-pair multiplication formula, summing over genuine noncrossing
  partitions whose contraction is the chosen partition of the shorter
  word.
* `freelyIndependent_iff_mixedCumulantsVanish` (Theorem 11.16):
  for arbitrary families of unital subalgebras, ordinary free independence
  is equivalent to the vanishing of **every** mixed cumulant. The statement
  uses all positive orders and the usual finite ordinal coordinates, with
  no centering or alternation restriction on the mixed cumulant. The more
  general forward and reverse lemmas transport canonically to any finite
  linearly ordered index set.
* `freeCum_add_free`: the cumulants of a sum of free elements are the
  sums of their respective cumulants at every positive order. This is the
  coefficientwise addition law (Prop. 12.3), without an assertion of
  analytic convergence of an R-transform.

The forward implication of Theorem 11.16 uses induction on order. In
the alternating case, center the entries and use an interval block of
each noncrossing partition, forcing a singleton in the monochromatic
case. In the nonalternating case, contract an adjacent same-color pair
and apply the exact adjacent-product formula. The smaller merged
cumulant still has mixed colors; every proper partition in its
contraction fiber contains a mixed block. All terms except the top
cumulant therefore vanish by induction. Conversely, expand any centered
alternating moment using genuine block cumulants. Mixed blocks vanish
by hypothesis and monochromatic partitions have a centered singleton.
Order-preserving reindexing is proved through a map/preimage
equivalence of actual partitions, so the ordinary all-orders condition
applies to every block.

| Module | Contents |
|---|---|
| `Noncrossing` | Native finite partitions, noncrossing predicate, interval block, finite refinement intervals |
| `AdjacentContraction`, `Refinement` | Adjacent contraction/expansion adjunction; native block refinement equivalence |
| `Cumulants`, `OrderedWord` | Möbius definition, exact moment inversion and factorization, ordinary ordered products |
| `CumulantLinearity`, `Singleton`, `Centering` | Multilinearity, singleton removal, unit and centering laws |
| `AdjacentProduct` | Exact contraction-fiber formula for an adjacent product argument |
| `AlternatingWords`, `Relabel` | Genuine alternating words, monochromatic singleton, order-preserving coordinate invariance |
| `MixedCumulants`, `AdditiveCumulants` | Both directions of Theorem 11.16, native multilinear map, cumulant addition |
| `CentralLimit` | Joint cumulant additivity and exact normalized-sum formula; every mixed moment converges to the noncrossing Wick formula |
| `SemicircularFamily` | Actual selfadjoint limit family in the generated star subalgebra of a product algebra; positive normalized limit state and joint convergence |
| `Pairings` | The genuine noncrossing pair-partition decomposition and Catalan enumeration |
| `ScalarCentralLimit` | One-variable CLT to a real compactly supported semicircular law, in all moments |

## Free central limit theorem

The input consists of arbitrarily many sequences of centered elements,
whose families at distinct sample indices belong to free unital
subalgebras and have identical joint moments. Normalization uses the
first `N+1` samples divided by the real square root of `N+1`.
`free_central_limit_ordered` proves convergence for every finite ordered
word: the surviving terms are exactly the genuine noncrossing pair
partitions, each weighted by the ordered covariance of the two entries.

For selfadjoint inputs in a complex star algebra with a normalized
positive expectation, `free_central_limit` realizes the limit in the
native star subalgebra of the sequence algebra generated by the
normalized sums. Every polynomial element has a convergent expectation,
so the limiting expectation is linear, normalized and positive on
`star a * a`. The actual selfadjoint generators have all joint moments
of the semicircular family with the original covariance. This gives
Theorem 8.17, not merely a separate marginal limit.

`pairing_card_catalan` and `pairing_card_even` formalize Lemma 8.9 via
a bijection: the partner of the first vertex is at odd distance and
splits the remaining vertices into independent inner and outer pairings.
Odd-sized sets admit no pair partition. The one-dimensional specialization,
`free_central_limit_scalar`, is the moment formulation of Theorem
8.10. The target probability measure is the real pushforward of the
existing normalized semicircle Haar weight in
`GaugeTheory.CircularUnitaryEnsemble.SemicircleMoments`, under
`v ↦ 2 σ Re(v₀₀)`. Its even moments are exactly
`catalan m * σ^(2*m)`, its odd moments are zero, and its support is
contained in the interval of radius `2 * |σ|`. These are the standard
semicircle moments in Proposition 2.15 and equation (2.15); no closed-form
density identity or stronger mode of convergence is claimed here.

This is classical algebraic free probability, complementary to the
already established deterministic Haar-rotation asymptotic freeness.
It does not assert a continuum gauge-theory construction, mass gap,
or new external result.


## Free multiplication and the Kreweras complement

The complete moment and cumulant formulas of Nica--Speicher, Theorem
14.4, equations (14.3) and (14.4), pp. 226–227, are formalized for any
two free families, in arbitrary order and at every positive order.

* [`Kreweras.lean`](Kreweras.lean): each gap has its exact interval-cut
  signature, using the endpoints of every chord within a partition
  block. The actual signature classes form a noncrossing partition.
  `kreweras_maximum` proves that this is the greatest partition
  compatible with the original one in the genuine alternating order
  on the native lexicographic product `α ×ₗ Bool`. No complement
  operation or its maximality is assumed.
* [`InterleavedPartitions.lean`](InterleavedPartitions.lean): actual
  monochromatic interleaved noncrossing partitions are in bijection
  with an original partition and a refinement of its complement.
  Their block cumulants factor on the two ordered sides.
  `free_multiplication_moment` proves (14.3).
* [`KrewerasConnectivity.lean`](KrewerasConnectivity.lean):
  `kreweras_card_sum` proves that the numbers of blocks of a
  noncrossing partition and its complement sum to the number of
  vertices plus one, for every nonempty finite ordered set. The
  actual block-incidence graph is connected; distinct nonmaximum gaps
  give the lower bound on the number of complementary blocks, and
  the native graph edge bound gives equality.
  `joinConnected_iff_kreweras` characterizes the maximal compatible
  partition by connectedness of the paired blocks.
* [`AllPairsCollapse.lean`](AllPairsCollapse.lean): adding all adjacent
  pair identifications and taking the genuine equivalence closure
  preserves the noncrossing property. Paired inflation is its right
  adjoint with respect to refinement (`allPairsCollapse_le_iff`).
* [`MultiplicativeCumulants.lean`](MultiplicativeCumulants.lean):
  `cumulantPart_allPairs_product` proves the exact joint product formula
  on every noncrossing partition using native Möbius inversion of the
  actual contraction fibers. For the top partition, only complementary
  pairs survive the mixed cumulant vanishing and connectedness
  requirements. The resulting `free_multiplication_cumulant` is the
  full (14.4), with the ordered arbitrary values in the two free
  families, not just repeated powers of two elements.

These are the classical combinatorial multiplication formulas, without
an analytic S-transform convergence claim or a new external result.

## Independent Gaussian unitary ensembles

**Primary references:** J. A. Mingo and R. Speicher, *Free Probability
and Random Matrices* (Springer, 2017),
[authors' edition](https://rolandspeicher.com/wp-content/uploads/2019/02/mingo-speicher.pdf),
Chapter 1, Lemma 1.9 (the full colored noncrossing pairing limit), Chapter 4,
§4.1, equation (4.2) (joint convergence to free semicircular elements), and
Chapter 5, Remark 19 (the summable normalized covariance argument for almost
sure convergence). The matrix model is the actual Hermitian symmetrization
of a standard complex Ginibre matrix, scaled by (1/\sqrt{N}): equivalently
((Z+Z^*)/\sqrt{2N}) for independent variance-one complex Gaussian entries.
This is the usual GUE construction, also described in the Gaussian unitary
ensemble discussion of [arXiv:2011.02994](https://arxiv.org/abs/2011.02994).
Different colors have independent Gaussian coordinates. The diagonal
variance is (1/N) and the off-diagonal real and imaginary component
variances are (1/(2N)).

* `GaussianWick.gaussian_wick` proves the full Gaussian pairing formula for
  arbitrary ordinary homogeneous linear combinations of the independent
  coordinates and their conjugates. The expectation is the genuine
  Bochner integral of the evaluated polynomial.
* `GaussianWick.cycle_card_eq_iff_nc` is the exact extremal cycle-count
  characterization of noncrossing pairings, using actual permutation
  cycle quotients, the adopted Kreweras complement, and an actual finite
  graph tree/bridge argument.
* `GaussianWick.expectation_permTrace` is the exact finite-rank formula
  for all permutation trace networks, with ordinary matrix entries, all
  colors, and all pairings; `gueWordTrace_expected_limit` and
  `gueLaw_expected_limit` prove the colored free semicircular limit of
  every normalized word, including the empty word.
* `permTrace_covariance_connected` identifies the exact two-trace covariance
  with pairings having a connection between traces. `normalized_trace_variance_bound`
  proves the full complex-centered squared norm variance is at most the
  number of pairings of the doubled word divided by (N^2).
* `gue_asymptotic_freeness_almostSure` proves simultaneously for every
  word length and every color word the almost-sure convergence of normalized
  traces, for any coupling across ranks with the actual GUE family law at
  each rank. No rank-to-rank independence or operator-norm bound is assumed.

This is the classical joint moment and almost sure asymptotic freeness
theorem, not strong operator-norm convergence or a novel result.

## The formal S-transform

**Primary reference:** A. Nica and R. Speicher, *Lectures on the
Combinatorics of Free Probability* (2006), Lecture 18, Definition 18.15,
Remark 18.16 equation (18.13), and Corollary 18.17 equation (18.14);
see also J. A. Mingo and R. Speicher, *Free Probability and Random
Matrices* (2017), §4.5.3, Theorem 23
([authors' edition](https://rolandspeicher.com/wp-content/uploads/2019/02/mingo-speicher.pdf)).
The paper theorem here is the formal power-series multiplicativity of
Voiculescu's S-transform, for free elements of an arbitrary complex
unital algebra with a normalized linear expectation and nonzero first
moments. This is not an analytic convergence assertion.

`STransform.momentSeries` is the genuine positive-order scalar moment
series. `momentInverse` uses Mathlib's canonical compositional inverse,
and `sTransform` is the formal series satisfying
$X S_a=(1+X)\chi_a$ where $\chi_a$ is that inverse. The division by $X$
is an ordinary coefficient shift, not a formal division by a nonunit.
`sTransform_const` and `sTransform_isUnit` prove the exact constant
coefficient and unit property.

The proof is the elementary formal resolvent approach. Ordinary complex
expectations extend coefficientwise to formal series over the genuine
noncommutative algebra. The adopted free independence predicate then
annihilates every alternating nonempty centered coefficient word.
After taking the standard compositional inverses, each normalized
resolvent has expectation one, so subtracting one gives genuinely
centered series with zero constant coefficients. The shifts of those
series are also centered. The actual noncommutative resolvent identity,
its inverse, and the finite-coefficient geometric expansion of the middle
factor are proved by ordinary power-series algebra. All nonconstant
alternating terms vanish; the remaining identity gives the correct
compositional inverse of the product's moment series.

`STransform.sTransform_mul` proves $S_{ab}=S_a S_b$ under exactly the
ordinary free-independence and nonzero-mean conditions; in particular the
first moment of $ab$ is the product of those of $a,b$ and is nonzero.
The approach uses native Mathlib formal power series, their unit inverses
and substitution inverses, and the existing Core definition of free
independence; it does not postulate a boxed-convolution or transform law.

## The canonical formal R-transform

**Primary references:** A. Nica and R. Speicher, *Lectures on the
Combinatorics of Free Probability* (2006), Lecture 12, Theorem 12.5 and Lecture 16, Theorem 16.15
(the scalar specialization of the moment–cumulant functional equation);
R. Speicher, *Free Probability Theory and Random Matrices* (2013),
Theorem 3.7 and the preceding noncrossing root-block decomposition
([author's notes](https://www.math.uni-sb.de/ag/speicher/surveys/speicher/bielefeld.pdf)).
The corresponding S-transform relationship is in Nica–Speicher,
Lecture 18, Remark 18.16.

The construction is for any complex unital algebra with a normalized
complex-linear expectation; it does not require positivity, traciality
or a topological algebra. It is the formal expansion at infinity,
not an analytic convergence or continuation theorem.

* `RootBlock.rootDecomposition` is a genuine bijection: a noncrossing
  partition of a positive-length ordered word is determined by the
  composition whose starts constitute the initial point's block, and
  independently by the noncrossing partitions on all complementary
  gaps. The composition and its canonical embeddings are Mathlib's
  `Composition`; each gap is a concrete subset of the same ordered word.
  `sum_root_weights` proves the weighted factorization.
* `RootBlock.coeff_pow_compositions` identifies the coefficients of the
  powers of a zero-constant series with positive-composition weights,
  directly through Mathlib's coefficient convolution antidiagonal.
  `cumulantSeries_moment_equation` combines this with the actual
  noncrossing moment–cumulant formula to give
  $C_a(XM_a(X))=M_a(X)-1$, where $M_a$ includes the constant moment
  and $C_a$ has the nth free cumulant at degree n for positive n.
* `RTransform.reciprocalCauchy` is $F_a(X)=XM_a(X)$, the Cauchy
  transform in reciprocal coordinate. Its composition inverse is
  `cauchyInverse`, with both inverse identities proved and linear
  coefficient one. Its unit slope $l_a$ satisfies $Xl_a=F_a^{-1}(X)$.
  The canonical R-transform is the coefficient shift of $l_a^{-1}-1$,
  so the inverse Cauchy transform is $X^{-1}+R_a(X)$ (the pole-removed
  equality is `cauchyInverse_mul_regular`).
* `X_mul_rTransform_eq_cumulantSeries` and `rTransform_coeff`
  identify this specific formal inverse-Cauchy definition, in every
  degree, with the existing Möbius-inversion free cumulants, not a
  second definition of cumulants. `rTransform_add` proves Voiculescu's
  additivity for arbitrary freely independent elements by reusing
  `freeCum_add_free`. `rTransform_sTransform_inverse` identifies
  $XR_a(X)$ and $XS_a(X)$ as mutual composition inverses whenever
  the first moment is nonzero.

No analytic Cauchy transform, analytic continuation, or support
assumption is asserted at this formal algebraic level.

## The free Poisson limit theorem

**Primary reference:** A. Nica and R. Speicher, *Lectures on the
Combinatorics of Free Probability* (2006), Lecture 12, Proposition
12.11 and equations (12.14)–(12.15). See also J. A. Mingo and R.
Speicher, *Free Probability and Random Matrices* (2017), Chapter 2,
Definition 2.11 and the free Poisson examples.

* `MarchenkoPastur.mpLaw r` is the actual Marchenko–Pastur measure
  of rate $r^2$ for $r\ge0$. Its continuous component is the probability
  semicircle measure of variance $r^2$, translated by $1+r^2$ and
  reweighted by $r^2/x$ (`mpContinuous_shifted_density`). The atom has
  mass $\max(1-r^2,0)$ at zero. At $r=1$ the weighted representation has
  a continuous extension in the circle variable (not in the rate parameter); Haar Fourier orthogonality with a
  uniformly bounded geometric remainder gives its exact mass
  $\min(r^2,1)$. `mpLaw_probability`, `mpLaw_zero_atom` and
  `mpLaw_supported` prove normalization, the precise atom and compact
  support on the nonnegative axis, including both endpoints.
* `mpState` is the actual polynomial expectation of this probability
  measure. The exact moments of the semicircle give the Catalan
  generating-function equation. The scalar translation identity and
  shifted moment equation, together with the reciprocal Cauchy
  substitution theorem, prove `mpState_cumulant`: every positive-order
  free cumulant is $r^2$. `mpLaw_moments` identifies all its moments
  with the true noncrossing partition weights.
* `freePoissonLaw rate alpha` is the image of that measure (with
  $r=\sqrt{\mathrm{rate}}$) by multiplication by the real jump size
  $\alpha$. `freePoissonState_cumulant` proves exactly the prescribed
  cumulants $\mathrm{rate}\,\alpha^n$ for every positive order and
  all nonnegative rates and real jumps, also zero or negative jumps.
* `freePoisson_limit` proves the free Poisson limit theorem for
  arbitrary freely independent triangular Bernoulli rows, with
  each row allowed a distinct complex probability algebra. The
  Bernoulli moments need only hold eventually. The existing mixed
  cumulant vanishing and finite sum theorem give the cumulants of
  the row sums; Möbius inversion makes every degree of the scaled
  Bernoulli cumulants a finite expression whose top block is the
  sole surviving term. All sum moments converge to those of the
  actual free Poisson probability measure.

This is a theorem of convergence in moments, not a new physical
mass-gap theorem or a claim about finite random Wishart matrices.

## Complex Wishart Marchenko–Pastur theorem

**Primary reference:** J. A. Mingo and R. Speicher, *Free Probability
and Random Matrices* (2017), §4.5.1, equation (4.18) and Exercise 12,
and §4.1 for the variance-to-almost-sure method. The classical
Marchenko–Pastur theorem is stated here for standard complex Gaussian
entries with the free-Poisson normalization $W=XX^*/N$.

* `Wishart.wishartMatrix N M z` is the actual $N\times N$ Hermitian
  positive semidefinite sample covariance of the $N\times M$
  matrix of standard complex Gaussian coordinates. `wishartMoment`
  is its ordinary normalized matrix trace, including order zero.
  The exact alternating two-color index assignment counts row and
  column cycles of the boundary permutation composed with the
  actual Wick pairing involution. `wishartMoment_expectation`
  gives the full finite normalized Wick sum, an equivalent
  pair-partition form of the genus expansion.
* `WishartWeights.weightedPairMoments_mp` identifies the weighted
  noncrossing Wick pairings with the true Marchenko–Pastur moments.
  Each column cycle has a unique odd descent, giving the exact
  equality `oddCycle_card_leftEven`. The alternating inner/outer
  Catalan recurrences lead to the native quadratic moment equation.
  The existing pairing graph theorem eliminates every crossing
  pairing from the limit. `wishart_expected_nc_limit` is exactly
  the expected trace limit in (4.18), and `wishart_expected_limit`
  states it using the adopted probability measure.
* `wishTraceRaw_covariance` factors the disconnected Wick terms and
  leaves only pairings joining two trace boundaries. Their combined
  cycle count yields the inverse-square estimate
  `wishartMoment_variance_bound`. With bounded aspect ratio this is
  summable in the row dimension. `marchenko_pastur_moments` proves
  convergence in expectation and almost surely for all moment
  orders simultaneously, for every limit $M/N\to c\ge0$ and
  arbitrary coupling across sizes.
* `empiricalEigenvalues` counts the genuine Mathlib eigenvalues with
  their multiplicities as a probability measure; the native
  spectral theorem proves `empiricalEigenvalues_moment`.
  `weak_of_nonnegative_moments` uses Mathlib’s characteristic-function
  Taylor bounds and Lévy continuity theorem to upgrade all-moment
  convergence to weak convergence for compactly supported
  nonnegative limits, without exponential-moment assumptions.
  `marchenko_pastur_weak_almostSure` proves the actual empirical
  spectral measure converges almost surely, in the native
  `ProbabilityMeasure` topology, to `mpProbability (sqrt c)`.
  The atom at zero and continuous component are those of the
  already-proved Marchenko–Pastur law.

The theorem is for the classical complex Gaussian Wishart ensemble
(including zero aspect ratio); it does not assert edge-eigenvalue
convergence or a universality theorem for non-Gaussian entries, and
does not claim a new physical Yang–Mills mass-gap theorem.

## GUE second-order limiting distribution

**Primary reference:** J. A. Mingo and R. Speicher,
[*Free Probability and Random Matrices*](https://rolandspeicher.com/wp-content/uploads/2019/02/mingo-speicher.pdf)
(2017), Chapter 5, §5.1, Definition 2 and Theorems 8, 9 and 11;
§5.2 for the extension to independent GUE colors. This package proves
the second-order limiting distribution for arbitrary positive-length words
in a finite independent Gaussian unitary family with its actual matrix
trace, not just powers of a single matrix or abstract formal words.

* `classicalCumulant` is the ordinary joint cumulant defined by Möbius
  inversion on the lattice of all set partitions. Its order-two case
  is proved to be ordinary bilinear covariance (`classicalCumulant_two`).
  `classicalCumulant_grouped_wick` proves connected Wick cancellation:
  grouping pairings by the components they induce on the trace
  boundaries and applying the partition Möbius identity leaves exactly
  the connected pairings.
* `connected_pairing_euler` proves the Euler bound in Theorem 9 for
  any full Wick pairing connected with a boundary permutation. The primal
  and dual incidence matrices of the actual pairing share their edge
  index; the dual boundary telescoping identity gives orthogonality.
  Their kernels are precisely the constant potentials, and the matrix
  rank inequality yields the required bound on the sum of boundary and
  face cycle counts.
* `traceBoundaryCumulant_connected` gives the exact finite-size joint
  cumulant of products of actual trace integrals and arbitrary true
  boundary cycles as a connected color-respecting Wick sum.
* `gueWordJointCumulant` specializes those boundaries to disjoint
  ordinary matrix words of any positive lengths. It uses unnormalized
  matrix traces and the adopted independent GUE probability measure.
  `gueWordJointCumulant_two_covariance` identifies its two-argument
  instance directly with ordinary covariance of those traces.
* `gueWordJointCumulant_second_limit` proves that for two words their
  covariance tends to the number of color-respecting connected annular
  noncrossing pairings, expressed by the algebraic genus-zero criterion
  of Theorem 8. `gueWordJointCumulant_higher_vanish` proves the
  simultaneous theorem for every joint cumulant order greater than two:
  its limit is zero. The existing `gueWordTrace_expected_limit`
  supplies the normalized first-order moment limit. Together these are
  the second-order limiting distribution of the genuine colored GUE
  family in the sense of Definition 2.

No deterministic-matrix extension, full second-order freeness for
arbitrary ensembles, or analytic weak convergence of the fluctuation
law is claimed by these cumulant limit theorems.

## Multiannular Wishart trace cumulants and second-order asymptotics

**Primary reference:** J. A. Mingo and A. Nica,
[*Annular non-crossing permutations and partitions, and second-order
asymptotics for random matrices*](https://arxiv.org/pdf/math/0303312),
International Mathematics Research Notices (2004), Theorem 6.1(1)
(annular cycle criterion), Theorem 7.5, equations (7.3)–(7.5), and
Proposition 9.3 and the multiannular bound (8.1). The matrix families
are independent complex rectangular Wishart ensembles with a common
row and column dimension; word lengths and colors are arbitrary.

* `coloredWishMatrix` uses the actual sample covariance
  $XX^*/N$ of the adopted independent standard complex Gaussian
  coordinate measure, with disjoint color coordinates for each matrix.
  The exact Wick contraction is zero unless the two edges have
  opposite orientations, equal colors, and matching row/column
  indices. `sum_coloredWishPairingWeight` reuses the native
  alternating-cycle assignment count.
* `oppositePairingEquiv` is a genuine bijection between every
  opposite-orientation Wick pairing of the doubled word positions
  and an ordinary permutation $\sigma$ of the undoubled
  positions. The actual row and column cycle quotients have
  respectively the sizes of the cycles of $\sigma^{-1}\delta$
  and $\sigma$, where $\delta$ is the word-boundary permutation.
  `permutationPairing_connected` identifies connectedness
  exactly with the joint action of $\delta$ and $\sigma$.
  `wishWordEuler_bound` gives the full connected multiannular
  inequality, with the number of boundaries subtracted.
* `wishWordJointCumulant_permutations` and
  `normalizedWishWordJointCumulant_permutations` prove the exact
  finite-size all-order classical cumulant formula of Proposition 9.3:
  the actual ordinary traces and normalized traces of products of
  native matrices, not merely powers of a single matrix, are
  represented by the connected color-preserving permutation sum.
  They use the full-partition Möbius cancellation of the adopted
  GUE theory and scalar multilinearity.
* `wishWord_normalizedMean_limit` and
  `wishWordGenusLimit_single` give the disc geodesic weighted sum for
  a single word. `wishWordNormalizedProduct_limit` proves the
  normalized two-word product moment factorization in (7.4).
  `wishWordJointCumulant_two_covariance` proves the literal identity
  with the bilinear covariance of the two actual trace integrals.
  `wishWordNormalizedCovariance_scaled_limit` proves (7.5) as the
  exact $N^2$-scaled normalized covariance limit: the sum of
  $c^{\#(\sigma)}$ over connected color-preserving annular
  noncrossing permutations expressed by the cycle equality of
  Theorem 6.1(1).
* `wishWordJointCumulant_higher_vanish` proves that every higher
  joint classical cumulant of unnormalized traces vanishes, for
  all orders greater than two. The row sizes may be any positive
  integer sequence tending to infinity, with any column sizes
  whose ratio to the rows converges (including a ratio of zero).

This proves the first and second order limiting distribution of
the classical colored Wishart family in the joint cumulant sense.
The deterministic centering correction under the extra condition
in Corollary 9.4 is not asserted, nor is a compound Wishart or
non-Gaussian universality extension.

### Exact finite-dimensional GUE eigenvalue probability

Reference: T. Tao, [*Topics in Random Matrix Theory*](https://terrytao.wordpress.com/wp-content/uploads/2011/08/matrix-book.pdf),
§2.6.1, (2.127); see also R. Speicher, [*Random Matrices*](https://www.math.uni-sb.de/ag/speicher/lehre/ZMsose18/random_matrices_notes.pdf),
Theorem 6.6. For every positive matrix size, this is the exact
finite-dimensional Gaussian unitary ensemble law, not an asymptotic
moment model. With the unscaled convention whose diagonal variances are
one, the Gaussian spectral probability has density
$\Delta(x)^2/(N!\prod_{j=0}^{N-1}j!)$ relative to the product of
standard real Gaussian probabilities. Equivalently its Lebesgue density
has the additional Gaussian factor
$(2\pi)^{-N/2}\exp(-\sum_i x_i^2/2)$.

The proof uses the adopted denominator-free HCIZ identity, the
finite-product Andréief determinant integration identity
(`TruthMines.Core.MeasureTheory.Andreief.andreief_integral`), and
native probabilists' Hermite polynomials and complex moment-generating
derivatives (`GaussianSpectral.gaussianTiltedMoment`,
`det_gaussianTiltedMoment`). The two Vandermonde factors in the
spectral integral reduce to a Gaussian tilted-moment determinant.
The transform identity is first proved for distinct test eigenvalues,
then extends by dominated continuity to all real test tuples.

* `GaussianSpectral.vandermondeWeight_integral` and
  `gueEigenvalueLaw_probability` give the exact normalizing mass
  and actual probability measure, including the one-dimensional case.
  `gueEigenvalueLaw_lebesgue` proves the identical density relative to native
  product Lebesgue measure, reusing the canonical finite product-density theorem.
* `standardGUE_character` computes every Hermitian trace character
  of the actual symmetrized independent complex Gaussian matrix.
* `standardGUE_orbital_law` proves equality of the full native matrix
  probability with that of an independent Haar unitary conjugating the
  Gaussian spectral diagonal. This proves more than an eigenvalue
  moment identity.
* `orbitalDiagonal_charpoly`, `spectralValues_charpoly_iff`, and
  `standardGUELaw_spectral_law` identify the literal joint unordered
  eigenvalue probability in a continuous faithful encoding of the
  characteristic polynomial by its values at N+1 distinct scalars.
  Repeated eigenvalues and multiplicity are retained.
* `gueMatrix_orbital_law` converts the exact orbital probability to
  the existing native variance-1/N GUE model.

No limiting sine kernel, universality, or physical mass gap is asserted.

### Finite GUE Hermite determinantal point process

Reference: R. Speicher, [*Random Matrices*](https://www.math.uni-sb.de/ag/speicher/lehre/ZMsose18/random_matrices_notes.pdf),
Definition 6.12, Corollary 6.18, Theorem 6.20, and the
Christoffel–Darboux identity on p. 101. For the finite *actual*
unnormalized GUE law of the preceding section, this proves the
orthogonal-projection determinantal process exactly. It does not
assert a sine/Airy scaling limit, Tracy–Widom fluctuations, or a
physical mass gap.

The reusable modules in `Probability/PointProcess` implement the
finite-rank projection construction. The exact determinant
integration step is the permutation-cycle deletion argument already
used in the circular unitary ensemble, now stated for a general
integrable reproducing kernel. Joint integrability follows by
expanding the determinant into finite feature terms and pairing
the two features at every integrated coordinate. The existing
CUE marginal, reproduction and relabeling API now calls this
common construction with its original Haar monomial features.

* `GaussianSpectral.complexHermite_orthogonal` and
  `normalizedHermite_orthonormal` prove Gaussian integration by
  parts and the exact all-degree Hermite orthogonality. The
  polynomials are the native probabilists' Hermite polynomials.
* `ProjectionKernel.featureDet_marginal`,
  `law_probability` and `law_marginal` give all determinant
  marginals of the actual finite-feature probability, including
  the empty marginal. `law_factorialMeasure` identifies the
  sum over all injective coordinate selections with the
  falling-factorial-scaled marginal.
* `GaussianSpectral.gueEigenvalueLaw_eq_projection` identifies
  the preceding native GUE spectral probability with the
  orthogonal projection ensemble. `gueEigenvalueLaw_ae_injective`
  proves simplicity almost surely, and `gue_factorialMeasure_lebesgue`
  is the literal factorial moment measure for every order up to
  the number of eigenvalues, with its exact Lebesgue Hermite-kernel
  determinant density. Above this rank the factorial measure
  and determinant are zero.
* `gueKernel_christoffelDarboux` and
  `gueKernel_christoffelDarboux_div` prove the denominator-free
  polynomial identity and the usual adjacent-Hermite quotient
  for distinct points. The full kernel is well defined also at
  coincident points. The weighted kernel attaches one square-root
  standard Gaussian density factor to each argument.
* `gueEigenvalueLaw_gap` gives the actual probability of no
  eigenvalue lying in any Borel set as the finite determinant
  of the Hermite Gram matrix integrated over its complement.
  This follows from the same finite-product Andréief formula,
  not from a formal kernel determinant or a limiting process.

### Finite complex rectangular Wishart (Laguerre) spectral law

Reference: P. J. Forrester, *Log-Gases and Random Matrices*,
Princeton University Press (2010), Proposition 3.2.2, complex
case (β=2). Here X has independent standard complex Gaussian entries
with density π⁻¹ exp(−|z|²). The unscaled covariance XX* therefore
has, for N rows and M≥N columns, joint unordered eigenvalue density
proportional to exp(−∑xᵢ) ∏xᵢ^(M−N) ∏ᵢ<ⱼ(xⱼ−xᵢ)² on the
positive orthant. Its exact denominator is
N! ∏ⱼ₌₀^(N−1) j! (M−N+j)!.

* `GammaTiltedMoment` evaluates the actual complex integer Laplace
  integrals on the right half-plane and the tilted moments of the
  native Mathlib gamma probability. `GaussianQuadraticCharacter`
  computes the actual Gaussian Hermitian quadratic characteristic,
  using the native unitary-invariant Gaussian probability.
* `standardWishart_character` gives the full trace characteristic
  ∏ᵢ(1−i aᵢ)^(−M) for every Hermitian test matrix, including repeated
  eigenvalues. `wishartOrbitalIntegral_eq` computes exactly the same
  transform of the Haar-conjugated Laguerre diagonal, multiplied by
  its normalizing mass. It reuses the HCIZ formula and the common
  Andréief moment determinant and extends through colliding test
  eigenvalues by continuity.
* `laguerreEigenvalueLaw_lebesgue` proves the literal density and
  normalizer stated above; `laguerreEigenvalueLaw_ae_pos` and
  `laguerreEigenvalueLaw_ae_injective` give positivity and simplicity.
  `standardWishart_orbital_law` identifies the complete native matrix
  probability with the independent Haar-unitary orbit of this
  spectral probability. `standardWishartLaw_spectral_law` proves the
  exact joint unordered spectrum in the same faithful continuous
  characteristic-polynomial encoding used by the GUE theorem.
* `standardWishartLaw_spectral_law_short` covers M<N without
  regularization or ignoring the deterministic zeros: it passes
  to the genuinely smaller X*X by a measure-preserving adjoint
  coordinate map and uses the characteristic polynomial identity
  with the factor t^(N−M). `standardWishartLaw_zero_columns` gives
  the exact zero-column Dirac law.
* `wishartMatrixLaw_scale` and `wishartMatrixLaw_orbital_law` connect
  the result to the existing native 1/N-normalized Wishart model.

No asymptotic universality, scaling limit or mass gap is asserted.

### Finite complex Wishart Laguerre determinantal point process

References: S. Lalley, [*Gaussian Unitary Ensemble: The Eigenvalue
Point Process*](https://galton.uchicago.edu/~lalley/Courses/386/GUE.pdf),
Section 2.2, Corollary 2 (complex Wishart); P. J. Forrester,
*Log-Gases and Random Matrices* (2010), Chapter 5 and
Propositions 5.2.1–5.2.2 (gap determinant); and P. J. Forrester and
A. K. Trinh, [arXiv:1710.07387](https://arxiv.org/abs/1710.07387),
equations (2.3)–(2.7). For every positive finite rank and nonnegative
rectangular excess α, the actual nonzero complex Wishart eigenvalues
from the preceding section have the Laguerre determinantal process.

* `GaussianSpectral.laguerrePoly_rodrigues` identifies the polynomial
  family with the standard monic generalized Laguerre polynomials
  `(-1)^n n! L_n^α` by its Rodrigues derivative formula. The exact
  fixed-parameter three-term recurrence, monicity and derivative
  identities hold for all degrees.
* `laguerre_orthogonal` gives the exact orthogonality in the native
  gamma probability, with squared norm `n! (α+n)!/α!`; the proof
  uses exact gamma moments and algebraic integration by parts.
  `normalizedLaguerre_orthonormal` gives the actual normalized
  polynomial features.
* `laguerreEigenvalueLaw_eq_projection` identifies the native
  spectral measure with its rank-N orthogonal projection law.
  This uses Mathlib's native
  `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`,
  which also replaces the preceding Hermite-specific proof in place.
* `laguerre_factorialMeasure_lebesgue` gives the actual factorial
  correlation measure for every order, summing over injective
  selections of eigenvalue labels, with the classical determinant
  of the Lebesgue Laguerre kernel. Beyond the rank the measure and
  determinant are zero. The common projection transport theorem
  also now proves the GUE weighted marginals and factorial
  measures, with their original statements unchanged.
* `laguerreKernel_CD`, `laguerreKernel_CD_div`, and
  `laguerreLebesgueKernel_CD` prove the usual Christoffel–Darboux
  formula, in denominator-free form also on the diagonal.
  `laguerreEigenvalueLaw_gap` identifies the exact probability
  of no eigenvalue in any Borel set with the finite Gram
  determinant on its complement.

This is the finite theorem for the actual complex Wishart ensemble,
not a claim about a limiting Bessel or Airy kernel, asymptotic
universality, or a physical mass gap.

### Hermitian Weyl integration and the complex matrix-variate gamma law

References: G. Menon, [*Lectures on Random Matrix Theory* (2015)](https://www.dam.brown.edu/people/menon/publications/notes/rmt-notes.pdf),
Theorem 13 and §2.5 (complex Hermitian Weyl integration); A. M. Mathai,
S. B. Provost and H. J. Haubold, [*Multivariate Statistical Analysis in the
Real and Complex Domains* (2022), Chapter 5](https://link.springer.com/chapter/10.1007/978-3-030-95864-0_5),
§5.1a, equations (5.1a.2)–(5.1a.3) (complex matrix-variate gamma), with
positive real shape for the probability law.

* `hermitianFromCoords` and `hermitianToCoords` are inverse on the
  Hermitian cone's ambient real vector space. `hermitianVolume` is
  precisely product Lebesgue measure in the independent real diagonal
  and complex strict-upper coordinates, carried to actual Hermitian
  matrices. It is sigma-finite and supported on Hermitian matrices.
  This is the independent-entry volume, not ambient complex matrix
  volume or the trace metric's rescaled Riemannian volume.
* `standardGUELaw_volume` identifies the already-defined full GUE
  measure with its usual density relative to these coordinates.
  Cancelling the strictly positive Gaussian density against the
  adopted full orbital GUE law proves `hermitianVolume_orbitalVolume`
  and `hermitianWeyl_lintegral`, for every nonnegative measurable
  integrand on matrices. With Haar probability on U(N) and unordered
  eigenvalues in ℝ^N, the exact Weyl constant is
  π^(N(N−1)/2)/(N! ∏_{j=0}^{N−1} j!).
* `gammaMomentDet` and `gammaVandermonde_integral` use ordinary
  positive-real-shape scalar gamma moments, Mathlib's monic rising
  factorial polynomials and native polynomial Vandermonde evaluation,
  and the adopted Andréief theorem. There is no integrality
  restriction on the shape a > 0.
* `hermitianGamma_integral` and `hermitianGamma_integrable` give exactly
  the complex matrix-variate gamma integral, with matrix shape
  s=a+N−1>N−1. The density weight is
  det(H)^(a−1) exp(−Tr H) on actual positive-definite Hermitian matrices,
  zero elsewhere. The integral is π^(N(N−1)/2) ∏_{j=0}^{N−1} Γ(a+j).
  `gammaMatrixLaw_probability`, `gammaMatrixLaw_density` and
  `gammaMatrixLaw_ae_posDef` give the resulting normalized Borel
  probability with positive-definite support.
* `standardWishartLaw_hermitianLebesgue` identifies the existing
  full complex rectangular Gaussian XX* law (N rows, N+α columns)
  with this exact independent-entry matrix density at a=α+1,
  not just the eigenvalue law.

This is the classical finite-dimensional theorem for all positive
integer ranks and every admissible real matrix-gamma shape. No
asymptotic result, complex-valued shape density or physical mass gap
is asserted.

### Complex matrix beta-gamma independence and the Jacobi ensemble

References: A. M. Mathai, S. B. Provost and H. J. Haubold,
[*Multivariate Statistical Analysis in the Real and Complex Domains*
(2022), Chapter 5](https://link.springer.com/chapter/10.1007/978-3-030-95864-0_5),
§5.3a, equations (5.3a.1)–(5.3a.2); B. Collins,
[*Product of random projections, Jacobi ensembles and universality
problems arising from free probability*](https://arxiv.org/abs/math/0406560),
Lemma 2.1 (independent Wishart sum and normalized ratio).

* `hermitianVolume_map_congruence` proves the actual independent-entry
  Hermitian volume Jacobian under H ↦ C H C for every positive-definite
  C: the pushforward is det(C)^(-2N) times the original volume.
  It uses the same coordinate triangle decomposition and positive
  diagonal scales, followed by the adopted Weyl formula and Haar
  invariance. `hermitianVolume_pair_shear` and
  `hermitianVolume_sqrt_congruence_lintegral` give the changes of
  variables in every nonnegative measurable integral.
* `hermitianBeta_integral` evaluates the type-I complex matrix beta
  weight det(Z)^(a−1) det(I−Z)^(b−1) on the actual matrix interval
  0<Z<I, with zero weight outside it, for all real a,b>0. The
  normalizer is G_N(a) G_N(b)/G_N(a+b+N−1), using the preceding
  matrix-gamma normalizer G_N. The standard matrix shapes are
  a+N−1 and b+N−1. This includes Bochner integrability, normalized
  Borel probability, and almost-sure positive-definite interval
  support.
* `matrixBetaGamma_collect_probability` proves independence of
  S=X+Y and Z=S^(-1/2) X S^(-1/2) for independent matrix-gamma
  inputs of shapes a,b. The output law is precisely the product of
  the combined matrix gamma and the type-I matrix beta.
  `matrixBetaGamma_wishart` specializes this to the native independent
  rectangular complex Gaussian Wishart probabilities, with the
  combined column count for the sum. Both maps are actual matrix
  maps; the proof does not impose commutativity.
* `betaMatrixLaw_spectral_law` and `wishartRatio_jacobi_spectral_law`
  identify the exact joint unordered eigenvalue law, in the existing
  faithful characteristic-polynomial encoding, with the Jacobi
  density (squared Vandermonde times ∏ xᵢ^(a−1)(1−xᵢ)^(b−1) on
  (0,1)^N). `jacobiSelberg_integral` proves its explicit gamma-product
  normalizer (the β=2 Selberg integral), together with probability,
  strict interval support and simplicity of the spectrum.

These are exact finite-dimensional type-I matrix beta and Jacobi
results at every positive rank and admissible real shape, not
asymptotic results or the distinct type-II beta integral.

### Haar random projection compression and the all-rank double-Wishart law

Reference: B. Collins, [*Product of random projections, Jacobi ensembles
and universality problems arising from free probability*](https://arxiv.org/abs/math/0406560),
Lemma 2.1 and Theorem 2.2 (finite-dimensional Haar projection product).
Every positive ambient and corner rank is permitted, including
singular individual Wisharts, zero-column inputs, and rank-zero or
full-rank reference projections.

* `rectangularGaussianLaw_rows` identifies the native entrywise
  Gaussian matrix law with the product of row Gaussians.
  `rectangularGaussianLaw_map_right_unitary` proves right-unitary
  invariance directly from the adopted vector Gaussian theorem and
  Mathlib's native transpose on the unitary group. The actual Gaussian
  polar row frame (XX*)^(-1/2)X is almost surely orthonormal when
  there are at least as many columns as rows.
* `rectangularFrameLaw_haar` identifies the complete row-frame law
  with the first rows of a genuine Haar unitary, and
  `rectangularFrameLaw_fixed_frame` shows it also equals the law
  obtained by rotating any fixed orthonormal row frame. The proof
  uses pointwise orthonormal basis completion and Haar averaging,
  without an assumed measurable unitary choice.
* `independentWishart_sum_law` proves exact sum stability at every
  rectangular dimension, including singular and zero-column inputs.
  `independentWishart_ae_sum_posDef` proves the sum's positive
  definiteness in the stated full-total-rank range N≤P+Q.
  `haarProjectionCompression_wishart_ratio` identifies the full
  Haar compression in an N-dimensional row frame with the actual
  normalized ratio (X+Y)^(-1/2) X (X+Y)^(-1/2), for independent
  native Wisharts with P and Q columns, without requiring P,Q≥N.
* `orthogonalProjection_unitary_orbit` proves that every rank-P
  Hermitian idempotent is in the canonical rank-P unitary orbit.
  `haarProjectionOrbit_reference` proves independence from the
  reference representative. `orthogonalProjection_exists_frame`
  realizes every fixed rank-N orthogonal projection as E*E with
  EE*=I. `orthonormalFrame_compress_expand` and
  `orthonormalFrame_expand_compress` give the inverse corner
  identification, and `orthogonalProjection_corner_wishart_ratio`
  gives Collins' Theorem 2.2 for arbitrary actual orthogonal
  projections, not just diagonal representatives.
* When P,Q≥N, `haarProjectionCompression_betaLaw` and
  `haarProjectionCompression_jacobi_spectral_law` invoke the
  adopted complex matrix beta and Jacobi eigenvalue theorems
  with the exact exponents P−N and Q−N. The full ratio law above
  continues to hold outside this nonsingular-density range.

No large-dimension limit, edge universality or physical mass-gap
claim is made.

### Finite complex Jacobi determinantal ensemble

[JacobiKernel.lean](JacobiKernel.lean) and
[JacobiOrthogonality.lean](../JacobiOrthogonality.lean) formalize the finite
Jacobi orthogonal-polynomial ensemble, in the shifted interval convention.
References: Szegő, *Orthogonal Polynomials*, 4th ed., formula (4.5.2);
[NIST DLMF §18.3](https://dlmf.nist.gov/18.3), [§18.5(ii)](https://dlmf.nist.gov/18.5#ii),
[§18.2(v), formulas 18.2.15–17](https://dlmf.nist.gov/18.2#v);
Collins, *Product of random projections, Jacobi ensembles and universality
problems arising from free probability*, §3.3.1 and §3.3.3, especially
equation (11) ([arXiv:math/0406560](https://arxiv.org/abs/math/0406560)).

* `jacobiPoly_rodrigues`, `jacobiPoly_monic`, `jacobi_orthogonal`, and
  `jacobiNorm_eq_beta` give the genuine monic shifted Jacobi polynomials
  at every degree and every positive real shape pair `a,b`, for the actual
  Mathlib beta probability with density proportional to
  `x^(a-1)*(1-x)^(b-1)` on `(0,1)`. The normalized Rodrigues identity
  is valid throughout that open interval, and the norm formula uses the
  beta-function ratio and the exact leading factor.
* `jacobiNormalizer_eq_norms` and `jacobiEigenvalueLaw_eq_projection`
  identify the already-established joint eigenvalue measure of the
  complex matrix beta ensemble with the finite projection DPP, and
  agree with its exact Selberg normalizer.
* `jacobiKernel_CD`, `jacobiKernel_CD_div`, and
  `jacobiLebesgueKernel_CD` prove Christoffel–Darboux (the multiplied
  version remains valid at coincident arguments), and
  `jacobiKernel_reproduce` proves the projection property.
* `jacobi_factorialMeasure_lebesgue_all` gives the actual factorial
  correlation measure, at every order including orders above the rank,
  using the determinant of the beta-density-weighted kernel against
  Lebesgue measure. `jacobiEigenvalueLaw_gap` gives the finite Gram
  determinant for avoidance of any Borel set. These are finite-rank
  identities, not asymptotic universality claims.

### The Hermitian Cauchy ensemble under the Haar-unitary Cayley transform

[HermitianCayleyCauchy.lean](HermitianCayleyCauchy.lean) proves the complex
matrix Cauchy case of Forrester, *Log-Gases and Random Matrices* (2010),
§2.5, equations (2.50)–(2.55), for every positive finite rank. In particular,
`matrixCayleyLaw_lebesgue` proves the actual normalized Haar pushforward
by the genuine matrix map $U\mapsto i(1-U)(1+U)^{-1}$, with
`unHaar_ae_cayley_noPole` establishing that its singular denominator
occurs only on a Haar-null set.

In the native Hermitian Lebesgue coordinates (one real diagonal entry,
two real components for each off-diagonal pair), set $m=N(N-1)/2$.
The density is
$$
  \frac{4^m\prod_{j=0}^{N-1}j!}{\pi^{N+m}}
  \det(1+H^2)^{-N}.
$$
The unordered eigenvalue Lebesgue density is
$$
  \frac{4^m}{N!\pi^N}\Delta(x)^2\prod_{j=1}^N (1+x_j^2)^{-N}.
$$
The Lean declarations `cauchyMatrixDensity_constant`,
`cauchyMatrixLaw_probability`, `cauchyMatrixLaw_spectral_law`, and
`cauchyMatrixLaw_ae_hermitian` record the exact constant, probability,
genuine spectral transport and Hermitian support. No rank limit,
generalized nonzero Hua–Pickrell parameter, or physical result is claimed.

The proof transports Mathlib's actual Cauchy probability by twice arctangent
to uniform angle and then the genuine rank-one Haar group
(`scalarCayleyChart_measurePreserving`), uses the full orbital lift
[`unHaar_eq_cue_orbital`](../../MeasureTheory/GaugeTheory/CircularUnitaryEnsemble/OrbitalLaw.lean),
and reuses the existing complex CUE/Vandermonde and Hermitian Weyl integration
theorems. No matrix probability, spectral model or Haar measure is replaced.

### General real beta-Laguerre bidiagonal matrix model

**Primary reference:** I. Dumitriu and A. Edelman, *Matrix models for beta
ensembles*, J. Math. Phys. **43** (2002), 5830--5847, Theorem 3.4
([arXiv:math-ph/0206043](https://arxiv.org/abs/math-ph/0206043)).

The rank is m = n+1, β = 2α > 0, and a > nα.
In the unit-rate convention, the real lower-bidiagonal factor B
has squared diagonal variables independently distributed as
Gamma(a − iα, 1), 0 ≤ i < m, and squared subdiagonal variables
independently distributed as Gamma((n − i)α, 1), 0 ≤ i < n.
The matrix is the actual Gram matrix B Bᵀ.

* `BetaLaguerreMatrix.lean` proves the complete positive-definite
  Cholesky chart, unique positive input coordinates, native Gram
  identity, determinant and the first two trace powers.
* `BetaLaguerreDensity.lean` proves the native Jacobian and the
  exact change from the independent Gamma coordinates to the
  adopted beta-Hermite matrix law by the determinant/trace tilt
  `betaLaguerreMatrixLaw_tilt`.
* `BetaLaguerreSpectral.lean` proves `betaLaguerreSpectral_law`,
  `betaLaguerreFullSpectral_law`, and
  `betaLaguerreSpectral_ae_actual`: the exact ordered joint law of the
  simple positive eigenvalues and their actual squared endpoint
  eigenvector coordinates, which have the independent symmetric
  Dirichlet(α) law. The density on the unordered positive
  coordinates is proportional to
  `|Δ(x)|^(2α) ∏ x_i^(a − nα − 1) exp(−∑ x_i)`.
  `laguerre_unordered_symmetric` and `laguerre_lintegral` prove this
  full-space law and the complete Gamma-product normalizer
  `∏_{j=1}^m Γ(a − (j−1)α) Γ(1 + jα) / Γ(1 + α)`.
  `chiLaguerreMatrixLaw_entries` and `chiLaguerreSpectral_law` recover
  the original chi convention exactly: multiply the factor by
  √2, its Gram matrix and eigenvalues by 2, and retain
  the endpoint weights unchanged.

### General real beta-Jacobi canonical-moment matrix model

**Primary reference:** R. Killip and I. Nenciu, *Matrix models for circular
ensembles*, Int. Math. Res. Not. (2004), Theorem 2
([arXiv:math/0410034](https://arxiv.org/abs/math/0410034)).

For rank m = n+1, β = 2α > 0 and arbitrary A,B > 0, let independent
odd canonical moments o_i have Beta(A+(n−i)α, B+(n−i)α), and independent
even moments e_i have Beta((n−i)α, A+B+(n−i−1)α).
The native Jacobi matrix on (0,1) is the Gram matrix of a positive
bidiagonal with squared entries t_i = (1−e_previous) o_i and
s_i = (1−o_i) e_i. The complementary factor uses 1−o_i, with the
native alternating sign conjugation recovering I−J.

* `BetaJacobiMatrix.lean` proves the full positive interval chart
  0 < J < I, its exact inverse and uniqueness.
* `BetaJacobiDensity.lean` proves the actual canonical-coordinate
  Jacobian and `betaJacobiMatrixLaw_tilt`, the spectral
  Radon–Nikodym tilt of the genuine beta-Hermite law.
* `BetaJacobiSpectral.lean` proves `betaJacobiSpectral_law`,
  `betaJacobiFullSpectral_law` and `betaJacobiSpectral_ae_actual`:
  the actual strictly ordered eigenvalues in (0,1), their
  independent actual squared endpoint eigenvector weights with
  Dirichlet(α) law, and the classical normalized Selberg density.
  `canonicalSpectralNormalizer_eq_selberg` identifies the
  canonical-moment normalizer with the existing complete
  Selberg Gamma product. `betaJacobi_unordered_symmetric`
  gives the full-space normalized law for all measurable
  nonnegative symmetric observables.
* `geronimus_native_matrix`, `killipNenciuMatrixLaw_entries`,
  `originalJacobiAffine_spectral` and `killipNenciuSpectral_law`
  recover the original real Verblunsky/Geronimus tridiagonal in
  (−2,2) by the actual affine matrix map 4J−2I. The eigenvalues
  undergo the same affine map, with the eigenbasis and endpoint
  weights unchanged. The original endpoint exponents a,b > −1
  correspond to A=b+1 and B=a+1.

### Finite complex Szegő–Verblunsky correspondence and CMV matrices

**Primary references:** R. Killip and I. Nenciu, *Matrix models for
circular ensembles*, Int. Math. Res. Not. (2004), §2 (2.1)–(2.3) and
Lemma 4.1 (4.2)
([arXiv:math/0410034](https://arxiv.org/abs/math/0410034)); M. J. Cantero,
L. Moral and L. Velázquez, *Five-diagonal matrices and zeros of
orthogonal polynomials on the unit circle*, Linear Algebra Appl.
**362** (2003), 29–56.

For every positive support size, with distinct points on the complex
unit circle and positive probability masses, the actual finite
spectral measure has a unique set of monic orthogonal polynomials
through its support degree. The coefficients of the Szegő recurrence
are the complex Verblunsky parameters in the open disk except for
the terminal circle parameter.

* `FiniteOPUC.lean` works with the actual finite atomic measure and
  its polynomial inner products. `circleOP_szego'`,
  `circleOP_norm_recurrence`, `verblunsky_normSq_inner` and
  `verblunsky_normSq_last` prove the Szegő recurrence, norm identity
  and the exact parameter domain. The normalized recurrences use
  the genuine reversed polynomial.
* `FiniteCMV.lean` proves `cmv_diagonalization`: the standard
  CMV product of even/odd adjacent symmetric unitary blocks in the
  alternating Laurent basis is unitarily conjugate to the actual
  diagonal support operator.
* `FiniteCMVInverse.lean` proves the native CMV products are
  unitary and five-diagonal for every admissible parameter sequence.
  `cmvMatrix_parameters_injective` and
  `cyclicVector_triangular_positive` establish exact parameter
  recovery and cyclicity of the distinguished first vector.
* `FiniteCMVSpectral.lean` proves simple spectrum and strictly
  positive squared first-coordinate spectral weights, and
  `finite_verblunsky_inverse` recovers the original parameters
  from this spectral measure by the unique positive-diagonal
  triangular unitary change of basis.
* `FiniteCMVBijection.lean` proves `finite_verblunsky_bijection`
  and `verblunsky_eq_iff_atomicMeasure_eq`: existence and uniqueness
  of the actual measure, independently of its atom ordering.
  `cmv_endpoint_moment` gives the exact analytic moments, and
  `verblunsky_gram_determinant` gives the full weighted
  Vandermonde determinant identity in the recurrence parameters.

The construction concerns deterministic finite complex spectral
data. It does not assert a random circular beta ensemble law or
an infinite-support Verblunsky theorem.

### Finite circular beta ensemble: the complex Killip–Nenciu CMV model

**Primary reference:** R. Killip and I. Nenciu, *Matrix models for
circular ensembles*, Int. Math. Res. Not. (2004), Theorem 1 and
Propositions 3.1, 3.3, 4.2
([arXiv:math/0410034](https://arxiv.org/abs/math/0410034)).

For every positive rank m and real shape s=β/2>0, independently
sample the first m−1 complex Verblunsky coefficients with uniform
phase and squared radial laws Beta(1,s(m−1−k)); the final coefficient
is uniform on the unit circle. The resulting native CMV matrix has
the circular β ensemble law: its eigenvalues are distributed as the
normalized product-circle Haar density |Δ|^(2s), up to permutation,
and its probability spectral weights at the first basis vector
are independent of the nodes and symmetric Dirichlet(s).

The proof uses genuine finite unitary Haar synthesis at β=2 and
then the recurrence Gram determinant to transport both distributions
to arbitrary β>0. In particular there is no assumed measurable
diagonalization or spectral Jacobian. The parameter map is Borel
by the continuous injective endpoint moment signature on admissible
CMV coefficients. Actual native orbital conjugation, the measurable
first-column unitary section, smaller independent Haar matrices and
the native CMV block recursion prove the independent β=2 disk law.
The existing complex Gaussian frame and normalized Gamma laws give
the actual Haar first-row squared weights. Finally the exact
weighted Vandermonde identity separates the determinant tilt into
the respective normalized Beta, Dyson circular, and Dirichlet laws.

* The `CircularBetaCMV*` modules establish the measurable parameter
  map, exact Haar synthesis, independent Haar disk parameter law,
  and the full normalized positive-beta transport.
  `circularCMVParameterLaw_eq_pi` proves independence as an actual
  finite product of the specified complex-coordinate probability laws.
* `killipNenciuCircular_parameter_law` and
  `killipNenciuCircular_matrix_law` give equality of the complete
  probability measures, not merely equality of their moments.
  `killipNenciuCircular_spectral_actual` identifies the coupled
  nodes with actual matrix eigenvalues and the independent
  Dirichlet masses with squared first-row eigenbasis entries.

The assertions are for finite complex CMV matrices. They do not
assert an infinite-support limit or a continuum gauge-theory result.


### Finite complex circular Jacobi ensemble

**Primary reference:** P. Bourgade, A. Nikeghbali and A. Rouault,
*Circular Jacobi ensembles and deformed Verblunsky coefficients*,
Int. Math. Res. Not. (2009), Lemma 3.1, Theorems 3.2–3.3 and
Section 4 (CMV remark after Theorem 4.1)
([author manuscript](https://math.nyu.edu/~bourgade/papers/IMRN2009.pdf)).
Forrester, [*Log-Gases and Random Matrices*](https://press.princeton.edu/books/hardcover/9780691128290/log-gases-and-random-matrices-lms-34),
§3.9 (3.120), (3.124) and §4.1 (4.4), gives the general
conjugate-complex circular Jacobi density and Morris normalization.

For all positive finite ranks, s=β/2>0 and arbitrary complex δ with
Re(δ)>−1/2, the deformed Verblunsky coefficients have independent
charge-tilted disk and terminal circle laws. The charge on each
complex factor z is exp(2 Re(δ log(1−conj z))). At radial shape k
(the terminal circle has k=0), its exact mass is

    Γ(k+1) Γ(k+1+2 Re δ) / |Γ(k+1+δ)|².

`CircularJacobiDeformation.lean` proves the triangular parameter
transport and its inverse, together with preservation of the base
circular beta law. `CircularJacobiLogarithm.lean` proves genuine
equality of the sums of the individual principal logarithms of the
deformed and spectral factors, by comparing reversed Szegő
polynomial factors along the closed radial segment from zero to
one. This is not an identity of principal logs of total products:
that would lose integer winding information for non-real δ.

`CircularJacobiCauchy.lean`, `CircularJacobiDiskDensity.lean` and
`CircularJacobiCharge.lean` derive the exact normalization, including
the full integrable negative-real-part range. The complex Laplace
Gamma scale is proved by analyticity. Fourier convolution and
inversion of the half-line Gamma kernel give the charged Cauchy
integral, then genuine Haar and polar Lebesgue changes of variables
and the beta integral give the disk and circle factors.

`CircularJacobiCMVLaw.lean` proves the independent product law
(`jacobiDeformedLaw_eq_pi`), the exact transport
(`circularJacobi_deformed_law`) and the asymmetric complex-charge
Morris integral (`asymmetricMorris_lintegral`, with explicit Gamma
products `asymmetricMorrisNormalizer_gamma_product` and
`asymmetricMorrisNormalizer_classical_product`). The transported
node law is the genuinely normalized full torus density
(`jacobiNodeLaw_density`). The inverse deformation samples actual
native CMV matrices (`circularJacobi_nativeCMV_law`); the coupled
nodes are their eigenvalues and the independent Dirichlet(s) weights
are squared first-vector eigenbasis entries
(`circularJacobi_spectral_actual`).

These are exact finite-dimensional probability-measure identities,
not convergence or continuum field-theory claims.
