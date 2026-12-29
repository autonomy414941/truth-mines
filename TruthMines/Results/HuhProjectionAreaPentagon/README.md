# An effective pentagonal projection-area inequality

## External target and mathematical delta

June Huh, [*Volume polynomials*, arXiv:2601.13249v4](https://arxiv.org/abs/2601.13249v4),
§1.2, Conjecture 1.7, asks whether the five four-coordinate Lorentzian tests suffice to
realize ten numbers as the two-dimensional coordinate projection areas of a convex body in
five dimensions. The quantitative result here is a universal pentagonal inequality and an explicit positive
off-diagonal integer matrix that meets all those spectral tests but violates the inequality
strictly. The strict separation also excludes the topological closure of realizable matrices.
The qualitative failure of the conjecture is already known; it is not claimed here as new.

**Overlapping qualitative result.** C. Folkerts, [*Projection area matrices of rank at most three*](https://github.com/caiusdfolkerts/research/tree/main/projection_areas),
Theorem 1.1 and Corollary 5.3, has established nonapproximation of positive rank-three
matrices and an open family of counterexamples with strict quartet signatures in every
dimension at least five. In the pinned public formalization
[exists_open_nonrealizable_strict_quartets](https://github.com/caiusdfolkerts/research/blob/7ce3bbb734a342451cc1e990533e2cc63168a90e/projection_areas/source/main.lean#L867-L873),
the four-coordinate tests are actual eigenvalue counts, the closure is the ordinary
closure of the coordinate-area realization set, and the same file's
mem_realization_of_compact_convex includes arbitrary nonempty compact convex subsets.
This formally implies the qualitative second assertion below. The author reports
Palomar record PALOMAR-2026-11-20-000004 v1; the linked formal statement was inspected,
and an indexed registry summary corroborates the scope, although the registry page
itself could not be retrieved. Folkerts's open-family proof chooses a sufficiently
small perturbation by continuity and does not supply the all-convex-body constant
13/5 at issue here.

The quantitative distinction is important even relative to that stronger qualitative
nonapproximation. To see the distinction, scale each coordinate positively so that
all five diagonal-pentagon areas are one (the five scaling equations are invertible
on an odd cycle). If t_i is the square root of a normalized cycle-edge area, the
four-coordinate triangle inequalities give t_i t_{i+2} <= 1+t_{i+1}.
For m=min_i t_i>1 and M=max_i t_i, this implies M <= 1/(m-1).
Consequently if m approaches the golden ratio, all five edge areas approach its square.
The corresponding positive circulant matrix has rank three, and Folkerts's rank-three
nonapproximation theorem rules it out of the closure. Thus those results imply
some strictly positive pentagonal gap by this compactness argument, but do not give
a numerical size for it. Our explicit universal bound 13/5 and the intermediate
actual three-coordinate width-normalized bound 13/10 are the mathematical delta.
No claim of proving a previously unknown qualitative disproof is made.

The closest published characterization in four dimensions is D. Huang, J. Huh,
M. Michałek, B. Wang and S. Wang,
[*Realizations of homology classes and projection areas*, arXiv:2505.08881v2](https://arxiv.org/abs/2505.08881v2),
Theorem 1.4(2) and Proposition 3.1: the triangular relations and the Lorentzian test characterize
actual four-dimensional projection-area vectors (not merely their closure). The five-dimensional
obstruction proved here is not an obstruction to any of the individual four-coordinate
realizations. The target is also distinct from Conjecture 1.6 in Huh's survey: that concerns
three-dimensional projections perpendicular to two axes, and its counterexample reported in
the survey does not settle its closure version.

J. Huh, M. Michałek, B. Wang and J. Xiao,
[*Correlation inequalities for volume polynomials*, arXiv:2610.34562v1](https://arxiv.org/abs/2610.34562v1),
Theorem 1.2 and §6.2, concerns correlation of mixed intersections and quermassintegrals. Those
claims are not the present characterization question for ten two-coordinate areas. This
package makes no assertion of a classification of algebraic homology classes or of all
multiset-cover inequalities. H. C. Jung's [public-edition research report, 19 December 2026,
v1.0.3](https://www.transoperability.com/research/684/) states global Lorentzianity for zonoid
area matrices and separation of zonoids from general convex bodies using complete bipartite
examples. Its abstract is a related but distinct scope: our obstruction applies to every
convex body, without restricting to zonoids or replacing the tests in Conjecture 1.7 by global
Lorentzianity. No universality or priority claim about zonoid classification is made.
Jung's [odd-cycle rigidity report (v1.0.2)](https://www.transoperability.com/research/680/)
studies the same invariant for Ptolemaic matrices and ellipsoids, and exhibits
parallelotopes exceeding that subclass bound. The
[cut-metric zonotope report (v1.0.0)](https://www.transoperability.com/research/685/)
reports exact odd-cycle supremum 2 for zonotopes and counterexamples to an ordinary
width-normalized triangle inequality for three-coordinate projections. These results
do not assert the present 13/10 relaxed triangle bound for arbitrary convex bodies.
Only the accessible public abstracts of these reports were examined; their linked
full PDFs could not be retrieved. No all-convex-body 13/5 assertion was found in the
checked public source statements or reports (29 December 2026).

The comparison is to the cited versions and accessible public reports. The exact counterexample
is not a consequence of the dimension-four test alone, since every such test is verified.
The argument uses actual compact convex subsets of real coordinate space and product
Lebesgue measure.

## Quantitative Claim and known application

- Claim.pentagonal_projection_area_ratio_bound (proved by
  pentagonal_projection_area_ratio_bound): for every nonempty compact convex subset of
  the five-dimensional real coordinate space with strictly positive areas of all distinct-coordinate
  projections, some cyclic index satisfies
  \[
  q_{i,i+1}q_{i+2,i+4}\ \leq\ \frac{13}{5}\,q_{i,i+2}q_{i+1,i+4}.
  \]
  All indices are modulo five. The factor \(13/5\) is smaller than \((3+\sqrt5)/2\).
- **Known application.** The theorem huh_conjecture_1_7_false in ExplicitCounterexample.lean
  records the qualitative consequence with no additional Claim: the equivalence
  stated in the conjecture is false. A hollow symmetric nonnegative matrix with all five
  four-coordinate tests lies outside even the closure of realizable matrices.

The first assertion is the quantitative theorem; the second records its known qualitative
application via the specific integer matrix. It is not an additional novelty assertion. The proof
works without smoothness or nonempty-interior assumptions beyond the actual conditions in
the statement (in particular the counterexample rules out all ordinary convex bodies).
The ordinary unit cube witnesses strictly positive areas: every distinct pair projection
is the unit square. The threshold is below the golden-ratio square since (11/5)^2 < 5.

1. **PlaneSlice / SliceEnvelopes.** For each normalized planar strip, its vertical slices
   are the actual closed intervals from their lower to upper boundary. The upper boundary
   is concave and the lower boundary convex; compactness gives the endpoint semicontinuity
   needed for continuity on the closed interval. Fubini identifies actual area with the
   integral of slice width. For a profile touching its maximum, the truncated prefix and
   suffix are concave and respectively nondecreasing and nonincreasing. For the two strip
   boundaries this gives forward and backward widths \(W,B\), with \(W+B=1+\ell\).
   The excess profiles \(e=W-y\) and \(f=B-(1-y)\) are nonnegative concave functions,
   satisfy \(e+f=\ell\), \(e(1)=f(0)=0\), and \(e\leq1-y,\ f\leq y\).
2. **EnvelopeArithmetic / EnvelopeConcavity / DiscreteEnvelope.** On each uniform grid,
   the discrete mixed expression is \(-\sum_j \bar e_j\Delta f_j\). The first section up
   to a grid maximum of the concave \(f\) is nonpositive, while after that maximum its
   mass is bounded by the maximum times the terminal integral of the cap
   \(\min(2\int e,1-y)\), divided by the terminal interval length. Concavity gives the
   height bounds and controls each trapezoidal sum by its true integral. Reflection and
   exact rational polynomial inequalities give
   \[
   -\sum_j \bar e_j\Delta f_j \leq \frac3{10}\left(\int e+\int f\right).
   \]
   These are finite-grid identities and integral inequalities, not assumptions on a
   derivative of the slice boundary.
3. **SlabGeometry / ThreeCoordinateBound.** An actual three-coordinate projection is
   covered by the slab rectangles built from the running envelopes. Each rectangle contains
   both adjacent slice rectangles. Counting the first endpoint then the forward increments,
   and likewise backward from the last endpoint, gives two Lebesgue area bounds. Their
   average is the sum of the two width trapezoidal masses, the two crossed mixed
   expressions, and half the finite sum of crossed forward/backward increments. All
   boundary and same-direction terms cancel by exact telescoping. Uniform continuity
   bounds the forward increments by an arbitrary positive epsilon; the backward increments
   are nonnegative and sum to at most one in each strip. Thus the remaining crossed error
   is arbitrarily small, giving \(A_{xz}\leq(13/10)(A_{xy}+A_{yz})\).
4. **BodyNormalization / Solution.** Each coordinate image is exactly its compact interval;
   positive pair areas imply positive widths. Coordinatewise affine normalization rescales
   the actual areas by products of the coordinate widths. Applying the three-coordinate
   inequality with indices \(i,i+3,i+1\), then writing
   \(a_i=q_{i,i+1}\) and \(b_i=q_{i,i+2}\) in normalized coordinates, gives
   \(a_i\leq(13/10)(b_{i+1}+b_{i+3})\). Multiplication by \(b_{i+2}\) and summation
   gives the required existential cyclic inequality. The positive affine factors cancel
   because the two products involve the same four distinct coordinates.
5. **ExplicitCounterexample.** The matrix QStar has zero diagonal, cyclic-adjacent
   entries \(34\), and remaining entries \(13\). For each deleted index, exact rational
   sums of squares show that the quadratic form of the corresponding \(4\times4\)
   submatrix is nonpositive on the actual sum-zero hyperplane. Two distinct positive
   eigenvectors would yield a nonzero vector on that hyperplane with strictly positive
   quadratic form, a contradiction. This proves precisely the required spectral tests
   using the real Hermitian spectrum. An explicit rational inverse also establishes that QStar has full rank, distinguishing
   this concrete matrix from the rank-three boundary problem. The positive entries and all five strict reversed
   cyclic inequalities define an open set containing QStar; each adjacent-to-diagonal
   ratio of products at QStar is strictly greater than \(13/5\). The open set is disjoint
   from realizable matrices by the first claim, which proves exclusion from their closure.

The numerical inequalities in the proof use exact rational arithmetic and the spectral
argument uses the real Hilbert-space spectrum, with no approximate eigenvalues or external
numerical oracle. The package does not address three-dimensional projection volumes, or
claim a full characterization of the realizable five-dimensional area matrices.
