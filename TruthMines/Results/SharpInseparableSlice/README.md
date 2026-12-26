# Exponential imperfection-degree dependence of ordinary slice-rank descent

Let a field K have characteristic p > 0 and finite imperfection degree r,
so [K : K^p] = p^r. For d >= 3 put

    V(d,r) = vol {x in [0,1]^r : sum(x) <= r/d}.

The main result bounds the loss in common-box ordinary slice rank under
extension to the algebraic closure by d / V(d,r). Conversely, for every
constant less than 1/(d V(d,r)), a genuine single order-d tensor over the
same field exhibits a larger loss. Thus the worst possible loss is
determined by this ordinary real volume up to a factor d^2 independent of
r and p. If C(d,r) denotes the optimal loss constant, the classical
Cramer large-deviation theorem applied to independent uniform [0,1]
variables identifies its exponential growth base as exp(I(1/d)), where
I(x) is the rate function of a uniform variable. In particular for d=3
the base is approximately 1.19, not 3. The finite-r volume sandwich is
the formal claim; this asymptotic interpretation is explanatory.
This is not a claim to determine the exact optimum constant.

The common-box definition is the usual tensor-subspace slice rank:
annihilators of the input subspaces yield the corresponding slice ideal,
and conversely. Zero padding into the disjoint union of the coordinate
sets preserves the minimum: inverse images of the small-slot subspaces
preserve codimension, while forward images of a padded box do not increase
codimension. Scalar extension commutes with this padding.

## Relation to the literature

Adiprasito--Kazhdan--Ziegler, *On the Schmidt and analytic ranks for
trilinear forms*, arXiv:2102.03659, Conjecture 1.16, asked for a loss
constant independent of the field. A counterexample over imperfect
fields and the finite/infinite imperfection-degree classification
are already present in Truth Mines (InseparableSlice, SliceProduct,
SliceBoundary). Those results do not determine the dependence of the
constant on r.

Chen--Ye, *Stability of ranks under field extensions*, Discrete Analysis
2025:27, doi:10.19086/da.145807 (arXiv:2409.04034v4), Theorem 5.11 states
the bound d/2+1 for a space of tensors over an arbitrary field. Its proof
uses (22), which is asserted in Remark 5.5 via Derksen's G-stable-rank
comparison. Derksen's *The G-stable rank for tensors* (Algebra & Number
Theory 16 (2022), 1071--1097, arXiv:2002.08435) uses perfect fields. This
is the point at which the stated unrestricted estimate fails. The
present theorem quantifies the necessary dependence in the imperfect
case rather than claiming that the original unrestricted conjecture
is newly disproved.

For size comparison, taking one independent interval of length 1/d
for each coordinate gives V >= d^(-r). More strongly, group coordinates
into pairs; on each pair take the triangle with nonnegative coordinates
and sum at most 2/d. Its area is 2/d^2, and an odd last coordinate uses
the interval [0,1/d]. Therefore V >= 2^floor(r/2)/d^r. The new bound
improves the older d^(r+1) bound by an exponentially growing factor.
The old upper bound is for a single tensor over an infinite ground field
and any extension; the new upper bound is simultaneous over arbitrary
rectangular spaces for the algebraic closure and includes finite fields.
The binary trilinear witness in InseparableSlice uses 3m independent
active parameters over a fixed infinite-imperfection ground field and
gives a loss at least (32/27)^m/3. SliceBoundary also establishes
unboundedness at infinite imperfection. Neither is a matching finite-r
bound over every field. At r=0 our upper bound d is weaker than the
known perfect-field bound d/2, and does not claim novelty there. The
factors d in the two sides arise from the finite simple extension
step and from the d-slot witness box, respectively.

The combinatorial input is a uniform coupling of bounded integer layers.
Keevash--Lim, arXiv:2605.00816v2, Theorem 1.5 and Corollary 2.4,
establish the three-exact-layer coupling and its additive form.
We construct the required d+1-row coupling by two-coordinate resampling: the normalized
factorial-pairing construction already in TruncatedRank supplies the
bounded-simplex coupling, now shared in Core. Each row has precisely
its own symmetric, irreducible conditional-resampling kernel.
Consequently a stationary joint law of the constrained matrices
has the required uniform marginals. A slack row allows equal random
ordinary row sums from the entire lower tail. No independent-row
assumption is made.

## Main proof

* Construct a restricted monomial basis from the actual p-th power
  subfield and iterate the coefficient expansions using Frobenius.
* A common box over a q-root extension gives simultaneous leading
  subspaces for every digit word. Their codimension sum is exactly
  the extension degree times the box codimension. Positional weights
  and reduction modulo q isolate any top product having no digit
  overflow.
* Average these common boxes using the uniform coupling, then descend
  across the remaining finite simple extension at cost at most d.
  The coefficients of one optimal algebraic-closure box lie in
  every sufficiently high root field over that finite simple field.
* The finite lower-tail cardinality divided by q^r converges to the
  genuine Lebesgue volume V. The grid union is between scalar multiples
  (1-1/q) and (1+(d-1)/q) of the region, so no boundary-null
  assumption is necessary.
* For the converse, the actual field multiplication tensor has full
  ground-field ordinary slice rank. In the scalar-extended tensor
  product, the recentered root generators have q-th power zero.
  The quotient by the high-degree layer is spanned by precisely the
  bounded low-tail monomials. This gives a box of cost at most d times
  the finite lower-tail cardinality, and the same volume limit yields
  the asserted lower bound.

The result is the quantitative correction of the unrestricted published
Chen--Ye constant: the dependence on finite imperfection degree is
necessary and has the above matching exponential rate. It is about
ordinary slice rank, not G-stable rank, asymptotic
tensor powers, partition rank, or a restricted class of tensor spaces.
Methawisal, arXiv:2612.35562v1 (21 December 2026), Proposition 3.5
and Example 3.7, proves separable/perfect descent of a quadratic
support functional and an inseparable one-root example, not ordinary
finite-imperfection-degree descent. Chen's arXiv:2603.07173v2 is
withdrawn owing to a proof gap.
Barez, hexagon:2612.01299v1, Proposition 9.1, concerns asymptotic support/
flag slice rank, not ordinary field descent. The latest Chen--Ye arXiv
version and journal article were checked 2026-12-26; no erratum was
found. The general mathematical prior and the active repository results
were checked; no exhaustive claim about unindexed manuscripts is made.
