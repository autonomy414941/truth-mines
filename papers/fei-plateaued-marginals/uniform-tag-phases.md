# A uniform spectral tag makes bounded-rank phase tests feasible

This strengthens the tensor-affine relaxation with a local **signed** test. Given any law p on binary labels, append b uniform spectral tag bits. For every subgroup D of translations of rank at most b/2, there exists a single real phase assignment to the amplitudes of the tagged law such that all nonzero translations in D have zero signed autocorrelation. The phases may depend on D, and need not constitute a Boolean sign on the full cube. The construction works on tensor powers using the combined uniform tags.

## A quadratic phase construction

Write the frequency space as U direct sum T, where T has dimension b. Let pi_T project to T. There is an injective linear map L from D into the annihilator of pi_T(D) in T*, because the latter has dimension at least b-dim(D) >= dim(D). Prescribe an alternating bilinear form B by
`B(t,d)=L(d)(t) for t in T, d in D`.
The prescriptions agree with the alternating condition on the overlap: when d also belongs to T, pairing it with any d' in D by this rule is zero. To see extension directly, take a basis of D intersect T, extend it to a basis of D and separately to a basis of T, and extend the resulting union to a basis of the ambient space. The prescribed entries in the alternating matrix now have no conflict; all unspecified entries can be set to zero.

Choose a binary quadratic q with polar form B, and put sign (-1)^q on each amplitude. For nonzero d in D, the difference q(s+d)+q(s) equals q(d)+B(s,d). The product of the two unsigned amplitudes at s and s+d is independent of the tag s_T. Summing over the tag therefore gives zero, because B restricted to the tag is the nonzero character L(d). The same proof works with a combined tag of dimension bm across m copies.

## Consequences for the false dyadic-square family

Apply this construction to the repaired law P of [tensor-affine-tests.md](tensor-affine-tests.md), on n=2 ell r bits, and take even b tending to infinity with b=o(log r), for example twice the integer part of sqrt(log_2 r). The tagged law stays dyadic-square. Its entropy increases by b and its influence by b/2, so H/I still diverges. It has simultaneous autocorrelation phases for every particular subgroup of rank <=bm/2 on the mth tensor power, though the phases depend on the subgroup.

Both affine-cell tests still hold for every tensor power. For an affine cell V of codimension k, project along the entire tag. If the tag fibres have codimension t in the tag space, the projected base cell has codimension k-t and the V probability is 2^(-t) times the base cell probability. For k>t apply the base bound; the target square-root mass decreases upon appending the tag, while the base mass divisibility bound gives at least the precision required in the larger ambient space. For k=t the cell mass is exactly 2^(-k), which suffices for the absolute bound since bm>=2 and also for the divisibility test.

Despite these local phase assignments, the tagged tensor law cannot be Boolean in a growing range. In the growing-power proof in the linked note, include the projection onto the zero tag frequency of all copies, together with the 2m group-flip tests. It averages 2^(m(b+2)) signed values. Rescale by 2^(m(1+b/2)); the lattice spacing is then 2^(1-m(1+b/2)). Both retained squared mass and discarded squared mass before this rescaling have a common factor 2^(-bm), so all row moment estimates are unchanged. Each previous bound remains valid with m in the spacing factor replaced by m(1+b/2). For fixed gamma<min(1/2,ell/8), the contradiction therefore holds provided m(1+b/2)<=gamma log_2 r. This includes an unbounded range of tensor powers in the displayed example. No claim is made about global phases for larger powers.

## Scope and comparison

The earlier [locally phase-feasible construction](near-boolean-audit.md) uses local balancing of integer weights without adding this independent tag; it also addresses near-Boolean real realizations. The present elementary tag argument is not a replacement for those claims. Its point is to put growing-rank local signed feasibility together with all the tensor affine magnitude/divisibility tests, exact dyadic squares, and a robust joint nonrealizability witness in one family. The ordinary quadratic polar-form calculation is standard (see [Carlet, Boolean Functions for Cryptography and Coding Theory](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), section 6.2); the asserted consequence is the limitation of this combination of spectral tests, not a new fact about quadratic derivatives. It is not an FEI counterexample.

Run `python3 -E -B -O papers/fei-plateaued-marginals/check-uniform-tag-phases.py` for exact correlation checks on arbitrary integer base amplitudes and random finite subgroups. These are finite checks of the phase construction, not a formal proof of the asymptotic family.
