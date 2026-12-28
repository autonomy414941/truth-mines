# Time-zero observables and ordered Wilson insertions

For a genuine even-periodic infinite-volume Wilson limit, the physical map $q$,
Hilbert space, unit constant vacuum $Ω$, and one-step transfer $T$ are the ones
constructed in [the transfer theorem](Theorem.lean). The observable algebra here
contains **every continuous complex, gauge-invariant function** that depends
only on spatial links based at Euclidean time zero. It excludes the
time-directed links based there: site reflection sends such a link to an inverse
link based at time minus one. This is the infinite-lattice counterpart of the
[finite slice predicate](../TimeShiftAndZeroSlice.lean), not a periodic Hilbert
trace or a second Wilson measure.

The [reconstruction theorem](TimeZeroReconstruction.lean) proves the
[formal target](TimeZeroSpecification.lean): there is exactly one unital star
representation on the original, complete Hilbert space. Each slice observable
$f$ sends $q(v)$ to $q(fv)$ for every bounded-future-window test $v$. Its operator
norm is the essential supremum under the actual Wilson law, not necessarily
the supremum over all pointwise configurations. For every finite ordered list
and all nonnegative integer gaps, the vacuum expectation of the alternating
product of transfers and field operators equals the original Wilson integral
of the test-function product at the cumulative times. Empty lists and zero
gaps are included. No Markov identification of the full Hilbert space with
the time-zero slice, continuum limit, or mass gap is asserted.

**Source and proof.** Jorgensen, Neeb and Olafsson,
[*Reflection Positive Stochastic Processes Indexed by Lie Groups*,
§3.3, Lemma 3.16(a,d)](https://arxiv.org/pdf/1510.07445#page=15), gives the
boundary multiplication and ordered vacuum expectation result. The continuous
gauge-invariant lattice theorem here is not a claim to formalize the full
measurable von Neumann-algebra theorem or its Markov-case identification.

The reflected integration kernel need not be pointwise nonnegative. For a
boundary $f$ and an almost-everywhere bound $C$, take the continuous boundary
function $s$ equal to the square root of the positive part of $C²-|f|²$. Then

    ‖q(fv)‖² + ‖q(sv)‖² = C² ‖q(v)‖².

This makes multiplication well defined across the OS null space. Its extension
uses Mathlib's `LinearMap.extendOfNorm` along the actual dense map. Products
and adjoints are determined there. Conversely, testing the proposed bound at
the boundary state formed by the positive part of $|f|-C$ detects every
positive-measure violation. Induction on the insertion list uses the existing
`transfer_pow_localQ`; its right hand side is an ordinary product integral.
