# Proof review and exact checks

## Independent derivations

A separate Claude session received the strip problem and the proposed lattice approach without the manuscript. It derived the sampling quotient and the converse using arbitrary bounded sequences of transverse data. It pointed out that division at a boundary strip sample holds on extendible functions and in general gives a closed ideal. The proof uses Gaussian approximants before division. Another session reconstructed the central and noncentral cases on the ball. The scalar evaluation net in the proof handles real exponential weights, even at the two extreme strip heights.

A reviewer of the normal derivative argument checked compactness on the scaled Siegel domains and the forward-difference estimate. The hypotheses include bounded holomorphic data and continuous boundary values away from the exceptional point. In a separate session a manuscript referee returned **ACCEPT** for the dimension reduction, endpoint, prescribed-modulus construction and individual inverse-cost identities. Its suggestions included stating the coordinatewise polydisc endpoint in full and making the uniform weighted norm estimate explicit. Both are in the statements.

A separate referee reviewed the Heisenberg action, all-scale transverse derivative bounds and averaging of bounded solutions. The verdict was **accept with minor revisions**. The proof now bounds the slow growth factor explicitly, specifies the translation subgroup and gives the Lipschitz orbit estimate. The finite checks include the generator in ball coordinates. Another reviewer independently verified the common-ultrafilter left inverse, the coordinate-fiber condition and the continuous retraction of the fiber onto the full maximal ideal space. The existence of the required substitution is proved in the preceding construction.

An independent reviewer rederived the prescribed-entry gluing argument, including the strict positive-real-part condition, the norm bound on the unused weights and the Montel limit for each repeated slot. The verdict was **accept with minor revisions**. The statement specifies the change from length $m+1$ to length $m$ and the non-effective nature of the resulting uniform bound. The argument uses one hyperbolic coordinate on both domains, and the polydisc qualitative-to-uniform equivalence is attributed to Brudnyi. A source check also identifies the same-length implication as a consequence of Kusakabe’s universal-map theorem on both domains. The explicit extra entry is independent of all row parameters.

## Finite checks

Both scripts run from this directory.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The first verifier checks 25 rational angle parameters, 162 two-variable Laurent division cases, eight Heisenberg translation compositions, 40 generator and scaling cases, 612 prescribed-entry packing cases and 1,366 weighted scale comparisons. Its controls include omission of the central cocycle for noncommuting translations, cancellation with a linear guard and failure of a fixed scale ratio to isolate a slot.

The second verifier was written in a separate Claude session from descriptions of the identities without the manuscript or the first verifier. Its ball-coordinate, finite-difference, weight and automorphism routines make 2,152 exact checks over Gaussian rational numbers. For example, replacing the transverse square-root scaling by linear scaling sends an interior witness outside the ball. At a complex point with negative real normal coordinate, the sum of two absolute weights is exactly (28/25), exposing where positivity of the half-plane enters the proof. Unrelated exploratory checks from the independent output were omitted.

The finite checks exercise algebraic identities and signs. The infinite-dimensional quotient identities, limits of bounded holomorphic functions and all-scale modulus estimates are established in the analytic proof.
