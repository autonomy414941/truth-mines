# Proof dependencies for dots and w-9a2d

This is a local paper handoff. The category implication for arbitrary vacuum data is **open**. The two counterexamples concern causal endpoints of optical products. Neither gives an extendible maximal development arising on a nonmeagre set of data.

## Statement and interface

Keep the statement from `8627e2d1dccb45e46c94336a9bc404d2cbb2cd48` on `scc-flagship-statement`, also used on `scc-flagship-w9a2d`. The copy `Anchor.lean` used for the reductions has SHA-256 `e3eb30c683acb7eaeb17f6d0c7723d86de2cf07d97a7d4cd0404326f64cf68da`. The predicate `futureBoundary4` requires a smooth curve timelike **at the endpoint**. The metric of the extension has weak derivatives on every smooth chart. All field equations in the proofs below are used on the original side.

For a fixed spatial manifold with its fixed end structure, use `Direct.target_iff` in `DirectSCC/Canonical.lean` and `Direct.bad_subset` in `DirectSCC/Goal.lean`. These reduce to a single development with a first exit strip. A sufficient way to finish is to exclude the strip for a dense G-delta in the actual all-order topology. The reduction by itself makes no genericity assertion about the possible kinds of exit.

## Which part of the paper is needed?

1. If a smooth timelike crossing reaches an interior label of a regular double-null face, use the change of angular coordinates in Section 6 of **boost.tex**. Then use the first, longitudinal implication of `Claim.null_face_in_spacetime` in Truth Mines #1762. This gives the continuous injective attachment. The stronger admissibility assumptions in the second implication are unnecessary here.
2. Use Section 7 in the original coordinates with shift in the incoming direction. First control the squared speed of the transition by integrating the three bounded-geometry momenta of a target vertical. Then use the mixed vacuum identities, the second screen Hessian and the rank-one curl identity. Retain the terminal cut term in both integrations. The primitive in transported angles removes the terminal time weight using only the Jacobian of the angular flow. The conclusion is finite outgoing optical energy on an open subpatch. Infinite energy on every open subpatch thus excludes the crossing, for either incoming sign.
3. If the input is only a causal curve ending at the face, the preceding two steps need a crossing. Under the negative limiting trace in (4), Section 6 first gives a retained ray. Sections 2–4 produce a positive measure set of rays in a compact chart. Section 5 produces a smooth crossing. The order is important. An almost everywhere frame bound alone can be vacuous.
4. **kundt.tex** tests the distinction between strict contraction at all interior points and a uniform negative upper bound at the limit. **point.tex** tests the distinction between a nonzero limiting form and a negative limiting trace for a single ray. Section 10 of **boost.tex** is an alternative trace estimate on retained rays. It does not give the crossing argument under the reduced regularity by itself.

All additions in this folder are paper arguments and computational checks. They have no status as a Lean verification of these steps.

## Unresolved global input

One must still treat every possible exit strip, including compact pasts and limits associated with a distant initial end. In the noncompact case, optical gain along selected null signals does not imply a lower bound for the transported vacuum shear on every patch. The extremal example in **Research/Extremal** illustrates the danger. On a given open optical face the actual missing input is local divergence of the original-side energy plus the geometric hypotheses, or another independent obstruction. A countable cover by such faces and suitably controlled corners would itself require proof. No restriction to a stationary exterior or to vacuum on the far side is part of the statement.
