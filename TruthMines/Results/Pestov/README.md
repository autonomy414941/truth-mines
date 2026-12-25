# A counterexample to Pestov's conjecture

This package formalizes a counterexample to Pestov's conjecture (*Some universal constructions in abstract topological dynamics*, Conjecture 11.5 and Corollary 11.3; see also Bartošová and Zucker, *Fraïssé structures and a conjecture of Furstenberg*, Conjecture 1.1).

The automorphism group `Tree` of the binary canopy tree is a locally compact, second-countable, non-discrete, non-precompact Polish group with an unbounded leaf orbit (while its compact open leaf stabilizers have bounded orbits). Its right flow `ordering` of independent child orderings is minimal and its enveloping ambit `ordering.Envelope` is already the greatest ambit of `Tree`. Consequently, the canonical pointed map from the greatest ambit to the enveloping ambit of the universal minimal flow is a homeomorphism.

## Formal layout

- [Statement.lean](Statement.lean) declares the topological group `Tree`, right flows `Action`, enveloping ambits `Action.Envelope`, the ordering flow `ordering`, `Precompact`, `Canonical`, and the two claims `Claim.canonical_iso` and `Claim.pestov_counterexample`.
- [Solution.lean](Solution.lean) proves `canonical_iso` and `pestov_counterexample` using the supporting modules [Tree.lean](Tree.lean), [Dynamics.lean](Dynamics.lean), [Envelope.lean](Envelope.lean), [Ordering.lean](Ordering.lean), [Graph.lean](Graph.lean), [Matching.lean](Matching.lean), [Coding.lean](Coding.lean), [Greatest.lean](Greatest.lean), [Readout.lean](Readout.lean), [Minimal.lean](Minimal.lean), [Nonprecompact.lean](Nonprecompact.lean), [Stabilizer.lean](Stabilizer.lean), and [Isomorphism.lean](Isomorphism.lean).
