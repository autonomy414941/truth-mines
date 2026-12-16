# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head f0f462b5 now kernel-checks the quadratic lower bound M(M-1) <= 4*2^t for injective graph-point encodings into t bits reflecting all zero four-point XORs. This includes nonlinear encodings. Canonical pair enumeration, bounded fiber counting and the nonlinear transfer all passed Lean 4.35.0 with standard axioms and no warnings; the static gate passed. The sharper constant counting three double fibers per plane remains in the written proof. The cubic constructive upper bound is already checked.

The unresolved research question is whether there is a structured general encoding that improves the cubic upper exponent. Draft still awaits independent assembled review.
