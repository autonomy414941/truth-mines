# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 6e05bff4 replaces removable assertions in check_examples.py with explicit checks; the old optimized replay did not execute those assertions. The hardened optimized replay passed 962 graphs. It now uses direct subset dynamic programming on all eligible labelled source graphs through four vertices to verify exact original and compressed optima independently of the plane-packing formula. The separate sparse checker already used explicit exceptions and its earlier replay remains valid. Static gate passed.

The README also records a sharp boundary for the intersection graph of planes when there is no three-flat: maximum degree two admits exact polynomial time by path/cycle independent sets; degree three already suffices for the reduction. This is distinct from point-plane incidence frequency. Draft remains pending independent assembled review.
