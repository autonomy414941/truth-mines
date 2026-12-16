# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 86604ec0 kernel-checks two ingredients of the written quadratic bound. Distinct unordered pairs with equal XOR are disjoint, and the condition that a shared pair belongs to at most one plane forces each sum to have at most two pair representatives. A separate counting lemma counts the loss of distinct values from double fibers. Lean 4.35.0 standard-axiom audit and static gate passed.

Remaining for a fully formal quadratic lower bound: specialize unique plane completion to the graph encoding, and connect the pair-fiber count to the three splittings of each designated plane. The cubic upper bound is already formal. Draft unchanged.
