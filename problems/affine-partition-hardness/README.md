# Minimum disjoint binary affine partition

Status: open

Latest outcome: The exact executable XOR-support emitter now instantiates the sparse allocator. For every enumerated pair and quartet, its compressed support evaluation is zero exactly when its coordinatewise source parity vanishes. The proof covers ordered tuples with repeats under the coordinate-frequency-three premise, uses only standard Lean axioms, and is checked in draft PR #540 at 6a286a80. The submission gate passed.

Remaining: Prove the coordinate-frequency-three premise for the concrete graph point list in Lean, and connect numeric support evaluation to the compressed point vectors and table. The full Lean graph-to-table bound is still quartic; the cubic end-to-end result remains a written proof. No general circuit lower bound is claimed.
