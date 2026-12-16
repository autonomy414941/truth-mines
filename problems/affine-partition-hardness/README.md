# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 now includes the compiled end-to-end theorem cubic_graph_to_boolean_table: in terms of the number M of graph-encoding points, the full truth table has length at most 12M + 24M^3, preserves the independent-set versus affine-partition decision threshold, and includes no three-dimensional flat. The output support is executable; a choice-based inverse is used only in proofs. Standard axioms only; submission gate passed at 9513fc00.

Remaining: draft review of framing, prior art and runtime/complexity statements. The theorem is a reduction for minimum disjoint affine partitions, not an unrestricted circuit lower bound.
