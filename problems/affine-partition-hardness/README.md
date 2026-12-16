# Minimum disjoint binary affine partition

Status: open

Latest outcome: Lean proves that XOR of the numeric images equals evaluation on the XOR support, and that all numeric point images fit the cubic palette's bit width. For concrete graph points, pair and quartet XOR now vanishes before compression if and only if the XOR of numeric images vanishes. The checked, standard-axiom proof is in draft PR #540 at e2d8fb07; submission gate passed.

Remaining: transport to fixed-width bit lists and reuse the partition and geometry transfer to obtain the cubic complete truth-table theorem. Currently the complete Lean graph-to-table theorem is quartic, and the end-to-end cubic theorem remains a written proof.
