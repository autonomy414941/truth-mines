# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 8fa1dd94 proves the finite accounting needed for the sharper quadratic constant. With at most two representatives per sum, every duplicated value consumes two charged input pairs, yielding 2 times the input count at most 2 times the palette count plus the charge count. A second lemma bounds charges covered by six-item blocks. Both are kernel-checked with standard axioms and no warnings, and the static gate passed.

To finish the sharper formal constant, mark each pair lying in a designated plane, prove duplicate pairs are all so marked, enumerate those pairs by restricting the global point order to each plane (six per plane), and remove zero from the output palette. The earlier quadratic-order lower bound and cubic output upper bound are already formal; Draft review remains pending.
