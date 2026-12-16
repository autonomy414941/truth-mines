# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head fbca42de now kernel-checks the sharper finite lower bound 2^t >= 1+binom(M,2)-3P for any injective reencoding of the binary graph points that creates no new affine planes. Each repeated-sum pair is charged to a designated plane, its six pairs are enumerated in the global order, and the palette excludes zero. Nonlinearity is allowed, and the forward preservation of old planes is not required. The theorem proves the sharp counting lower bound, while the exact enumeration of double fibers remains written. Lean 4.35.0 standard-axiom and static audits passed.

The cubic constructive upper bound remains unchanged. Closing the quadratic/cubic gap, rather than adding another counting variant, is the mathematical question. Draft still awaits independent assembled review.
