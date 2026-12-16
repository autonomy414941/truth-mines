# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 6ac38041 strengthens the prior-art separation to an input actually produced by the earlier set-cover encoding. One set with three independent representatives produces five unspecified fibers; their totalization has cover optimum six but disjoint partition optimum seven. Pigeonhole and scatteredness force one fiber-contained block per fiber at the six-block threshold, and power-of-two sizes then force it to be the whole fiber. The remaining three positive points cannot be one affine block. This disproves the unchanged threshold, not a modified calibration. Static gate passed. Both finite Python verifiers were freshly replayed: each passed 962 graphs under optimized mode.

Remaining: independent assembled review and publication bar. Draft remains unchanged.
