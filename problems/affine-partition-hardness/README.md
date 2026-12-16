# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head e8b6f127 gives a second-moment obstruction for uniform random linear projections. If D is the number of unit points and Q is the target cube size, success probability is at most (Q-1)/(binom(D,4)+Q-1), because zero-image events of distinct unit quartets are pairwise independent. This gives O(1/M) success at cubic size or O(1/M^2) at quadratic size. It is not a worst-case size lower bound, nor a proof against conditioned sampling. Static gate passed.

Remaining: the possible quadratic-versus-cubic improvement would require a structured construction. The draft remains pending independent assembled review.
