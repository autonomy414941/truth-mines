# Worst-case circular trace reconstruction at unrestricted lengths

Status: open

## Target

Give a subexponential sample bound at every length for worst-case binary trace reconstruction under iid deletion followed by uniform rotation. This is open problem 2 in [Narayanan and Ren, Section 6](https://arxiv.org/abs/2009.01346). Their exp(Õ(n^(1/3))) theorem needs at most two prime factors with multiplicity. [Burudgunte, Valiant and Wang](https://arxiv.org/abs/2512.02412) analyze constant sparsity and prove a degree-six cyclic invariant theorem. The [quasipolynomial linear trace theorem](https://arxiv.org/abs/2607.04073) uses an identified beginning.

## Strategy

Argument to test. Sample a source position at a uniform cut and identify a rare short context. If context counts differ, use a test localized at the cut. For identical counts, the continuations after the chosen context form two small disjoint populations. Use products of separating tests, conditional on the same hidden start, to separate the two populations. Bound both the cost of extracting source contexts from deletion traces and the cost of products at decreasing retention rates. Also examine cyclic invariant tests if the anchor method loses too much precision. The law of a uniformly rotated output needs special care, since uniform input cuts bias the first survivor by the preceding gap.

## Branch / PR

No submission yet.
