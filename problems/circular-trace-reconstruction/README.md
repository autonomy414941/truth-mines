# Worst-case circular trace reconstruction at unrestricted lengths

Status: solved

## Target

Give a subexponential sample bound at every length for worst-case binary trace reconstruction under iid deletion followed by uniform rotation. This is open problem 2 in [Narayanan and Ren, Section 6](https://arxiv.org/abs/2009.01346). Their exp(Õ(n^(1/3))) theorem needs at most two prime factors with multiplicity. [Burudgunte, Valiant and Wang](https://arxiv.org/abs/2512.02412) analyze constant sparsity and prove a degree-six cyclic invariant theorem. The [quasipolynomial linear trace theorem](https://arxiv.org/abs/2607.04073) uses an identified beginning.

## Strategy

Argument, now checked in Lean. Sample a source position at a uniform cut and identify a rare short context. If context counts differ, use a test localized at the cut. For identical counts, the continuations after the chosen context form two small disjoint populations. Use products of separating tests, conditional on the same hidden start, to separate the two populations. Bound both the cost of extracting source contexts from deletion traces and the cost of products at decreasing retention rates. The law of a uniformly rotated output needs special care, since uniform input cuts bias the first survivor by the preceding gap.

## Progress

Lean, checked locally. A short context leaves few distinct rotations in the union of the two orbits. A failure of injectivity at length m yields a pair witnessing strict growth of context counts at each length up to m, by shifting a first difference. Thus some prefix has at most 2 ceil(n/m) possibilities. We can isolate a single continuation on this set at log cost O(M² (log n)^131) for M possible continuations. Scale the damping, aperture and log loss in the linear source induction by 1/M, 1/M and M respectively. The centered product of the resulting triangular statistics vanishes on all competitors and has a stable joint inverse on one trace.

Lean, checked locally. Summing over all retained starting positions and mixing the two decisions on the first surviving bit represents a sum over all source cuts exactly. An embedding polynomial records skipped letters before matching a given prefix and scores the remaining suffix. Its constant coefficient is exact prefix selection, and a short arc gives an observable value with controlled loss.

Lean. For every fixed deletion probability d in (0,1), at all sufficiently large n, take k = ceil(n^(1/3)) and prefix length k². The theorem circular_trace_reconstruction gives a deterministic decoder from at most exp(1600000/(1-d) n^(2/3) (log n)^131) traces and proves this count is subexponential. Uniform failure probability is at most exp(-n) for recovery up to rotation. All 19 modules passed the compiled audit and static checks. This solves the subexponential alternative. It leaves the general exponent 1/3 question and efficient decoding open.

Literature search. The prior-art searches found no prior subexponential upper bound without length or sparsity restrictions. OpenAlex rate limited both searches.

## Branch / PR

[Ready PR 672](https://github.com/tomato414941/truth-mines/pull/672)
