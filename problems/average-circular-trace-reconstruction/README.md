# Average-case circular trace reconstruction

Status: solved

## Result

Lean. For every fixed deletion probability d strictly between 0 and 1, all sufficiently large n admit a deterministic decoder from at most exp(10^47 (log log n)^131 / (1-d)^2) independent circular traces with average failure at most n^(-10). The number of traces is at most n^ε eventually for each ε>0. The source is uniform on length-n binary strings, observations are iid deletions followed by uniform rotation of survivors, and the goal is exact recovery up to rotation. No running time bound is claimed.

This resolves open problem 3 in [Narayanan and Ren, Section 6](https://arxiv.org/abs/2009.01346), with the source model and error target of their Theorems 1.4 and 4.1. Their sample bound is polynomial. [Burudgunte, Valiant and Wang](https://arxiv.org/abs/2512.02412) analyze constant sparsity. No prior subpolynomial solution found in the prior-art checks. OpenAlex rate limited the initial pass. The final pass completed across all applicable sources.

## Argument and verification

Lean. A short-word assembly argument replaces small-population isolation. Reweighting cuts and mixing two decisions on the first bit transfers uniform output cuts to uniform input cuts at constant loss. Scan until a fixed delay after the first passing marker. Whatever happens on the competing input, the unseen suffix has an ordinary deletion law mixed over input suffixes. Evaluate bounded embedding counts after skipping each of a range of numbers of further survivors. A complex arc argument recovers the probabilities of exact short prefixes uniformly over arbitrary suffix mixtures.

Lean. Each nearby input position is reached with probability at least the retention rate in the sum over output skips. Thus agreement forces some competing segment to use only the permitted short words from the reference region. Uniqueness of their overlapping contexts in that region forces a long common segment. Independent disjoint trials give a suitable region with high probability.

Lean. Given a common segment, move the first mismatch to the interior of a short block. The random cut prepends extra symbols but leaves the advance unchanged on a successful lock with enough survivors. The linear comparison yields a test shared by all reliable continuations. Concentration controls all tests on the same samples. All 26 modules passed the compiled audit and static checks. The headline theorem TruthMines.RoundAverage.average_circular_trace_reconstruction uses only propext, Classical.choice and Quot.sound.

## Branch / PR

[Ready PR 688](https://github.com/tomato414941/truth-mines/pull/688)
