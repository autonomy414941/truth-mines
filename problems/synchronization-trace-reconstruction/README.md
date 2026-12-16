# Quasipolynomial worst-case trace reconstruction through random output blocks

Status: solved

## Target

Recover every binary word of length n from exp(poly(log n)) independent traces of a fixed channel that replaces each input letter by a random binary word and concatenates the words without revealing boundaries. Aim for common output length law with nonzero difference in expected one counts, including replication, insertion and substitution noise. Compare [mean-based recovery over oblivious synchronization channels](https://arxiv.org/abs/2102.09490), [Rubinstein](https://arxiv.org/abs/2207.11489) and [Monte Carlo k-mer estimation](https://arxiv.org/abs/2410.11980). The [quasipolynomial theorem](https://arxiv.org/abs/2607.04073) and [latest-anchor induction](https://github.com/openai/math/tree/main/preprints/A-latest-anchor-induction-with-spectrally-compact-masks-for-worst-case-trace-reconstruction-October-5-2026) address ordinary deletions.

## Central gap

Strategy. A random block can contain several measured letters. Inverting only its conditional mean misses correlations among statistics sampled in the same block. Use the source-side triangular histories in [PR 665](https://github.com/tomato414941/truth-mines/pull/665). For each source damping factor solve the scalar generating-function equation close to one. The two possible output letters have two unknown lower-rank forcing terms. Invert the response to a whole output block at each rank by a two-by-two matrix near the matrix of expected letter counts. Any errors created by earlier letters in the same block have smaller rank. Control the coefficient loss geometrically, then turn the resulting separation into a uniform decoder.

## Progress

Lean, checked locally. The scalar length equation has a solution z in the closed unit disk for every q with |1−q|² ≤ δ(1−|q|), with δ small in terms of second moment and inverse mean length. The proof uses a contraction, uniform under truncation of the block law. The block response matrix near one is invertible when the two expected one counts differ. Translating an output statistic by a word preserves rank. Subtracting the leading response of a whole word lowers rank by one. Induction therefore solves for two arbitrary responses with coefficient growth at most (16 H³ (n+1)^(R+2))^(r+1) times twice the original budget at rank r ≤ R and block cutoff n.

Lean. The full theorem gives exp(11 (log n)^131) independent traces and error at most exp(−a n) for some a>0 for all sufficiently large n, uniformly for all words. The channel must have a finite positive exponential moment and unequal expected one counts. The decoder takes only the list of concatenated traces. There is no running-time claim. Weighted source histories lift exactly through the truncated channel. Pad the two candidates on the right, apply the merged source induction and average out the known suffix. The lifted test has magnitude at most exp((log n)^16) on the support. Real or imaginary parts, normalization and concentration give a simultaneous decoder. Replacing emissions of length at least n by zero length changes failure probability by at most the number of draws times the discarded mass. Exponential integrability absorbs this error.

Lean. All 25 modules built and passed the compiled audit with the standard axioms. Static checks passed. A separate test instantiated the unbounded law Pr[M=k]=2^(−k−1) with k identical copies of the input bit.

Literature comparison by argument. The signal condition is nonzero contrast at one, stronger than nonidentical generating functions in Cheraghchi et al., Theorem 1. Their method is restricted to coordinate means. This proof uses correlations. Both prior-art searches were rate-limited by OpenAlex.

## Branch / PR

[Ready PR 669](https://github.com/tomato414941/truth-mines/pull/669).
