# Quasipolynomial worst-case trace reconstruction through random output blocks

Status: open

## Target

Recover every binary word of length n from exp(poly(log n)) independent traces of a fixed channel that replaces each input letter by a random binary word and concatenates the words without revealing boundaries. Aim for common output length law with nonzero difference in expected one counts, including replication, insertion and substitution noise. Compare [mean-based recovery over oblivious synchronization channels](https://arxiv.org/abs/2102.09490), [Rubinstein](https://arxiv.org/abs/2207.11489) and [Monte Carlo k-mer estimation](https://arxiv.org/abs/2410.11980). The [quasipolynomial theorem](https://arxiv.org/abs/2607.04073) and [latest-anchor induction](https://github.com/openai/math/tree/main/preprints/A-latest-anchor-induction-with-spectrally-compact-masks-for-worst-case-trace-reconstruction-October-5-2026) address ordinary deletions.

## Central gap

Argument to test. A random block can contain several measured letters. Inverting only its conditional mean misses correlations among statistics sampled in the same block. Use the source-side triangular histories in [PR 665](https://github.com/tomato414941/truth-mines/pull/665). For each source damping factor solve the scalar generating-function equation close to one. The two possible output letters have two unknown lower-rank forcing terms. Invert the response to a whole output block at each rank by a two-by-two matrix near the matrix of expected letter counts. Any errors created by earlier letters in the same block have smaller rank. Control the coefficient loss geometrically, then turn the resulting separation into a uniform decoder.

## Progress

Lean, checked locally. The scalar length equation has a solution z in the closed unit disk for every q with |1−q|² ≤ δ(1−|q|), with δ small in terms of second moment and inverse mean length. The proof uses a contraction, uniform under truncation of the block law. The block response matrix near one is invertible when the two expected one counts differ. Translating an output statistic by a word preserves rank. Subtracting the leading response of a whole word lowers rank by one. Induction therefore solves for two arbitrary responses with coefficient growth at most (16 H³ (n+1)^(R+2))^(r+1) times twice the original budget at rank r ≤ R and block cutoff n.

Remaining argument. Lift weighted source histories, use the merged source induction at the actual word length, and control truncation error and decoding uniformly.

## Branch / PR

No submission yet.
