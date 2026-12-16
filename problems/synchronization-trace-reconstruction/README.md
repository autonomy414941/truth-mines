# Quasipolynomial worst-case trace reconstruction through random output blocks

Status: open

## Target

Recover every binary word of length n from exp(poly(log n)) independent traces of a fixed channel that replaces each input letter by a random binary word and concatenates the words without revealing boundaries. Aim for common output length law with nonzero difference in expected one counts, including replication, insertion and substitution noise. Compare [mean-based recovery over oblivious synchronization channels](https://arxiv.org/abs/2102.09490), [Rubinstein](https://arxiv.org/abs/2207.11489) and [Monte Carlo k-mer estimation](https://arxiv.org/abs/2410.11980). The [quasipolynomial theorem](https://arxiv.org/abs/2607.04073) and [latest-anchor induction](https://github.com/openai/math/tree/main/preprints/A-latest-anchor-induction-with-spectrally-compact-masks-for-worst-case-trace-reconstruction-October-5-2026) address ordinary deletions.

## Central gap

Argument to test. A random block can contain several measured letters. Inverting only its conditional mean misses correlations among statistics sampled in the same block. Use the source-side triangular histories in [PR 665](https://github.com/tomato414941/truth-mines/pull/665). For each source damping factor solve the scalar generating-function equation close to one. The two possible output letters have two unknown lower-rank forcing terms. Invert the response to a whole output block at each rank by a two-by-two matrix near the matrix of expected letter counts. Any errors created by earlier letters in the same block have smaller rank. Control the coefficient loss geometrically, then turn the resulting separation into a uniform decoder.

## Branch / PR

No submission yet.
