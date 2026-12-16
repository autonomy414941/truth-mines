# Fixed-alphabet second term for non-overlapping codes

Status: open

## Target

Determine the logarithmic correction to the optimal fixed-alphabet non-overlapping code size S_n(q). If a=1−1/q the conjectural normalized expansion is nS_n(q)/qⁿ = (a/e)(1+log_q(n)/n)+O_q(1/n).

## Evidence and route

Argument (primary sources): [Blackburn, Theorem 1](https://arxiv.org/abs/2611.21913v3) gives an upper error O_q(n^(−1/4)). [Yoshida](https://doi.org/10.5281/zenodo.24690069) achieves the displayed expansion for an explicit family and leaves the coefficient for the optimum open. The key is the matching upper bound over arbitrary integer partition profiles, including binary ones.

Argument to test: Blackburn's Lemma 13 bounds the objective by a multiple of the product of the left and right remaining masses after a cutoff, plus a convolution term. Look for an asymmetric cutoff or a new weight that removes this last term when the cutoff is only O(log n) levels from the end. Profiles close to the leading constant should initially resemble the Gilbert–Levenshtein profile.
