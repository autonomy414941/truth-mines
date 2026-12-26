# Generalized trace reconstruction with few random coordinates

[Rivkin, Valiant and Valiant](https://arxiv.org/abs/2412.00674) ask in
Section 1.1 whether strong lower bounds persist if all but $k$ of the
source probabilities are zero or one. Their Theorem 2 gives an
$\exp(\Omega(\sqrt n))$ lower bound at constant coordinate accuracy
in the unrestricted model.

[The main theorem](Solution.lean) (stated as
`Claim.generalized_trace_reconstruction` in [Statement.lean](Statement.lean))
gives an upper bound of
$$
\varepsilon^{-2}\exp\big(420((\log n)^{131}+k^2\log n)\big)
$$
traces, for every fixed deletion probability in $(0,1)$, all sufficiently
large $n$, every $k$, and every $0<\varepsilon\le1$. It achieves **total**
coordinate error at most $\varepsilon$ with failure at most $e^{-n}$.
Hence at constant accuracy the unrestricted lower bound cannot persist
for $k=o(n^{1/4}/\sqrt{\log n})$. The bound is quasipolynomial for
polylogarithmic $k$. The precise transition is open. The result gives
no running time guarantee.

[The independent model](Statement.lean) (analyzed in [Bernoulli.lean](Bernoulli.lean)) draws fresh independent bits
with the given probabilities for each trace. The same decoder also
recovers a distribution with arbitrary dependencies among the random
coordinates in total variation. It receives no list of their positions.
Even independent probabilities on $k$ sites can give $2^k$ possible
words, making direct sparse population bounds costly.

## Proof

* [The multiplication rule](Multiplier.lean) takes an arbitrary test of a
  trace and constructs a test whose expectation is multiplied by
  $\sum_i z^i x_i$ at the source word $x$. Conditioning on the first bit
  gives a recurrence. For $z=(1+n^{-4})^j$ with $0\le j\le n$, the
  norm grows by at most $n^3$.
* [Interpolation](Interpolation.lean) uses linear combinations of these
  operators. For a face with free positions $I\cup\{i\}$, weights
  $\prod_{a\in I}((1+n^{-4})^j-(1+n^{-4})^a)$ at position $j$ vanish
  on the other free positions. The two slices at $i$ have readings
  separated by at least $n^{-4|I|}$.
* [Selection](Selection.lean) uses the farther slice from a target
  word to center an affine multiplier. Squaring preserves nonnegativity
  of the source expectation. Each step removes a slice at a cost of
  $n^{O(k)}$. The remaining singleton needs only one pairwise
  separation, regardless of $k$.
* [Comparison](Comparison.lean) uses a test for a target word and a
  candidate face. Its source expectation is one at the target, zero
  on all other words of that face and nonnegative everywhere. Agreement
  on the tests bounds every mass deficit. Summing only over the true
  support controls total variation. [Concentration](Estimator.lean)
  handles the entire family of at most $8^n$ tests simultaneously.
