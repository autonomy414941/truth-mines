# Varopoulos–Carne bounds

This chapter formalizes [Lyons and Peres, *Probability on Trees and
Networks* (Cambridge University Press, 2016), §13.2, Theorem 13.4,
pp. 432–434](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf), including the
operator-norm factor. The scalar polynomial truncation used in the proof
also appears in [Sachdeva and Vishnoi, *Faster Algorithms via
Approximation Theory*, §3, Theorems 3.1 and 3.3, pp. 145–147, and §8,
Theorem 8.2](https://doi.org/10.1561/0400000065). See also the explicit
binomial Chebyshev truncation formula in [Saibaba, *Approximating
monomials using Chebyshev polynomials*, Theorem 1](https://arxiv.org/abs/2101.06818).

## Theorems and constructions

* [PolynomialPowerApproximation](../../Analysis/PolynomialPowerApproximation.lean)
  works with Mathlib's real polynomials and integer-indexed Chebyshev
  polynomials. For natural n and d, the approximation is the normalized
  binomial sum of T_(2k−n) over |2k−n| ≤ d. The polynomial has degree at
  most d, equals X^n if n ≤ d, and has uniform error on [−1,1] exactly
  the mass of the discarded binomial coefficients (the error is
  attained at 1). For n > 0, that mass is at most
  2 exp(−(d+1)^2/(2n)), derived by the two-sided exponential moment bound.
* [Operator](Operator.lean) uses the real continuous functional calculus
  of a genuine bounded self-adjoint operator A on a complex Hilbert
  space. The operator norm rescales the Chebyshev approximation; the actual
  operator-norm error is proved for both the unit interval and any
  interval containing the spectrum. If
  all matrix coefficients ⟨u,A^j v⟩ vanish for j < d,
  norm_inner_pow_le_gaussian gives
  |⟨u,A^n v⟩| ≤ 2 ‖u‖ ‖v‖ ‖A‖^n exp(−d²/(2n)), for n > 0.
  The sharper discarded-mass estimate is also proved.
* [MarkovOperator](MarkovOperator.lean) constructs the actual transition
  operator P on L² of a reversible measure π, by the existing integral
  Schur test. The input is a native Mathlib Markov kernel on any
  countable space with measurable singletons, native reversibility,
  and positive finite singleton masses of π. The measure π need not
  be a probability or even a finite measure. The operator is a
  self-adjoint contraction, acts pointwise by the true transition sum,
  and its powers on singleton indicators agree with the native kernel
  powers via Chapman–Kolmogorov.
* [Kernel](Kernel.lean) builds the native undirected support graph of
  the transition kernel (excluding loops). No transition can cross
  more graph edges than the number of steps. For n > 0,
  carne_varopoulos proves the standard bound
  
  p_n(x,y) ≤ 2 sqrt(π{y}/π{x}) ‖P‖^n exp(−dist(x,y)²/(2n)).
  
  The graph distance is Mathlib's natural-valued distance. Disconnected
  pairs have exactly zero transition probability, proved separately by
  kernel_pow_eq_zero_of_not_reachable; this accounts for Mathlib's
  convention that the natural-valued distance in that case is zero.
  The contraction-only version is a corollary.

The operator norm is the complex L² operator norm. For a real transition
kernel this is also the usual real L² norm: real and imaginary parts
are acted on separately, and their squared L² norms add. No a priori
spectral gap, finite state-space bound, or abstract matrix-coefficient
locality hypothesis is assumed in the kernel theorem.
