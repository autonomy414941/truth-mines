# Real spherical Whittaker functions

For every rank, [GiventalEntire](GiventalEntire.lean) proves
`realWhittaker_entire_continuation` for the normalized real spherical
Jacquet integral. The underlying group is the actual real general linear
group, not an abstract family satisfying a radial recurrence.

* For strictly decreasing real parts of the inducing parameters, the
  integral in the strict upper entries is absolutely convergent at **every**
  invertible matrix. It uses the standard simple-root character and the
  existing Gram-coordinate spherical section. Its normalizer is
  ∏ᵢ<ⱼ Γℝ(1+aᵢ−aⱼ).
* On positive diagonals the normalized integral equals the half-modulus
  times the Gaussian Givental integral. [JacquetGivental](JacquetGivental.lean)
  establishes this by unfolding a rectangular Godement integral using the
  normalized real Iwasawa Haar measure.
* The resulting function `giventalWhittaker` on the whole group is jointly
  entire in all complex inducing parameters; it transforms by the generic
  character on the left and is right orthogonally invariant. The proof
  bounds all exponential moments of the triangular integral and constructs
  the multivariable analytic expansion. It does not assert convergence of
  the original unipotent integral outside the chamber.

At rank two and the identity the integral specializes, in the conventional
Bessel notation, to 2 K_{(a₀−a₁)/2}(2π), in agreement with Ishii–Stade,
Proposition 1.2. This is a normalization check, not a separately formalized
Bessel identity. The diagonal API `giventalWhittaker_diagonal` supplies the
Whittaker functions used in the Rankin–Selberg integral below; its strip
upper bound alone does not evaluate that integral.
`realGenericCharacter_root` identifies the character on each simple root.

This is the real class-one case of the Gaussian recurrence in
[Ishii–Miyazaki, §3.1 and Theorem A.1](https://arxiv.org/html/2006.04095v1#A1),
with the spectral order reversed and the normalization of
[Ishii–Stade, §1](https://arxiv.org/abs/1102.2457). See also
[Gerasimov–Lebedev–Oblezin, on the Givental representation](https://arxiv.org/abs/1101.4567).
The scope is spherical Whittaker functions at the real place only, not a
general archimedean Kirillov model or a completed global L-function.

## The two real spherical Rankin–Selberg integrals

[`realGroupStade`](GroupStade.lean) proves both parts of
[Ishii–Stade, Theorem 2.2](https://arxiv.org/pdf/1102.2457#page=27).
The source states the gamma identities for adjacent ranks (part 1) and equal ranks (part 2). Our Givental/Baxter proof, instead of the source's Barnes-integral argument, also proves absolute convergence of the actual quotient integrals throughout the explicit domain `Re(s+aᵢ+bⱼ)>0` for every pair. In this domain the value is `∏ᵢ ∏ⱼ Γℝ(s+aᵢ+bⱼ)`. It also equals the corresponding integral in
the positive simple-root coordinates of the proof of Proposition 2.1,
including the normalization factor `2^n` or `2^m`. The product
continues meromorphically in `s`; no convergence of the original
integral outside the indicated domain is asserted.

* [UnipotentQuotientHaar](UnipotentQuotientHaar.lean) constructs the
  measure on the native left-unipotent coset setoid and proves the Weil
  integration formulas for nonnegative measurable and integrable Bochner tests
  against the existing GL Haar and the two-sided upper-entry Haar measure. It uses the same `inverseCoset`, `descend` and left-average API
  as the finite places: the carrier is exactly `Gn n ℝ ⧸ Gn.N n ℝ`,
  with `g ↦ [g⁻¹]`. The orthogonal Haar measure has mass one, and the
  positive-diagonal convention includes the sign factor `2^n`.
  [QuotientHaarUniqueness](QuotientHaarUniqueness.lean) uses a normalized
  real Iwasawa cutoff to prove uniqueness and right-translation invariance
  through the same cutoff/disintegration lemmas as the finite places.
  [QuotientRadialIntegration](QuotientRadialIntegration.lean) transfers
  absolute integrability and the Bochner integral.
* [OppositeWhittaker](OppositeWhittaker.lean) proves covariance and actual
  Jacquet realization in the chamber and joint entire continuation for the opposite generic character. Conjugating
  the spectral parameters as well as the value preserves the independent
  spectral variables in the radial product.
* [EqualGroupStade](EqualGroupStade.lean) uses the real last row for
  the bundled Euclidean Schwartz Gaussian `rowSchwartzGaussian` and
  `|det g|^s`. [AdjacentGroupStade](AdjacentGroupStade.lean)
  uses the existing mirabolic block embedding `diag(g,1)` and
  `|det g|^(s-1/2)`. The Givental/Baxter recursion proves absolute
  convergence and evaluates the integral; the gamma product is not an
  assumed property of the sections.
* These are class-one unramified real-place factors, not a nonspherical
  local converse theorem, a complex-place evaluation, or a global
  Rankin–Selberg functional equation.

For global integration the remaining interface is transport to a real place
via `Place.Infinity.equivReal`, with the matching Haar normalization;
[the matrix completion module](../GodementJacquet/RealCompletion.lean)
gives the analogous transport for the Godement–Jacquet test.
