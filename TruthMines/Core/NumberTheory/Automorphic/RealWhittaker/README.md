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
Bessel identity. The diagonal API `giventalWhittaker_diagonal` is intended
for the archimedean Rankin–Selberg Mellin integral; the present theorem's
strip upper bound does not itself prove decay or evaluate that integral.
`realGenericCharacter_root` identifies the character on each simple root.

This is the real class-one case of the Gaussian recurrence in
[Ishii–Miyazaki, §3.1 and Theorem A.1](https://arxiv.org/html/2006.04095v1#A1),
with the spectral order reversed and the normalization of
[Ishii–Stade, §1](https://arxiv.org/abs/1102.2457). See also
[Gerasimov–Lebedev–Oblezin, on the Givental representation](https://arxiv.org/abs/1101.4567).
The scope is spherical Whittaker functions at the real place only, not a
general archimedean Kirillov model or a completed global L-function.
