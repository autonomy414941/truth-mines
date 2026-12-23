# A contractible Wilson rectangle versus two static charges

Tomboulis and Yaffe, [*Finite temperature SU(2) lattice gauge theory*](https://doi.org/10.1007/BF01206134),
Commun. Math. Phys. 100 (1985), [p. 331, Appendix I.B](https://scispace.com/pdf/finite-temperature-su-2-lattice-gauge-theory-530spmhqyk.pdf#page=19),
(A1.6)–(A1.7). A **single** rectangle carries the normalized trace of a
closed, contractible Wilson path. The right side is instead the expectation
of a **product** of two normalized, once-winding Polyakov traces.

* At half the winding-axis period `L_t=2H`, the paper's (A1.6) reads
  `W(H,J) ≤ 2 sqrt(G(J))`. The squared version is valid for every real
  coupling, including the zero case.
* For every nonnegative coupling and every temporal size `0 ≤ I ≤ H`,
  (A1.7) gives `|W(I,J)|^(2H) ≤ (4G(J))^I`; no divisibility condition
  between `I` and `H` is needed. The transverse leg may have any length.
* If the separation axis also has even period `2M`, and `J ≤ M`, the
  static-charge electric-sector theorem in [CenterFlux](../CenterFlux/README.md)
  gives the finite-volume consequence
  `|W(I,J)|^((2H)(2M)) ≤ 4^(I·2M) (4F)^(I·J)`, using the same physical
  `F = (1−Zminus/Z)/2`. This is not the different sharp-prefactor
  single-loop bound of Kanazawa, and gives no bound for `F` by itself.

[ReflectionTensor](ReflectionTensor.lean) matches the four colour indices
in the two half-lattice families. [HalfLines](HalfLines.lean) proves
that the reflected temporal legs glue to the two genuine winding paths,
and the spatial boundary paths are fixed. [BoundarySchwarz](BoundarySchwarz.lean)
uses the actual site-reflection Cauchy–Schwarz on the Wilson measure; no
factorization of the Gibbs law or commutativity of the two holonomies is
assumed. [HalfComparison](HalfComparison.lean) and [AllLengths](AllLengths.lean)
pass from the half-period comparison to every shorter temporal side using
the established log-convexity of rectangular loops. [ElectricRectangles](ElectricRectangles.lean)
transports to arbitrary distinct coordinate axes and combines the two
previously separate observable bounds.
