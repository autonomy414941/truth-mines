# The Simon–Yaffe perimeter upper bound

The classical exponential perimeter upper bound is stated in
[Barry Simon, *The Statistical Mechanics of Lattice Gases*, vol. I
(Princeton, 1993), Section I.2(vi), pp. 27–28](https://api.pageplace.de/preview/DT0400.9781400863433_A23705325/preview-9781400863433_A23705325.pdf#page=40)
and proved for rectangular Wilson loops by
[B. Simon and L. G. Yaffe, Physics Letters B 115 (1982), 145–147,
Eq. (14)](https://doi.org/10.1016/0370-2693(82)90815-2).
For the conditional independent link proof of the perimeter law, see
[S. Chatterjee, *A probabilistic mechanism for quark confinement*,
Lemmas 12.2–12.3](https://arxiv.org/pdf/2006.16229#page=32).

- [`HaarRefresh.lean`](HaarRefresh.lean) proves the Haar-component
  regeneration estimate for a centered function under a finite
  independent product.
- [`ConditionalRefresh.lean`](ConditionalRefresh.lean) factors the **exact**
  native Wilson density conditional on the other links for a set meeting
  each plaquette in at most one distinct underlying link. Every conditional
  single-link density dominates a fraction $\delta_\beta=\exp(-24|\beta|)$
  of Haar. An observable Haar-centered at each of $k$ such links contracts
  by $(1-\delta_\beta)^k$, uniformly over the remaining links and volume.
- [`Perimeter.lean`](Perimeter.lean) proves
  `WilsonPerimeter.wilson_perimeter_upper_bound`. For the fundamental
  representation of every $SU(N)$, $N\ge2$, the modulus of the native
  Wilson expectation of the normalized trace of every edge-simple
  signed free-group word $C$, and in particular every edge-simple closed
  contour, is bounded by
  $$(1-\delta_\beta)^{\lfloor |C|/19\rfloor}.$$
  This is a finite-volume perimeter estimate valid at all finite real
  couplings and all positive rectangular periodic four-dimensional
  lattice periods. The factor 19 counts the closed star of a link.

No interchange of thermodynamic limits, large-$N$ limit, physical mass gap,
or confinement at intermediate coupling is assumed or claimed.
