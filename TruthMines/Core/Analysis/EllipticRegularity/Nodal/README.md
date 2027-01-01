# Finite-order conductivity germs and harmonic nodal rays

This chapter proves the classical finite-order local expansion and angular
models for the actual scalar conductivity equation

\[
\operatorname{div}(a\nabla u)=0,
\qquad a>0,
\]

on an open preconnected subset of Euclidean space. Both the coefficient and
solution are smooth on the domain. At a critical point \(p\) of a nonconstant
solution, the first nonzero centered Taylor polynomial has order \(k\ge2\).
Writing \(v=u-u(p)\), the polynomial is represented by the native Taylor term

\[
H_k(w)=\frac{1}{k!}D^k v(p)[w,\ldots,w].
\]

It is genuinely nonzero, homogeneous of degree \(k\), and Euclidean harmonic.
There is a uniform spherical Taylor remainder
\(\lvert v(p+rw)-r^kH_k(w)\rvert\le C r^{k+1}\) for unit \(w\) and small
nonnegative \(r\).

The principal declarations are `conductivity_critical_leading_harmonic`
(Han, Lemmas 1.1–1.2, smooth isotropic case), `planar_harmonic_profile`
(Axler–Bourdon–Ramey, Chapter 5), and `axial_harmonic_profile` together with
`axial_harmonic_nodal_rays` (the zonal identification direction of
Axler–Bourdon–Ramey Theorem 5.37 and DLMF 18.2(vi)).

In dimension two the angular restriction of \(H_k\) is a nonzero linear
combination of \(\cos(k\theta)\) and \(\sin(k\theta)\). For a genuinely
axisymmetric germ in dimension three the restriction to the meridian measured
from the axis is a nonzero multiple of the degree-\(k\) Legendre polynomial,
with exactly \(k\) simple zeros on the open meridian. The chapter
derives four strict cyclically alternating signed rays, in both settings,
for the **actual centered solution**, not just the leading polynomial. The
radius is common to all four rays and the estimate applies for every strictly
positive radius up to that bound. These profile identifications concern a
given harmonic; no converse construction of every profile is claimed. The
axial germ is invariant about the line through p parallel to the third axis,
with no symmetry assumption on a. The axial sector-sign radius can depend on
the zero and angular offset. The meridian-plane convention for the final
four-ray conclusion is \((\cos\theta,0,\sin\theta)\).

## Source and scope

* Qing Han, [*The Structure and Measure of Singular Sets of Solutions to
  Elliptic Equations*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1405-7.pdf),
  RIMS Kôkyûroku 1405, pp. 100–116, Lemmas 1.1 (p. 101) and 1.2 (p. 102). These give
  the leading polynomial with constant principal-part equation and a higher
  order remainder, with stronger coefficient-dependent and differentiated bounds
  outside the present scope. Here the smooth scalar conductivity case is proved
  directly with the native Taylor jet; the general Lipschitz matrix-coefficient
  estimates of the reference are not claimed.
* S. Axler, P. Bourdon and W. Ramey, [*Harmonic Function Theory*, 2nd ed.](https://axler.net/HFT.pdf),
  Springer GTM 137, Chapter 5, p. 94 following Theorem 5.25 (the
  two-dimensional plane angular representation), and Theorem 5.37 p. 103
  (identification of zonal profiles; here only the dimension-three
  identification direction is proved).
* [NIST DLMF 14.2.1](https://dlmf.nist.gov/14.2.E1) (Legendre ODE),
  [14.30(i)](https://dlmf.nist.gov/14.30.i) (spherical harmonics),
  [18.5(ii), eq. 18.5.5 and Table 18.5.1](https://dlmf.nist.gov/18.5.ii)
  (Rodrigues formulas), and [18.2(vi)](https://dlmf.nist.gov/18.2.vi)
  (simple interior zeros). The proof uses the exact Mathlib shifted
  polynomial \(P_k(1-2x)\), repeated Rolle's theorem, and degree bounds;
  it does not assume a root certificate.

The finite order comes from the already proved smooth scalar
[frequency theorem](../Frequency/README.md). The result is local Taylor
and signed-ray geometry, not a theorem about global nodal topology, isolation
of critical points in higher dimensions, or the global geometry of a
specific Einstein solution.

## Lean declarations

Except for the shared shifted Legendre module, the declarations below are
in `TruthMines.Core.Analysis.EllipticRegularity.Nodal`.

| File | Main declarations and mathematical content |
|---|---|
| [LeadingTaylor.lean](LeadingTaylor.lean) | `homogeneousTaylorTerm`, `homogeneousTaylorTerm_directional`, `homogeneousTaylorTerm_top_jet`, `homogeneousTaylorTerm_nonzero`, `homogeneousTaylorTerm_polynomial`: actual symmetric smooth jets, derivative lowering, top and lower native jets, and a genuine homogeneous `MvPolynomial` realization. |
| [ConductivityTaylor.lean](ConductivityTaylor.lean) | `conductivity_homogeneousTaylorTerm_harmonic`: differentiated true conductivity equation; all coefficient derivative terms vanish using the lower jets, leaving the Euclidean Laplacian of the leading term. |
| [FiniteOrder.lean](FiniteOrder.lean) | `conductivity_critical_leading_harmonic`, `homogeneousTaylorTerm_uniform_remainder`, `homogeneousTaylorTerm_strict_sign`: finite order and nonzero polynomial, locally uniform spherical remainder and strict angular margin transfer to the original function. |
| [AngularCalculus.lean](AngularCalculus.lean) | `planar_harmonic_angular_equation`, `axial_harmonic_angular_equation`: actual Hessian trace and Euler differentiation on plane and meridional circles; the axial derivative from the genuine rotational invariance. |
| [PlanarModel.lean](PlanarModel.lean) | `planar_harmonic_profile`, `planar_harmonic_alternating_rays`: the sine/cosine representation and exact alternating rays of any positive degree. |
| [ShiftedLegendre.lean](../../../Algebra/Polynomial/ShiftedLegendre.lean) | `shiftedLegendre_equation`, `shiftedLegendre_simple_roots`: the shared `TruthMines.Core.Algebra.Polynomial.ShiftedLegendre` real-coefficient realization of Mathlib's integer shifted Legendre polynomial, its exact ODE, and its entire multiset of distinct interior roots. |
| [AxialODE.lean](AxialODE.lean) | `smooth_meridional_legendre`: the ODE identification on the open meridian by smooth-pole weighted Wronskian plus ordinary ODE uniqueness, extended to the poles by continuity. |
| [AxialModel.lean](AxialModel.lean) | `axialRotation_eq_linear`, `homogeneousTaylorTerm_axial_invariant`, `axial_harmonic_profile`, `axial_harmonic_nodal_rays`: native Givens action, transfer of germ invariance to Taylor jets, nonzero Legendre profile, each simple root's strict two-sided sign change. |
| [SectorSigns.lean](SectorSigns.lean) | `conductivity_critical_planar_sector_signs`, `conductivity_critical_axial_sector_signs`: the exact angular models and actual short-radius signs of the centered conductivity solution (axial radius depends on the zero and angular offset). |
| [FourRays.lean](FourRays.lean) | `conductivity_critical_planar_four_rays`, `conductivity_critical_axial_four_rays`: four strict cyclically ordered common-radius rays. The axial proof uses two consecutive zeros and reflects the middle ray under the genuine rotation about the axis. |

## Reuse and delta

* The existing native `conductivityDiv`, `conductivity_finite_order`,
  `partialDeriv`, `stdBasis`, and sphere types are used directly. The
  existing frequency file's local smooth extension is exposed and the radial
  Taylor estimate generalized to finite vanishing jets; the old estimate
  retains its original type. No PDE or previously adopted statement is weakened.
* Smooth higher-order symmetry comes from the existing general coordinate
  word-jet theorem `Coordinate.iterPartialAlong_perm`; Mathlib's
  `ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal` then recovers the
  full top jet. This avoids assuming analyticity. The actual
  `Laplacian.laplacian`, `bilinearIteratedFDerivTwo`, and
  `Polynomial.shiftedLegendre` are reused. The established
  `PlaneRotations.planeRotation` acts through Mathlib's native
  `Matrix.toEuclideanCLM`; an equality identifies the explicit coordinate
  formula with that action.
* Mathlib supplies shifted Legendre coefficients, Rodrigues' formula and
  degree, but not the real interior-root theorem or the above connection
  to scalar conductivity germs. `Core/Probability/JacobiOrthogonality.lean`
  uses monic real shifted Jacobi polynomials for beta-weight orthogonality;
  its weight-one case is proportional to the shifted Legendre polynomial.
  The unshifted Bonnet-recurrence polynomial in
  `Results/BlackHoleUniqueness/LegendrePoly.lean` already has its own ODE.
  Neither proves the native shifted-polynomial root theorem. This chapter
  extends Mathlib's canonical polynomial directly rather than importing a
  probability construction or a Result, and keeps the shared ODE and root
  theorems in the algebra polynomial subtree. Core's `HarmonicTensors` has
  finite low-order spherical feature maps, not the all-degree actual nodal models. The
  planar critical-jet arguments in the adopted VacuumBlackLens result are
  specialized to Plane at the origin for the harmonic-conjugate system, with
  a public `taylorTerm` and private scaling, derivative-lowering and remainder
  proofs. The present Euclidean arbitrary-dimension, arbitrary-basepoint
  smooth jets generalize this material. This chapter does not import any
  Result, migrate that proof or claim the global topological conclusions of it. The public types use
  genuine Euclidean coordinates and derivatives throughout.
