# Scalar conductivity strong unique continuation

This chapter proves the smooth, isotropic scalar case of elliptic strong unique
continuation on open preconnected Euclidean domains by the Garofalo--Lin
frequency method.

**Primary source:** Nicola Garofalo and Fang-Hua Lin, "Monotonicity Properties of
Variational Integrals, A_p Weights and Unique Continuation", *Indiana University
Mathematics Journal* 35(2) (1986), 245--268, Theorem 1.2(i) (proved in §3) and Theorem 2.1 (§2): equations (2.9)–(2.13) define the energies, frequency, and corrected frequency; (2.16)–(2.20) and (2.33) give the height and Dirichlet-energy derivatives.
[Author's article](https://sites.math.washington.edu/~blwilson/Nodal/garafalolin86.pdf).
The proof here is the flat-metric, smooth scalar-weight case of the paper’s
weighted variational frequency theorem, not the full matrix-valued
Lipschitz-coefficient theorem. The paper assumes n≥3; the direct scalar
Euclidean Rellich identity also proves the frequency argument for n=2.
The paper states infinite-order vanishing using an integral condition; here
C∞ flat Taylor jets give uniform all-order Taylor upper bounds. Its surface
height equals r^(n−1) times the unit-sphere height used here. Classical
strong unique continuation was also established by N. Aronszajn, "A unique
continuation theorem for solutions of elliptic partial differential equations
or inequalities of second order", *Journal de Mathématiques Pures et
Appliquées* 36 (1957), 235--249.

## Mathematical scope

For an open preconnected subset U of Euclidean space of dimension at least
two, suppose a and u are smooth on U, a is strictly positive there, and
div(a grad u)=0 pointwise on U. If every Fréchet derivative of u-u(p) vanishes
at p in U, then u(q)=u(p) for every q in U. Thus a nonconstant solution has
a finite nonzero Taylor derivative after centering at every interior point.
Neither global positivity nor global regularity of the extensions is imposed.

For actual sphere height H(r)=integral over the unit sphere of a(rω)u(rω)^2
and actual ball energy D(r)=integral over B_r of a|grad u|^2, Green's
formula gives D(r)=r^(n-1)B(r), where B is the radial flux integral. The
Rellich identity gives the derivative of B; together with the height
derivative, genuine sphere Cauchy--Schwarz, and a compact-ball bound on
|Da|/a, this gives monotonicity of exp(2Cr) r B/H for C≥0. Nonconstancy on
every small ball ensures H>0 by Green's identity and positivity of a.
A power lower bound then contradicts the all-order Taylor upper bound.
A compactly supported smooth extension on a local ball and a relatively
open-and-closed set of flat points establish the full domain theorem.

## Reuse and modules

* ConductivityRellich: includes the compatibility of the classical scalar equation with the existing divergence-form weak operator for globally smooth functions with the required H¹ gradient. Uses the coordinate partial derivative from
  EllipticRegularity/Sobolev, the existing Euclidean divergence in
  BrouwerDegree/PiolaDivergence, Schwarz symmetry and product differentiation.
  The exact pointwise Green and Rellich identities retain all PDE terms.
* [PolarIntegration](../../../MeasureTheory/SphereMeasure/PolarIntegration.lean): native Mathlib Haar surface measure `volume.toSphere`
  and its polar measure-preserving homeomorphism; actual ball and sphere
  integrals and their radial derivatives.
* [BallFlux](../../../MeasureTheory/SphereMeasure/BallFlux.lean): native compact support divergence integration from
  CompactTests and the existing EllipticRegularity/Sobolev concentric ball cutoff, used with a smooth annular transition to
  derive the genuine sphere boundary flux. No independently chosen surface
  functional or assumed Gauss identity.
* ConductivityFrequency and ConductivityEstimates: actual PDE derivation
  of the frequency identities, positivity, Cauchy--Schwarz and coefficient
  errors.
* FrequencyODE: one-variable differential inequalities and power bounds
  used in the preceding analysis.
* StrongUniqueContinuation: uniform radial flatness by existing FlatTaylor
  estimates and Mathlib iterated Fréchet derivatives, native smooth bump
  functions for localization, and the domain continuation conclusion.

The full statement uses Euclidean space and the established coordinate
partial derivative directly, with ordinary `ContDiffOn`, `iteratedFDeriv`,
positivity, and preconnectedness. Mathlib's existing compactly supported
divergence, differentiability and polar integration do not themselves
supply this conductivity SUCP theorem. The existing problem-specific three-dimensional polar disintegration and closed-ball divergence theorem in VacuumShrinkingEndContinuation/CommutedEnergy (also used in VacuumCumulativeContinuation/Radial) are related: this independent theorem handles arbitrary positive finite dimensions for globally smooth fields; it does not claim the more local C¹ version or modify those results.
The existing Core Sobolev,
Caccioppoli and interior H² regularity theories concern regularity and
energy estimates, not unique continuation. The maximum principle and
Hopf lemma do not imply interior finite vanishing order.

## Main declarations

* `conductivity_strong_unique_continuation`
* `conductivity_finite_order`
* `conductivity_frequency_monotone`
* `conductivity_height_power_lower`

All are in namespace
`TruthMines.Core.Analysis.EllipticRegularity.Frequency`.

Released under the MIT License.
