# Weyl integration on the special unitary group

Classical compact Lie group integration for every **positive** rank \(N\), on
the existing \(\mathrm{SU}(N)\) group and its normalized Haar probability.

## Main declarations

- `WeylIntegration.weyl_class_integration` (namespace
  `TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration`): if
  \(f:\mathrm{SU}(N)\to\mathbb C\) is continuous and central in the existing
  `CompactHarmonic.IsCentral` sense, then
  \[
     \int_{\mathrm{SU}(N)}f(g)\,dg
       =\frac1{N!}\int_T |\Delta(z)|^2 f(\operatorname{diag}z)\,dz.
  \]
  Here \(T\) is the actual diagonal subgroup, \(\prod_i z_i=1\),
  \(|z_i|=1\), and \(\Delta(z)=\det(z_i^j)\) is the Vandermonde determinant.
  Both measures are probabilities; repeated eigenvalues and rank one
  are included.
- `OrbitalIntegration.weyl_integration`: for arbitrary continuous
  complex-valued \(f\), with no centrality assumption, the same formula
  holds with \(f(\operatorname{diag}z)\) replaced by
  \(\int_{\mathrm{SU}(N)} f(v\operatorname{diag}zv^{-1})\,dv\).

The declaration names are unqualified by filenames in Lean, e.g.
`SUNWeylIntegration.weyl_integration`.

Reference: Daniel Bump, *Lie Groups*, second edition, Springer GTM 225,
Chapter 17, “The Weyl Integration Formula”, pp. 123–128,
[DOI: 10.1007/978-1-4614-8024-2_17](https://doi.org/10.1007/978-1-4614-8024-2_17).
This is the ordinary SU(N) specialization of the classical Weyl formula,
not an assertion for arbitrary compact groups or a new research result.

## Construction and proof

1. `Torus`, `TorusFlow`: the closed subgroup of diagonal elements of the
   native special unitary group; subgroup Haar, coordinates, and centered
   one-parameter motions. The regular set is dense. Unitary spectral
   diagonalization and a scalar phase give actual SU(N) conjugators.
2. `FlowCalculus`, `TraceCasimir`, `TraceWords`, `TraceSpan`: continuous
   derivatives along actual group motions using the existing Hermitian
   frame, and exact first/second contractions on signed power traces.
   The Casimir preserves the finite total-absolute-degree trace
   polynomial filtration, and its Haar average vanishes.
3. `Monomial`, `Weight`, `PairSums`, `TorusCasimir`, `RadialWeight`,
   `RadialTrace`, `RadialWords`: normalization \(\int_T|\Delta|^2=N!\)
   by torus character orthogonality, and the global weighted radial
   divergence identity. The calculation on distinct eigenvalues extends
   by continuity, without discarding the collision locus as a hypothesis.
4. `Kernel`, `TraceIntegration`: weighted integration by parts forces
   the Casimir kernel to consist of constants. Finite-dimensional
   rank-nullity then identifies the two normalized integrals on every
   bounded-degree trace space.
5. `Conjugacy`, `WeylIntegration`, `OrbitalIntegration`: polynomial
   interpolation recovers all eigenvalue multiplicities from the power
   traces; the resulting matching is a genuine special-unitary
   conjugacy. Apply Stone–Weierstrass to the compact image of the trace
   coordinates and Fubini to the continuous orbital average.

Reuses the existing Haar measures, centered frame/exponential, scalar
phase reduction, Mathlib Vandermonde and Stone–Weierstrass theorems,
and the existing compact-group centrality definition. The general
unitary spectral theorem and permutation unitary are shared with the
existing C*-algebra K-theory consumer rather than duplicated there.
The specialized real SU(2) half-trace quadrature remains unchanged.

No continuum limit, mass gap, weak-coupling expansion, or external
novelty is claimed.

## Full unitary group

[Unitary.lean](Unitary.lean) extends this formula to the actual full U(N)
group in the namespace `UnitaryWeylIntegration`. In
`full_weyl_class_integration`, the determinant-one condition is removed by
the genuine scalar-times-SU Haar product; the target torus carries product
rank-one Haar probability and the same squared Vandermonde. The
`matching_spectrum` and `exists_spectral_test` declarations compare
actual unitary diagonalizations and descend every continuous symmetric
eigenvalue statistic. The full [Dyson CUE law and correlations](../CircularUnitaryEnsemble/README.md)
use this formula directly.
