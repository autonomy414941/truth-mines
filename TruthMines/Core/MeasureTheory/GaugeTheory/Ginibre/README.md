# Ginibre domination for center vortices

Import `TruthMines.Core.MeasureTheory.GaugeTheory.Ginibre.WilsonWords`.
The package proves both vortex and Wilson-loop comparison.

The classical two-replica comparison gives a nonperturbative upper bound
on the vortex free-energy cost for the actual periodic four-dimensional
SU(2) lattice gauge theory. With the fundamental coupling `βF` and the
adjoint coupling `βA`, its cost is bounded by the cost in the ferromagnetic
Z2 lattice gauge theory at coupling `|βF|`, for every real pair
`(βF, βA)`. Each side uses the same positively oriented link index and
the actual mod-two incidence of a plaquette, including repeated boundary
occurrences. No independence of SU(2) plaquette holonomies is assumed.

* `Ginibre.partition_ginibre`: comparison of partition ratios for
  arbitrary finite sign-valued group-character interactions and arbitrary
  inhomogeneous couplings `|J_p| ≤ K_p`.
* `CenterFlux.weightedVortex_ginibre`: lift to the actual Wilson Haar
  integral with any positive continuous center-invariant extra density.
* `CenterFlux.fundamentalAdjointVortex_ginibre`: the standard physical
  fundamental-adjoint action, with the adjoint part given by the existing
  spin-one SU(2) character and its dimension-three normalization.
* `CenterFlux.centerVortex_ginibre_domination` and
  `CenterFlux.electricFlux_ginibre`: direct specializations to the
  existing [vortex package](../Vortex/README.md), for downstream use
  with the single-Wilson-rectangle comparison. A zero normal axis is
  allowed and gives the trivial twist.
* `Ginibre.numerator_ginibre`: absolute correlation domination of an
  arbitrary further sign character, using the same finite comparison.
* `CenterFlux.wilsonWord_ginibre` and
  `CenterFlux.fundamentalAdjointWord_ginibre`: the normalized trace of
  any actual oriented link word, including every Wilson contour, has
  expectation bounded in absolute value by the expectation of the
  same word in the Z2 gauge model. These directly formalize the
  classical Wilson-loop comparison.
  `CenterFlux.rectangleMean_ginibre` directly bridges the established
  rectangular contour and its normalization; the same free-group word
  is evaluated in both theories. The representation and divisor
  of the adjoint term are obtained from the adopted
  `spinDualEquiv_character` and `spinDualEquiv_dimension`.

## Proof mechanism

Expand a ferromagnetic character factor into a positive constant and a
nonnegative multiple of the indicator of a character equation. Each
simultaneously prescribed sign fiber of the finite group is either empty
or a translate of the corresponding kernel. Reversing a set of
ferromagnetic signs thus cannot increase the partition function.
For mixed couplings, substitute the product of two group variables for
one replica. At a fixed relative variable, the two inner sums have the
same nonnegative coupling magnitudes, differing only by the prescribed
twist. Comparing these sums and summing over the relative variable gives
the claimed cross-product inequality.

In the SU(2) model average over all central sign changes of the links.
This is an exact product-Haar change of variables. For each continuous
gauge configuration, the resulting Z2 plaquette coupling is
`βF * Re Tr(U_p)/2`, bounded in magnitude by `|βF|`. Apply the finite
comparison pointwise, multiply by the nonnegative center-invariant
density, and integrate. The common Wilson scalar normalization cancels.
The adjoint spin-one character is invariant under the central sign, so
this includes every real adjoint coupling; the center-invariant density
is not itself twisted, as required by the standard adjoint term.

For the Wilson-loop inequality, adjoin the loop sign as an extra
interaction of strength one, and apply the same two-replica comparison
after reversing only this interaction. The exact split of its Boltzmann
factor into its even and odd parts gives both signs of the correlation
comparison algebraically, without differentiation. The actual SU(2)
link word transforms under center flips by the corresponding Z2 sign;
its real normalized trace is bounded by one. The previous finite/Haar
comparison then bounds its weighted expectation.

## Sources and limitations

* J. Ginibre, [*General formulation of Griffiths' inequalities*](https://doi.org/10.1007/BF01646537),
  Comm. Math. Phys. **16** (1970), 310–328: the classical doubled-variable
  correlation-inequality method.
* G. Mack and V. B. Petkova, [*Comparison of lattice gauge theories with
  gauge groups Z2 and SU(2)*](https://doi.org/10.1016/0003-4916(79)90346-4),
  Ann. Phys. **123** (1979), 442–467: classical comparison with a Z2
  restriction in their modified SU(2) model. For the extension to the
  standard model see G. Mack, [DESY 80-003 (1980), Sec. 5,
  Eqs. (5.1)–(5.8)](https://www-library.desy.de/preparch/desy/scan/1980/desy80-003.kek.pdf).
  The disorder-parameter comparison for standard SU(2) is also
  attributed there to Korthals Altes; see
  [*Inequalities for order and disorder parameters in SU(N) gauge theories*](https://doi.org/10.1016/0550-3213(80)90479-4).
* L. Eriksson, [*Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds,
  Four-Line Ginibre Vortex Domination, and Constructive Electric-Flux Area
  Laws in d-Dimensional SU(N) Lattice Yang-Mills Theory*](https://airr.science/papers/ARR-2026-50TWRE67AJ9H78SM/versions/v1/),
  Theorem 4.1(1), Eq. (11), p. 7 (version DOI 10.5281/zenodo.24653410):
  the explicit vortex comparison for all dimensions and real couplings.
  Here we specialize to the repository's actual four-dimensional lattice.
  Remark 6.1 restricts its companion formal artifact to arithmetic certificates,
  not the Haar comparison. The present proof checks the latter.
* Finite-graph Ising GKS inequalities (including inhomogeneous ferromagnetic
  pair interactions) are independently formalized by
  [ATLAS](https://github.com/facebookresearch/atlas-lean). We use the
  multi-plaquette signed coupling comparison needed by the gauge theory,
  rather than re-proving the graph ferromagnet's correlation statements.

The theorem is an all-coupling comparison, **not** an all-coupling confinement
result: the Z2 comparison itself need not give an area law in its
weak-coupling phase. We claim no continuum construction, physical mass gap,
or new result in the mathematical literature.
