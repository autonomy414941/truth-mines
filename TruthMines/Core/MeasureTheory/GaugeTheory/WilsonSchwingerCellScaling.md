# Weak Wilson Schwinger limits and translation recovery

The theorem uses the existing `Schwinger.Family` and
`Schwinger.PointwiseScaleConvergence`. There is no parallel Schwartz space,
lattice configuration type, or Wilson measure.

## Main statements

- `exists_schwingerPointwiseScaleLimit_of_seminorm_bounds` extracts one
  cutoff ultrafilter for every order, label tuple and Schwartz test. A
  continuous seminorm can be chosen separately for each order and word.
  For any fixed test it need only dominate the corresponding pairing
  eventually. This version does not impose pointwise moment bounds at
  coincident sites, so it can take a smeared renormalization estimate.
- `schwingerTranslationDefect_tendsto_of_latticeInvariant` gives vanishing
  continuous-translation defects on the original cutoff filter when the
  continuous seminorm bound is uniform over the test on a cutoff tail. The
  exact lattice-displacement symmetry is used at each positive mesh.
- `exists_wilsonCellSchwinger_translationInvariant_limit` supplies both
  inputs for the actual finite Wilson Gibbs law: one common weak limit,
  degree-zero normalization, diagonal spacetime translation invariance,
  and the inherited orderwise L¹ test bound. The cutoff translation
  defect is also available directly, before extraction, as
  `wilsonCellSchwingerFamily_translationDefect_tendsto`.
- `exists_normalizedWilsonCellSchwinger_translationInvariant_limit` discharges
  the moment and covariance hypotheses for the gauge-invariant normalized
  real trace of the (0,1)-plaquette. Its constants are one, without
  a restriction on the finite torus periods or the bare coupling.

The condition `↑u ≤ l` is filter refinement, not necessarily a strict
refinement. It preserves all other cutoff hypotheses expressed along `l`,
for example physical torus lengths tending to infinity. No separability or
countability of the label set is assumed and no subsequence is claimed.

## Mathematical bridge

A continuous seminorm bounds each complex test evaluation in a compact
disk. All disks are used with the same ultrafilter. Addition and complex
linearity pass to the weak limit, and seminorm domination gives continuity
of the limiting functional. This is the Alaoglu–Bourbaki mechanism in the
pointwise tempered dual. Mathlib's norm-ball formulation is not a
normability assumption on the Schwartz space.

The Wilson distribution is the Lebesgue pairing with the genuine Gibbs
joint moment of the cell observables at the componentwise integer floors
of the rescaled arguments. The product of (n>0) absolute values is at most
the mean of their (n)-th powers, so uniform Wilson absolute moments give
the stated L¹ bound. The Wilson probability gives the empty moment.
Integer shifts of the cells are exact; the Gibbs law is invariant because
the same torus permutation preserves both Haar and the Wilson action.
For a real translation `t`, the mesh shift `a * floor(t / a)` converges to `t`.
Continuity of the canonical
Schwartz test translation and a cutoff-uniform test bound make the
moving-test error vanish.

The translation argument is Fernández–Fröhlich–Sokal,
[*Random Walks, Critical Phenomena, and Triviality in Quantum Field Theory*](https://link.springer.com/book/10.1007/978-3-662-02866-7),
[§15.1.2, Proposition 15.1](https://webspace.science.uu.nl/~ferna107/papers/root.pdf#page=394).
The book treats distributional limits of lattice-site sums and starts
from a given convergent sequence. This module uses the same moving-test
argument on cell-interpolated Wilson moments in the full Schwartz space.
Its separate simultaneous extraction is the seminorm form of classical
dual compactness; see Schaefer–Wolff,
[*Topological Vector Spaces*, Duality](https://link.springer.com/book/10.1007/978-1-4612-1468-7).

## Boundary

This proves neither tightness of random distribution-valued laws nor
nontriviality of a continuum gauge theory. The bounded plaquette witness
need not survive nontrivially at physical scaling. A renormalized field
requires its own uniform bounds on the smeared tests, or the stronger
cell moment hypotheses if applicable. Continuous rotations, reflection
positivity of the continuum limit, and a physical mass gap are separate
problems. Axis reflections and hypercubic symmetry alone do not imply
the continuum rotation group.
