# Nagata–Smirnov, Bing, and Smirnov Metrization Theorems

This `TruthMines/Topology/Metrization` foundation package formalizes the classical
general-topology metrization theorems characterizing metrizability via $\sigma$-locally finite
bases, $\sigma$-discrete bases, and local metrizability with paracompactness:

- **Nagata–Smirnov Metrization Theorem** (Nagata 1950; Smirnov 1951): a topological space is
  metrizable if and only if it is regular, $T_1$, and admits a $\sigma$-locally finite basis.
- **Bing Metrization Theorem** (Bing 1951): a topological space is metrizable if and only if
  it is regular, $T_1$, and admits a $\sigma$-discrete basis.
- **Smirnov's Metrization Theorem** (Smirnov 1951): a topological space is metrizable if and
  only if it is paracompact, Hausdorff, and locally metrizable.

## Relationship to Mathlib

Mathlib v4.35.0 (`Mathlib.Topology.Metrizable.Urysohn`) formalizes **Urysohn's metrization
theorem** for second-countable regular $T_0$ spaces, and `Mathlib.Topology.EMetricSpace.Paracompact`
provides Stone's theorem that every pseudometric space is paracompact, but Mathlib does not yet
contain the Nagata–Smirnov, Bing, or Smirnov metrization theorems. This package builds directly on
Mathlib's `TopologicalSpace.MetrizableSpace`, `TopologicalSpace.PseudoMetrizableSpace`,
`TopologicalSpace.IsTopologicalBasis`, `LocallyFinite`, `RegularSpace`, `T1Space`, `T2Space`,
`NormalSpace`, `ParacompactSpace`, and Urysohn's Lemma (`exists_continuous_zero_one_of_isClosed`)
without introducing any orphan global typeclass instances.

## Modules & Main Results

| Declaration | Module | Source | Description |
| :--- | :--- | :--- | :--- |
| `IsDiscreteFamily`, `IsDiscreteFamily.locallyFinite`, `IsDiscreteFamily.on_range` | `Proof/SigmaLocallyFinite` | Bing 1951; Engelking §1.1 | Discrete families of sets and basic closure properties. |
| `HasSigmaLocallyFiniteBasis`, `HasSigmaDiscreteBasis`, `HasSigmaDiscreteBasis.hasSigmaLocallyFiniteBasis` | `Proof/SigmaLocallyFinite` | Nagata 1950; Bing 1951; Munkres §40 | $\sigma$-locally finite and $\sigma$-discrete topological bases. |
| `exists_open_iUnion_closure_subset_of_sigmaLocallyFiniteBasis`, `isFsigma_of_isOpen_of_sigmaLocallyFiniteBasis`, `normalSpace_of_sigmaLocallyFiniteBasis` | `Proof/SigmaLocallyFinite` | Munkres Lemma 40.1; Engelking §4.4 | Every regular space with a $\sigma$-locally finite basis is normal and has every open set $F_\sigma$. |
| `exists_sigmaDiscrete_open_refinement_of_pseudoMetricSpace` | `Proof/SigmaLocallyFinite` | Bing 1951; Engelking Theorem 4.4.1 | Bing's well-ordering $\sigma$-discrete open refinement theorem for pseudometric spaces. |
| `hasSigmaDiscreteBasis_of_pseudoMetrizableSpace`, `hasSigmaDiscreteBasis_of_metrizableSpace`, `hasSigmaLocallyFiniteBasis_of_metrizableSpace` | `Proof/SigmaLocallyFinite` | Bing 1951; Munkres Theorem 40.3 | Every (pseudo)metrizable space admits a $\sigma$-discrete (hence $\sigma$-locally finite) basis. |
| `exists_continuous_pos_iff_mem` | `Proof/WeightedSupremumMetric` | Munkres §40; Engelking §1.5 | In a normal space, every open $F_\sigma$ set is `{x | 0 < f x}` for a continuous `f : X → [0, 1]`. |
| `pseudoMetrizableSpace_of_sigmaLocallyFiniteBasis`, `metrizableSpace_of_sigmaLocallyFiniteBasis` | `Proof/WeightedSupremumMetric` | Nagata 1950; Smirnov 1951; Munkres Theorem 40.3 | Explicit weighted supremum pseudometric/metric construction from Urysohn separating functions. |
| `sigmaLocallyFinite_metrization_iff` | `Proof/WeightedSupremumMetric` | Nagata 1950; Smirnov 1951; Engelking Theorem 4.4.7 | `MetrizableSpace X ↔ RegularSpace X ∧ T1Space X ∧ HasSigmaLocallyFiniteBasis X`. |
| `sigmaDiscrete_metrization_iff` | `Proof/WeightedSupremumMetric` | Bing 1951; Engelking Theorem 4.4.8 | `MetrizableSpace X ↔ RegularSpace X ∧ T1Space X ∧ HasSigmaDiscreteBasis X`. |
| `LocallyMetrizableSpace`, `smirnov_metrization`, `paracompact_locallyMetrizable_iff` | `Proof/WeightedSupremumMetric` | Smirnov 1951; Munkres Theorem 42.1; Engelking Theorem 4.4.19 | `MetrizableSpace X ↔ ParacompactSpace X ∧ T2Space X ∧ LocallyMetrizableSpace X`. |

## References

- J. Nagata, "On a necessary and sufficient condition of metrizability," *Journal of the
  Institute of Polytechnics, Osaka City University* 1 (1950), 93–100.
- Yu. M. Smirnov, "A necessary and sufficient condition for metrizability of a topological space,"
  *Doklady Akademii Nauk SSSR* 77 (1951), 197–200.
- Yu. M. Smirnov, "On metrization of topological spaces," *Uspekhi Matematicheskikh Nauk*
  6 (1951), no. 6(46), 100–111.
- R. H. Bing, "Metrization of topological spaces," *Canadian Journal of Mathematics* 3 (1951),
  175–186.
- J. R. Munkres, *Topology* (2nd ed., Prentice Hall, 2000), §40 (Theorem 40.3) & §42
  (Theorem 42.1).
- R. Engelking, *General Topology* (rev. ed., Heldermann, 1989), §§4.4, 5.4 (Theorems 4.4.1,
  4.4.7, 4.4.8, 4.4.19).
- J. L. Kelley, *General Topology* (Van Nostrand, 1955), Ch. 4.

## License

MIT License (see file headers `SPDX-License-Identifier: MIT`).
