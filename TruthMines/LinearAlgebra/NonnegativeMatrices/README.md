# Spectral Theory and Ergodic Convergence of Nonnegative Matrices

This `TruthMines/LinearAlgebra/NonnegativeMatrices` concept package formalizes the Perron–Frobenius
spectral theory and ergodic power convergence of irreducible, primitive, and row-stochastic
nonnegative real matrices directly on top of Mathlib's `Matrix.IsIrreducible` and
`Matrix.IsPrimitive` (`Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`).

## Relationship to Mathlib

Mathlib v4.35.0 defines `Matrix.IsIrreducible` and `Matrix.IsPrimitive` via the positive-entry
quiver of a nonnegative matrix and provides Gelfand's spectral radius formula
(`spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius`), while the Collatz–Wielandt min-max
characterization, positive right and left Perron eigenvectors, geometric and algebraic simplicity
of the Perron root over $\mathbb{R}$ and $\mathbb{C}$, strict spectral monotonicity, rank-$1$
ergodic convergence of primitive matrices, and stationary convergence of primitive finite Markov
chains are formalized here.

## Modules & Main Declarations

| Declaration | Module | Source | Summary |
| :--- | :--- | :--- | :--- |
| `collatzWielandt`, `perronRoot` | `Statement.lean` | Wielandt 1950; Horn–Johnson §8.1, §8.4 | Public vocabulary definitions for the lower Collatz–Wielandt functional $r(x) = \sup\{t \mid tx \le Ax\}$ and Perron root $\rho(A)$. |
| `functional_and_irreducible_positivity_laws`, `irreducible_dominant_eigenvectors_and_uniqueness`, `minmax_and_sub_super_eigenvector_bounds` | `Theorem.lean` | Perron 1907; Frobenius 1912; Wielandt 1950; Horn–Johnson Thms. 8.1.26, 8.4.4 | Exported positivity laws for $(I + A)^{|n|}$, positive right/left/biorthogonal Perron eigenvectors, uniqueness up to positive scaling, sub-/super-eigenvector bounds, and the Collatz–Wielandt min-max theorem. |
| `irreducible_spectral_radius_and_simplicity`, `irreducible_spectral_monotonicity` | `Theorem.lean` | Frobenius 1912; Wielandt 1950; Horn–Johnson Thms. 8.4.4, 8.4.5 | Exported spectral radius bound $\|\mu\| \le \rho(A)$, geometric and algebraic simplicity (`rootMultiplicity = 1` over $\mathbb{R}$ and $\mathbb{C}$), and weak/strict entrywise monotonicity. |
| `primitive_spectral_dominance_and_ergodic_convergence`, `primitive_markov_stationary_convergence` | `Theorem.lean` | Perron 1907; Horn–Johnson Thms. 5.6.12, 8.5.1, §8.7; Seneta Thms. 1.1, 1.2 | Exported strict spectral dominance $\|\mu\| < \rho(A)$ for $\mu \ne \rho(A)$, Gelfand contraction, rank-$1$ ergodic convergence $\rho(A)^{-k} A^k \to v w^\top$, and unique strictly positive stationary distribution with $A^k \to \mathbf{1}\pi^\top$ for primitive row-stochastic matrices. |
| `pow_one_add_pos_of_isIrreducible`, `pos_of_mulVec_le_smul`, `exists_pos_eigenvector_of_isIrreducible`, `exists_pos_left_eigenvector_of_isIrreducible`, `perronRoot_pos_of_isIrreducible`, `perronRoot_transpose`, `collatzWielandt_minmax`, `eq_perronRoot_and_pos_smul_of_nonneg_eigenvector` | `Proof/CollatzWielandt.lean` | Wielandt 1950; Horn–Johnson §8.4 | Internal proof implementations of Wielandt's compactness construction, sub-/super-eigenvector bounds, and Collatz–Wielandt min-max theorem. |
| `norm_le_perronRoot_of_eigenvalue`, `finrank_eigenspace_perronRoot`, `finrank_eigenspace_perronRoot_complex`, `maxGenEigenspace_perronRoot_eq_eigenspace`, `rootMultiplicity_charpoly_perronRoot`, `rootMultiplicity_charpoly_perronRoot_complex`, `perronRoot_lt_of_le_ne` | `Proof/IrreducibleSpectral.lean` | Frobenius 1912; Horn–Johnson Thms. 8.4.4, 8.4.5 | Internal proof implementations of complex spectral bounds, geometric/algebraic simplicity, and strict entrywise monotonicity. |
| `norm_lt_perronRoot_of_isPrimitive`, `tendsto_pow_zero_of_eigenvalues_norm_lt_one`, `exists_normalized_perron_eigenvectors`, `tendsto_inv_perronRoot_pow_smul_pow`, `existsUnique_stationary_of_isIrreducible_rowStochastic`, `tendsto_pow_of_isPrimitive_rowStochastic` | `Proof/PrimitiveConvergence.lean` | Perron 1907; Horn–Johnson Thm. 8.5.1; Seneta Thm. 1.2 | Internal proof implementations of primitive spectral dominance, Gelfand contraction, rank-$1$ ergodic convergence, and Markov stationary convergence. |

## References

- O. Perron, "Zur Theorie der Matrices," *Mathematische Annalen* 64 (1907), 248–263.
- G. Frobenius, "Über Matrizen aus nicht negativen Elementen," *Sitzungsber. Königl. Preuss. Akad. Wiss.* (1912), 456–477.
- H. Wielandt, "Unzerlegbare, nicht negative Matrizen," *Mathematische Zeitschrift* 52 (1950), 642–648.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013), Chapter 8.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (2006), Chapter 1.

## License

MIT License (see file headers `SPDX-License-Identifier: MIT`).
