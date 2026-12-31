# Perron–Frobenius Theory for Irreducible and Primitive Nonnegative Matrices

This package formalizes the classical Perron–Frobenius spectral theory for
irreducible and primitive nonnegative real matrices, including Wielandt's
variational compactness proof, the Collatz–Wielandt min-max characterization,
existence and uniqueness (up to positive scaling) of strictly positive right and left Perron
eigenvectors, spectral radius bounds, geometric and algebraic simplicity of the
Perron root, strict monotonicity, strict spectral dominance for primitive
matrices, rank-$1$ ergodic convergence $\rho^{-k} A^k \to v w^\top$, and
convergence of primitive finite Markov chains to their unique strictly positive
stationary distribution.

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib's definitions and spectral machinery
without duplicating them:

- **`Matrix.IsIrreducible`, `Matrix.IsPrimitive`, `Matrix.IsIrreducible.transpose`,
  `Matrix.IsPrimitive.isIrreducible`, and `Matrix.pow_apply_nonneg`**
  (`Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`): directly reused as the
  canonical definitions of irreducibility and primitivity (zero duplicate matrix
  definitions).
- **`LinearMap.finrank_maxGenEigenspace_eq`**
  (`Mathlib.LinearAlgebra.Eigenspace.Zero`) and **`Matrix.charpoly_toLin'`**
  (`Mathlib.LinearAlgebra.Charpoly.ToMatrix`): directly reused to derive
  algebraic simplicity `A.charpoly.rootMultiplicity (perronRoot A) = 1` from
  generalized-eigenspace collapse via biorthogonality $w^\top v > 0$.
- **Gelfand's spectral radius formula
  `spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius` and
  `spectrum.spectralRadius_lt_of_forall_lt`**
  (`Mathlib.Analysis.Normed.Algebra.GelfandFormula`): directly reused on
  `ContinuousLinearMap`s on `n → ℂ` to prove power convergence $M^k \to 0$ when
  all complex eigenvalues of $M$ lie strictly inside the unit disk.
- **`Matrix.vecMulVec`** (`Mathlib.Data.Matrix.Mul`): directly reused for the
  rank-$1$ spectral projection $P = v w^\top$.

Mathlib v4.35.0 contains only the quiver-based definitions of irreducibility
and primitivity (`Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.lean`) and no
Perron–Frobenius spectral or convergence theorems. Previously,
`TruthMines/Core/LinearAlgebra/` contained no Perron–Frobenius or nonnegative
matrix spectral theory.

## Modules

| Module | Contents |
|---|---|
| `CollatzWielandt.lean` | Strict positivity of $(I + A)^{|n|}$ for irreducible $A$, automatic strict positivity of nonzero nonnegative sub-eigenvectors, the Collatz–Wielandt functional `collatzWielandt` and Perron root `perronRoot`, Wielandt's compactness existence proof for strictly positive right and left Perron eigenvectors, transpose invariance, weak and strict sub/super-eigenvector bounds, the Collatz–Wielandt min-max theorem, and uniqueness of nonnegative eigenvectors up to positive scaling. |
| `IrreducibleSpectral.lean` | Perron–Frobenius spectral theory for irreducible matrices: complex spectral radius bound $|\mu| \le \rho(A)$, boundary-modulus eigenvector characterization, geometric multiplicity $1$ over $\mathbb{R}$ and $\mathbb{C}$, generalized-eigenspace collapse and algebraic multiplicity $1$ (`rootMultiplicity = 1` and nonzero characteristic polynomial derivative over $\mathbb{R}$ and $\mathbb{C}$), and weak/strict monotonicity under entrywise inequalities $0 \le B \le A$, $B \ne A$. |
| `PrimitiveConvergence.lean` | Perron–Frobenius theory for primitive matrices: strict spectral dominance ($|\mu| < \rho(A)$ for all eigenvalues $\mu \ne \rho(A)$) for primitive and strictly positive matrices, general spectral-radius contraction ($M^k \to 0$ when all complex eigenvalues have norm $< 1$ via Gelfand's formula), normalized biorthogonal Perron eigenvectors and rank-$1$ ergodic convergence $\rho(A)^{-k} A^k \to v w^\top$, and existence/uniqueness/positivity of the stationary distribution with ergodic convergence $A^k \to \mathbf{1}\pi^\top$ for primitive row-stochastic matrices. |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `pow_one_add_pos_of_isIrreducible` | `CollatzWielandt` | Horn–Johnson Lem. 8.4.1; Seneta Lem. 1.1 | For irreducible $A$, every entry of $(I + A)^{|n|}$ is strictly positive (using exponent $|n|$; sharp threshold is $|n|-1$). |
| `pos_of_mulVec_le_smul` | `CollatzWielandt` | Horn–Johnson §8.4; Seneta Thm. 1.5 | Every nonzero nonnegative sub-eigenvector $Ax \le \mu x$ of irreducible $A$ is strictly positive. |
| `collatzWielandt`, `perronRoot` | `CollatzWielandt` | Horn–Johnson §8.1, §8.4; Seneta §1.5 | Collatz–Wielandt functional $r(x) = \sup\{t \mid tx \le Ax\}$ and Perron root $\rho(A) = \sup_{x \ge 0,\, x \ne 0} r(x)$. |
| `exists_pos_eigenvector_of_isIrreducible`, `exists_pos_left_eigenvector_of_isIrreducible` | `CollatzWielandt` | Horn–Johnson Thm. 8.4.4; Seneta Thm. 1.5 | Existence of strictly positive right and left eigenvectors for $\rho(A) > 0$. |
| `perronRoot_pos_of_isIrreducible`, `perronRoot_transpose` | `CollatzWielandt` | Horn–Johnson Thm. 8.4.4 | Positivity $\rho(A) > 0$ and transpose invariance $\rho(A^\top) = \rho(A)$. |
| `perronRoot_le_of_mulVec_le_smul`, `perronRoot_lt_of_mulVec_le_smul_ne`, `le_perronRoot_of_smul_le_mulVec`, `lt_perronRoot_of_smul_le_mulVec_ne` | `CollatzWielandt` | Horn–Johnson Cor. 8.1.29, Thm. 8.4.4 | Weak and strict sub- and super-eigenvector bounds for $\rho(A)$. |
| `collatzWielandt_bounds`, `collatzWielandt_minmax` | `CollatzWielandt` | Horn–Johnson Thm. 8.1.26, §8.4; Seneta §1.5 | Collatz–Wielandt min-max characterization $\max_{x>0}\min_i (Ax)_i/x_i = \rho(A) = \min_{x>0}\max_i (Ax)_i/x_i$. |
| `eq_smul_of_mulVec_eq_perronRoot`, `eq_perronRoot_and_pos_smul_of_nonneg_eigenvector` | `CollatzWielandt` | Horn–Johnson Thm. 8.4.4; Seneta Thm. 1.5 | Uniqueness of nonnegative eigenvectors up to positive scaling, with automatic strict positivity. |
| `norm_le_perronRoot_of_eigenvalue`, `norm_le_perronRoot_of_mem_spectrum` | `IrreducibleSpectral` | Horn–Johnson Thm. 8.4.4 | Spectral radius bound $\|\mu\| \le \rho(A)$ for every complex eigenvalue $\mu$ of $A$. |
| `eigenspace_perronRoot_eq_span`, `finrank_eigenspace_perronRoot`, `finrank_eigenspace_perronRoot_complex` | `IrreducibleSpectral` | Horn–Johnson Thm. 8.4.4 | Geometric multiplicity $1$ of $\rho(A)$ over both $\mathbb{R}$ and $\mathbb{C}$. |
| `maxGenEigenspace_perronRoot_eq_eigenspace`, `rootMultiplicity_charpoly_perronRoot`, `eval_derivative_charpoly_perronRoot_ne_zero`, `rootMultiplicity_charpoly_perronRoot_complex` | `IrreducibleSpectral` | Horn–Johnson Thm. 8.4.4; Seneta Thm. 1.5 | Algebraic simplicity of $\rho(A)$ as a root of the real and complex characteristic polynomials. |
| `perronRoot_le_of_le`, `norm_lt_perronRoot_of_le_ne`, `norm_lt_perronRoot_of_mem_spectrum_of_le_ne`, `perronRoot_lt_of_le_ne` | `IrreducibleSpectral` | Horn–Johnson Cor. 8.1.20, Thm. 8.4.5 | Weak and strict monotonicity under $0 \le B \le A$, $B \ne A$. |
| `norm_lt_perronRoot_of_isPrimitive`, `norm_lt_perronRoot_of_mem_spectrum_of_isPrimitive`, `norm_lt_perronRoot_of_pos_entries` | `PrimitiveConvergence` | Horn–Johnson Thms. 8.2.11, 8.5.1; Seneta Thm. 1.1 | Strict spectral dominance $\|\mu\| < \rho(A)$ for every complex eigenvalue $\mu \ne \rho(A)$ of a primitive or positive matrix. |
| `tendsto_pow_zero_of_eigenvalues_norm_lt_one` | `PrimitiveConvergence` | Horn–Johnson Thm. 5.6.12 | Every real matrix whose complex eigenvalues all have modulus $< 1$ satisfies $M^k \to 0$. |
| `exists_normalized_perron_eigenvectors`, `tendsto_inv_perronRoot_pow_smul_pow`, `tendsto_inv_perronRoot_pow_mul_pow_apply` | `PrimitiveConvergence` | Horn–Johnson Thm. 8.5.1; Seneta Thm. 1.2 | Rank-$1$ ergodic convergence $\rho(A)^{-k} A^k \to v w^\top$ for normalized biorthogonal Perron eigenvectors $w^\top v = 1$. |
| `perronRoot_eq_one_of_rowStochastic`, `existsUnique_stationary_of_isIrreducible_rowStochastic`, `tendsto_pow_of_isPrimitive_rowStochastic` | `PrimitiveConvergence` | Horn–Johnson §8.7; Seneta Thm. 1.2, Ch. 4 | Unique stationary probability distribution $\pi$ (among all nonnegative distributions $\pi \ge 0$), automatic strict positivity $\pi > 0$, and ergodic convergence $A^k \to \mathbf{1}\pi^\top$ for primitive row-stochastic matrices. |

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University
  Press (2013), Chapter 8 (Theorems 8.2.11, 8.4.4, 8.5.1).
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer
  (2006), Chapter 1 (Theorems 1.1, 1.2, 1.5).
