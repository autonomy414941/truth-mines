# Smooth Division, Émile Borel's Theorem, and Whitney's Smooth Even-Function Theorem

This package (`TruthMines.Core.Analysis.SmoothDivision`) formalizes three classical pillars of smooth real analysis: Hadamard's smooth division lemmas, Émile Borel's theorem on prescribed Taylor jets with its half-line smooth extension theorem, and Hassler Whitney's smooth even-function theorem (with its odd-function corollary).

All parameter-dependent interval integral smoothness arguments directly reuse `TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim` from [`ParametricIntervalIntegral.lean`](../ParametricIntervalIntegral.lean).

## Modules and Main Theorems

| Module | Key Declarations | Statement Summary |
| --- | --- | --- |
| [`Hadamard.lean`](Hadamard.lean) | `hadamardQuotient`, `contDiff_hadamardQuotient`, `hadamardQuotient_spec`, `existsUnique_contDiff_eq_sub_mul` | 1D smooth Hadamard division: every `C^∞` function `f : ℝ → ℝ` with `f a = 0` factors uniquely as `f x = (x - a) * g x` with `g` smooth, given by `g x = ∫ t in (0 : ℝ)..1, deriv f (a + t * (x - a))`. |
| [`Hadamard.lean`](Hadamard.lean) | `exists_contDiff_eq_sub_pow_mul`, `existsUnique_contDiff_eq_sub_pow_mul` | Iterated vanishing-order Hadamard division: if `iteratedDeriv k f a = 0` for all `k < m`, then `f x = (x - a) ^ m * g x` for a unique `C^∞` function `g`. |
| [`Hadamard.lean`](Hadamard.lean) | `hadamardCoordQuotient`, `exists_contDiffOn_hadamard_starConvex`, `exists_contDiffOn_hadamard_convex` | Multivariate smooth Hadamard lemma on an open star-convex (or convex) subset `U ⊆ (Fin d → ℝ)` centered at `a`: `f x = f a + ∑ i, (x i - a i) * g i x` with each `g i` smooth on `U` and `g i a = fderiv ℝ f a (Pi.single i 1)`. |
| [`BorelExtension.lean`](BorelExtension.lean) | `exists_contDiff_iteratedDeriv_eq` | Émile Borel's theorem: for every sequence `c : ℕ → ℝ`, there exists a compactly supported `C^∞` function `f : ℝ → ℝ` with `iteratedDeriv n f 0 = c n` for all `n`. |
| [`BorelExtension.lean`](BorelExtension.lean) | `zeroExtIci`, `contDiff_zeroExtIci`, `exists_contDiff_eqOn_Ici`, `exists_contDiff_eqOn_Ici_of_base` | Half-line smooth extension: every `C^∞` function on `Set.Ici a` extends to a globally `C^∞` function on `ℝ` (proved by matching all one-sided jets via Borel's theorem and extending the flat difference by `0`). |
| [`WhitneyEven.lean`](WhitneyEven.lean) | `whitneyStep`, `contDiffOn_comp_sqrt_of_even`, `exists_contDiff_comp_sq_of_even`, `eqOn_Ici_of_comp_sq_eq` | Whitney's smooth even-function theorem: every even `C^∞` function `f : ℝ → ℝ` satisfies `f x = g (x ^ 2)` for a globally `C^∞` function `g : ℝ → ℝ`, uniquely determined on `Set.Ici 0`. |
| [`WhitneyEven.lean`](WhitneyEven.lean) | `exists_contDiff_mul_comp_sq_of_odd`, `eqOn_Ici_of_mul_comp_sq_eq` | Smooth odd-function corollary: every odd `C^∞` function `f : ℝ → ℝ` satisfies `f x = x * h (x ^ 2)` for a globally `C^∞` function `h : ℝ → ℝ`, uniquely determined among continuous functions on `Set.Ici 0`. |

## References

- É. Borel, *Sur quelques points de la théorie des fonctions*, Ann. Sci. École Norm. Sup. (3) **12** (1895), 9–55.
- H. Whitney, *Differentiable even functions*, Duke Math. J. **10** (1943), 159–160.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer, 1990, §1.1 & Theorem 1.2.6.
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218, 2012, Lemma 2.22 (Hadamard's lemma).
