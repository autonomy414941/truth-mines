# Bounded Hölder Banach spaces

For real normed vector spaces `E` and `F`, the space `BoundedHolder E F m α` consists of actual globally $C^m$ functions $f:E\to F$ with all Fréchet derivatives through order $m$ bounded and the highest derivative Hölder continuous with exponent $\alpha$. Its norm is

$$
  \max\left\{ \max_{0\le j\le m}\sup_{x\in E}\|D^jf(x)\|,
              [D^mf]_{\alpha}\right\},
\qquad
  [g]_{\alpha}=\sup_{x\ne y}\frac{\|g(x)-g(y)\|}{\|x-y\|^{\alpha}} .
$$

For $0<\alpha\le1$ this is the classical **big** bounded Hölder space. The implementation also permits any nonnegative exponent through the same quotient formula; at exponent zero the difference term measures oscillation, rather than being the usual convention for the $C_b^m$ norm. No approximation by smooth functions in the big Hölder norm is assumed.

## Main interface

- [JetGraph.lean](JetGraph.lean): represents bounded Hölder functions by a closed submodule of a finite product of Mathlib bounded continuous function spaces and the space of bounded continuous difference quotients on the off-diagonal. Adjacent jets are constrained by actual `HasFDerivAt`. Uniform convergence of the jets preserves these constraints by Mathlib's uniform-limit differentiation theorem. If `F` is complete, this is a Banach space, without a completeness or finite-dimensionality assumption on `E`.
- [Basic.lean](Basic.lean): `HasBoundedHolder` is the function-level condition using native `ContDiff`, `iteratedFDeriv`, and `HolderWith`. The `BoundedHolder.functionEquiv` identifies the graph with exactly these functions; the `FunLike` interface makes equality pointwise. `BoundedHolder.norm_eq_max` gives the classical norm, with the native least constant `nnHolderNorm`. Point evaluation is a bounded linear map of norm at most one.
- [Derivative.lean](Derivative.lean): `BoundedHolder.fderivCLM` is actual differentiation from order $m+1$ to order $m$ at the same Hölder exponent, with operator norm at most one. `postcompCLM` and `directionalCLM` provide bounded linear maps for linear postcomposition and directional differentiation.
- [Periodic.lean](Periodic.lean): arbitrary families of source symmetries define closed subspaces. `EvenPeriodic2 m α` models the separately even, separately $2\pi$-periodic real functions on the plane, with constructors and accessors for the actual periodic lift and its regularity. The ambient Mathlib product norm on `ℝ × ℝ` is the maximum norm, equivalent to the usual Euclidean norm in dimension two; no identity of these two numerical norms is asserted.

## Scope and references

This is the global Banach construction and its bounded linear differential calculus, not an elliptic PDE estimate or a Fredholm solvability theorem. It uses the existing Mathlib bounded continuous function norm and native Hölder and Fréchet differentiation APIs.

- D. Nenning and A. Rainer, *On groups of Hölder diffeomorphisms and their regularity*, §2.1, printed p. 4, [author's PDF](https://www.tuwien.at/mg/arainer/wp-content/uploads/2025/03/hoelder-ode.pdf#page=4). The global max-norm construction above is their bounded Hölder norm on the whole domain.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.1, Theorem 1 and equation (3): completeness of classical Hölder spaces, with a sum-of-partial-derivatives norm convention in finite dimension.

All Lean files are MIT licensed.
