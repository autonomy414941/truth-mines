# Interior analyticity of analytic semilinear elliptic systems

The finite-system entry point, `semilinear_laplace_analyticAt` in
[`Semilinear.lean`](Semilinear.lean), proves the following classical
interior regularity result.

Let $U\subset\mathbb R^d$ be open and $u:U\to\mathbb R^m$ be
smooth. Let $F$ be real analytic in a neighborhood of each point
$(u(x),Du(x))$, $x\in U$. If
$$
  \Delta u(x)=F(u(x),Du(x))\qquad(x\in U),
$$
then $u$ is real analytic at every point of $U$. Dimensions $d,m$
are arbitrary finite natural numbers. The Laplacian is Mathlib's
actual Euclidean Laplacian, the derivative is `fderiv ℝ`, and
the conclusion is Mathlib's `AnalyticAt ℝ` (convergent power-series
representation), not a derivative-growth predicate in place of
analyticity. `AnalyticOnNhd ℝ F V` with the actual jet image in
$V$ suffices; the set $V$ need not itself be open.

The same proof applies to any complete real normed-space codomain
(`autonomous_semilinear_laplace_analyticAt`). The standard augmentation
$\tilde u(x)=(u(x),x)$, whose added components have zero Laplacian,
also gives the nonautonomous equation $\Delta u=F(x,u,Du)$ in
`nonautonomous_semilinear_laplace_analyticAt`
([Nonautonomous.lean](Nonautonomous.lean)), with analytic F on a
neighborhood of its actual arguments.

This is the constant-principal, first-order semilinear case of the
classical analytic regularity theorem for elliptic systems; the principal
linearization is the identity Laplacian in each component, the domain is
interior, and the solution is smooth. It does
not claim analyticity for general variable-principal, fully nonlinear,
or weak-solution/boundary problems.

## References and proof

* C. B. Morrey Jr., *On the Analyticity of the Solutions of Analytic
  Non-Linear Elliptic Systems of Partial Differential Equations. I*,
  American Journal of Mathematics 80 (1958), 198–218,
  [doi:10.2307/2372830](https://doi.org/10.2307/2372830).
  See also Morrey, *Multiple Integrals in the Calculus of Variations*,
  Springer (1966), §6.7, Theorem 6.7.6, p. 271 (interior analytic regularity).
* S. Blatt, [*On the analyticity of solutions to non-linear elliptic
  partial differential equations*](https://arxiv.org/abs/2009.08762v2),
  Theorem 1.1, §2.1 (factorial derivatives), §2.5 (higher chain rule),
  and §§3.1–3.3 (Kato cutoff estimates and Cauchy majorants).
  Blatt treats a scalar equation; we use the proof architecture for the simpler constant-principal
  finite-system setting, retaining the Hölder norm instead of a
  high-order Sobolev algebra. No variable-principal elliptic estimates
  are needed.

The proof is local. A smooth bump extends the actual first-order
phase field into a closed ball on which the nonlinearity has
factorial-geometric derivative estimates. A second cutoff $\rho$
is supported in the region where this extension is exactly
$(u,Du)$. In the global Hölder norm of exponent $1/2$, test each
actual $n$-th jet in arbitrary fixed unit-bounded directions
and weight it by $\rho^n$.

The commutator of $1-\Delta$ with $\rho^{n+1}$ contains the
first and second derivatives of $\rho$, with the coefficients
$n+1$ and $n(n+1)$ including the zero-order case. The existing
whole-space resolvent provides the two-derivative bound for the
compactly supported weighted test. Reassembling the actual value
and gradient jets yields the recursion
$$
  a_{n+1}=C(n+1)
  \bigl(B_n(a)+a_n+n a_{n-1}\bigr),
  \qquad a_0=M.
$$
Here $B_n$ is the nonnegative order-$n$ chain-rule polynomial,
expressed via Mathlib's ordered finite partitions, with coefficient
bound $A B^k k!$; the last summand is zero for $n=0$.
The nonnegative majorant sequence bounds the actual weighted jets by
induction; it is not identified with their norms. The coefficient bound
in the Bell polynomial doubles the geometric constant to absorb the
Hölder product factor. The majorant is given separately by the derivatives of an explicit
analytic scalar germ $w$ satisfying
$$
  w=M+Ct\left(\frac{A}{1-B(w-M)}+w+tw\right).
$$
It comes from the analytic quadratic root with the prescribed value
$w(0)=M$. Its derivatives are nonnegative and bounded by
$K D^n n!$. On the smaller ball the cutoff is one, so the
usual Taylor remainder along line segments proves convergence of the
actual Taylor multilinear series to the solution.

## Native infrastructure and new mathematical content

* Mathlib's `iteratedFDeriv_comp`, `OrderedFinpartition`,
  `iteratedFDeriv_succ_apply_right`, symmetric second derivative,
  `ContDiffBump`, `FormalMultilinearSeries`, and
  `map_add_eq_sum_add_integral_iteratedFDeriv` (in the shared criterion) are used directly.
* The existing general factorial-jet analyticity criterion is used from
  [`Core.Analysis.AnalyticJetBounds`](../../AnalyticJetBounds.lean),
  moved without changing its proof or old public theorem type from the
  Euclidean analytic representative chapter.
* The existing `Core.Analysis.HolderSpaces.BoundedHolder` and
  [Euclidean Schauder inverse](../Schauder/README.md) provide the
  whole-space shifted-Laplacian isomorphism. No replacement operator
  or function space is introduced.
* The new infrastructure is the uniform cutoff-weighted elliptic
  recursion and its analytic majorant. A single constant works at
  every derivative order; analyticity of the solution is not among
  the assumptions of any induction step.
* The earlier scalar conductivity frequency and nodal-model
  chapters address finite order and smooth unique continuation.
  They neither assume nor supply real analyticity of general
  semilinear systems.

| Module | Main declarations |
| :--- | :--- |
| [HolderEstimate](HolderEstimate.lean) | `HBound` and native Hölder norm algebra |
| [AnalyticCoefficient](AnalyticCoefficient.lean) | `analyticAt_uniform_factorial`, `analytic_coefficient_holder` |
| [Majorant](Majorant.lean) | `bellMajorant`, `exists_ellipticMajorant` |
| [WeightedComposition](WeightedComposition.lean) | `weightedJetBound_comp` |
| [JetCalculus](JetCalculus.lean) | `laplace_plainJet`, `compactJet_HBound` |
| [NativeSchauder](NativeSchauder.lean) | `compact_shifted_laplace_HBound` |
| [WeightedProduct](WeightedProduct.lean) | `along2_pw_succ` |
| [LocalizedJets](LocalizedJets.lean) | `LocalizedJets.maskedSndBound`, `LocalizedJets.reassemble` |
| [CutoffBounds](CutoffBounds.lean) | `LocalizedJets.cutoffSecondBound` |
| [EllipticStep](EllipticStep.lean) | `LocalizedJets.exists_weighted_elliptic_step` |
| [AnalyticJetBounds](../../AnalyticJetBounds.lean) | Existing shared `analyticOnNhd_of_local_jet_bound` |
| [Semilinear](Semilinear.lean) | `autonomous_semilinear_laplace_analyticAt`, `semilinear_laplace_analyticAt` |
| [Nonautonomous](Nonautonomous.lean) | `nonautonomous_semilinear_laplace_analyticAt` |

Released under the MIT License (`SPDX-License-Identifier: MIT`).
