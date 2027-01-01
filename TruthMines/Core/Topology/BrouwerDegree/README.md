# Brouwer Topological Degree Theory and the Hairy Ball Theorem

This package unconditionally formalizes **Brouwer topological degree theory** on
bounded open domains in $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) via the
analytic Heinz integral method (regular-value degree, Piola cofactor identity,
compactly supported divergence surjectivity on boxes and balls, Sard's theorem,
and smooth uniform approximation), establishes the full nine-axiom suite for
continuous maps, and proves landmark geometric and analytic applications,
including the **Hairy Ball Theorem**, **antipodal degree**, **Brouwer
no-retraction**, **Poincaré–Bohl**, **acute-angle zero existence**, and
**coercive surjectivity**.

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 without duplicating existing
infrastructure:

- **Sard's theorem ($n = m$)** (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`,
  `Mathlib.MeasureTheory.Function.Jacobian`): directly reused to show regular
  values are dense in every open ball disjoint from $f(\partial \Omega)$, giving
  integer-valuedness of `smoothDegree` at critical values as well as regular ones.
- **Change of variables** (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`,
  `Mathlib.MeasureTheory.Function.Jacobian`) and **Inverse Function Theorem**
  (`HasStrictFDerivAt.toOpenPartialHomeomorph`, `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv`):
  directly reused to prove the Heinz integral representation
  `regularDegree_eq_heinzIntegral`.
- **Compactly supported $C^1$ directional-derivative vanishing**
  (`TruthMines.Core.Analysis.IsC1TestOn.integrable_fderiv`,
  `IsC1TestOn.integral_fderiv_eq_zero` from `TruthMines/Core/Analysis/CompactTests.lean`):
  directly reused in `HeinzIntegral.lean` to obtain $\int_{\mathbb{R}^n} \operatorname{div} w = 0$
  for compactly supported $C^1$ vector fields without duplicating the divergence theorem.
- **Cofactor / adjugate algebra** (`Matrix.adjugate`, `Matrix.mul_adjugate`,
  `Matrix.adjugate_apply`, `Matrix.det_transpose`, `LinearMap.equivOfIsUnitDet`),
  **finite-product differentiation/smoothness** (`HasFDerivAt.finsetProd`, `contDiffAt_prod`),
  and **symmetry of mixed second derivatives** (`ContDiffAt.isSymmSndFDerivAt`):
  directly reused to establish the Piola identity `piola_identity` and smoothness of
  `cofactorVector`.
- **Smooth parametric interval integrals** (`TruthMines.Core.Analysis.contDiffOn_intervalIntegral_finiteDim`
  from `TruthMines/Core/Analysis/ParametricIntervalIntegral.lean`): directly reused in
  `DivergenceSurjectivity.lean` for fixed- and variable-upper-limit parametric integrals.
- **Smooth bump functions, Tietze extension, and mollification**
  (`ContDiffBump`, `ContinuousMap.exists_restrict_eq`,
  `HasCompactSupport.contDiff_convolution_left`,
  `ContDiffBump.dist_normed_convolution_le`): directly reused for bump
  construction, partition of unity in divergence surjectivity, and smooth uniform
  approximation `exists_contDiff_uniform_approx`.

Mathlib v4.35.0 does not contain Brouwer topological degree, the Heinz integral
formula, the Piola identity, compactly supported divergence surjectivity, or the
Hairy Ball Theorem. Within `TruthMines/Core/Topology/`,
`BrouwerFixedPoint.lean` already establishes Brouwer's fixed-point theorem via
Sperner's lemma (and `BorsukUlam/` establishes Tucker's lemma and Borsuk–Ulam,
while `SchauderFixedPoint/` establishes compact-convex Brouwer and Schauder);
this package does not duplicate Sperner's lemma, Tucker's lemma, or Brouwer's
fixed-point theorem, and instead provides the independent analytic degree
theory and its geometric consequences (`no_retraction_closedBall_sphere`,
`hairy_ball_theorem`, `brouwerDegree_neg`, etc.).

## Modules

| Module | Contents |
|---|---|
| `RegularDegree.lean` | Determinant sign `detSign`, regular values `IsRegularValue`, finiteness of regular preimages, `regularDegree`, Heinz integral `heinzIntegral`, regular-value formulas for `id` and invertible linear maps, and the Heinz integral representation `regularDegree_eq_heinzIntegral`. |
| `PiolaDivergence.lean` | Euclidean divergence `divergence`, Jacobian matrix `jacobianMatrix`, adjugate/cofactor vector field `cofactorVector`, and the Piola identity `piola_identity`. |
| `DivergenceSurjectivity.lean` | Parametric smoothness of interval integrals, compactly supported divergence surjectivity on open boxes `exists_divergence_eq_on_box` (by induction on dimension $n$), and on arbitrary open balls `exists_divergence_eq_on_ball` (via smooth partitions of unity and chains of overlapping cubes). |
| `HeinzIntegral.lean` | Vanishing of the Heinz integral for zero-mean bumps `heinzIntegral_zero_of_integral_zero`, bump independence `heinzIntegral_eq_of_tsupport_subset_ball`, density of regular values via Sard's theorem `exists_regularValue_in_ball`, integer-valuedness `exists_int_eq_heinzIntegral`, smooth degree `smoothDegree`, local constancy, and smooth homotopy invariance `smoothDegree_homotopy`. |
| `BrouwerDegree.lean` | Smooth uniform approximation on compact sets `exists_contDiff_uniform_approx`, continuous Brouwer degree `brouwerDegree`, characterization by any close $C^2$ map, agreement with `smoothDegree` and `regularDegree`, and all nine classical Brouwer degree axioms. |
| `Applications.lean` | Antipodal degree `brouwerDegree_neg`, Poincaré–Bohl theorem `brouwerDegree_eq_of_convex_homotopy`, nonexistence of zero-free homotopies between `id` and `-id` on $S^{2k}$, the Hairy Ball Theorem (`hairy_ball_theorem` and `hairy_ball_theorem_subtype`), Brouwer no-retraction (`no_retraction_closedBall_sphere`), acute-angle zero existence (`exists_zero_of_inner_nonneg`), and coercive surjectivity (`surjective_of_coercive`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `detSign`, `IsRegularValue`, `regularDegree`, `heinzIntegral` | `RegularDegree` | Fonseca–Gangbo Ch. 1; Milnor Ch. 5 | Regular-value Brouwer degree $\sum_{x \in f^{-1}(y) \cap \Omega} \operatorname{sgn}\det Df(x)$ and Heinz integral $\int_\Omega \rho(f(x) - y) \det Df(x)\,dx$. |
| `finite_preimage_inter_of_isRegularValue` | `RegularDegree` | Fonseca–Gangbo Ch. 1 | $f^{-1}(y) \cap \Omega$ is finite for every regular value $y \notin f(\partial \Omega)$. |
| `regularDegree_eq_heinzIntegral` | `RegularDegree` | Fonseca–Gangbo Ch. 1; Deimling Ch. 1 §2 | For normalized smooth bumps supported in a sufficiently small ball, `regularDegree f Ω y = heinzIntegral f Ω y ρ`. |
| `piola_adjugate_divergence_eq_zero`, `piola_identity` | `PiolaDivergence` | Fonseca–Gangbo Ch. 1; Evans §8.1.4 | $\operatorname{div}(\operatorname{adj}(Df) (v \circ f)) = (\operatorname{div} v)(f(x)) \det Df(x)$ for $f \in C^2$, $v \in C^1$ (under Mathlib's `Matrix.adjugate` convention). |
| `exists_divergence_eq_on_box`, `exists_divergence_eq_on_ball` | `DivergenceSurjectivity` | Fonseca–Gangbo Ch. 1; Deimling Ch. 1 §2 | Every $\varphi \in C^\infty_c(U)$ on an open box or ball $U$ with $\int \varphi = 0$ satisfies $\varphi = \operatorname{div} v$ for some $v \in C^\infty_c(U, \mathbb{R}^n)$. |
| `heinzIntegral_eq_of_tsupport_subset_ball`, `exists_regularValue_in_ball`, `smoothDegree`, `smoothDegree_homotopy` | `HeinzIntegral` | Fonseca–Gangbo Ch. 1 | Bump independence, Sard density of regular values, integer-valuedness for all $y \notin f(\partial\Omega)$, and $C^2$ homotopy invariance. |
| `exists_contDiff_uniform_approx`, `brouwerDegree` | `BrouwerDegree` | Fonseca–Gangbo §2.1; Deimling §1.3 | Continuous extension of Brouwer degree to arbitrary `ContinuousOn f (closure Ω)` on bounded open $\Omega$. |
| `brouwerDegree_id_of_mem`, `brouwerDegree_id_of_not_mem` | `BrouwerDegree` | Axiom 1 (Normalization) | $\deg(\operatorname{id}, \Omega, y) = 1$ for $y \in \Omega$, and $0$ for $y \notin \overline{\Omega}$. |
| `exists_eq_of_brouwerDegree_ne_zero` | `BrouwerDegree` | Axiom 2 (Kronecker Existence) | $\deg(f, \Omega, y) \ne 0 \implies \exists x \in \Omega,\ f(x) = y$. |
| `brouwerDegree_additivity`, `brouwerDegree_excision` | `BrouwerDegree` | Axioms 3–4 (Additivity & Excision) | Domain additivity on disjoint open subsets $\Omega_1, \Omega_2 \subseteq \Omega$ covering $f^{-1}(y) \cap \Omega$ (with $y \notin f(\overline{\Omega} \setminus (\Omega_1 \cup \Omega_2))$), and excision of closed $K \subseteq \overline{\Omega}$ with $y \notin f(K)$. |
| `brouwerDegree_homotopy`, `brouwerDegree_eq_of_eqOn_frontier` | `BrouwerDegree` | Axioms 5–6 (Homotopy & Boundary Dependence) | Invariance under continuous homotopies avoiding $y$ on $\partial \Omega$; degree depends only on $f|_{\partial \Omega}$. |
| `brouwerDegree_eq_of_isPreconnected`, `brouwerDegree_eq_of_norm_sub_lt`, `brouwerDegree_eq_of_lt_infDist` | `BrouwerDegree` | Axioms 7–8 (Local Constancy & Perturbation Stability) | Constancy on connected components of $(\mathbb{R}^n \setminus f(\partial \Omega))$ and stability under uniform boundary perturbations (Rouché). |
| `brouwerDegree_continuousLinearMap` | `BrouwerDegree` | Axiom 9 (Linear Map Formula) | $\deg(A, \Omega, y) = \operatorname{sgn}\det A$ for invertible $A \in \mathcal{L}(\mathbb{R}^n)$ and $y \in A(\Omega)$. |
| `brouwerDegree_neg`, `not_exists_homotopy_id_neg_sphere` | `Applications` | Fonseca–Gangbo Chs. 2–3; Outerelo–Ruiz Ch. IV | $\deg(-\operatorname{id}, \Omega, 0) = (-1)^n$ for $0 \in \Omega$; no zero-free homotopy between $\operatorname{id}$ and $-\operatorname{id}$ on $S^{2k}$. |
| `hairy_ball_theorem`, `hairy_ball_theorem_subtype` | `Applications` | Milnor (1978); Fonseca–Gangbo Ch. 3 | No continuous everywhere-orthogonal, everywhere-nonvanishing tangent vector field exists on $S^{2k} \subset \mathbb{R}^{2k+1}$. |
| `no_retraction_closedBall_sphere` | `Applications` | Fonseca–Gangbo Ch. 3; Deimling Ch. 1 §3 | No continuous retraction exists from $\overline{B}(0,1)$ onto $S^{n-1}$. |
| `exists_zero_of_inner_nonneg`, `surjective_of_coercive` | `Applications` | Deimling Ch. 1 §3; Fonseca–Gangbo Ch. 2 | Acute-angle zero existence on $\overline{B}(0, r)$ and surjectivity of coercive continuous maps $\mathbb{R}^n \to \mathbb{R}^n$. |

## References

- I. Fonseca and W. Gangbo, *Degree Theory in Analysis and Applications*, Oxford Lecture Series in Mathematics and Its Applications 2, Oxford University Press (1995), Chapters 1–3.
- K. Deimling, *Nonlinear Functional Analysis*, Springer (1985), Chapter 1 (§§1–3).
- E. Outerelo and J. M. Ruiz, *Mapping Degree Theory*, Graduate Studies in Mathematics 108, AMS (2009), Chapter IV.
- J. W. Milnor, *Topology from the Differentiable Viewpoint*, Princeton University Press (1965).
- J. W. Milnor, *Analytic proofs of the "Hairy Ball Theorem" and the Brouwer Fixed Point Theorem*, Amer. Math. Monthly 85 (1978), 521–524.
