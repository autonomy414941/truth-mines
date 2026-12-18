# Log Manin Conjecture Upper Exponent for Smooth Plane Cubic Campana Orbifolds

Status: open

## Problem Statement

Let $F \in \mathbb{Z}[X_0, X_1, X_2]$ be a homogeneous ternary cubic form defining a smooth plane cubic curve $D_F = \{F = 0\} \subset \mathbb{P}^2_{\mathbb{Q}}$ (`SmoothCubic F`), and let $m \in \{2, 3\}$ be the Campana orbifold weight so that $(\mathbb{P}^2_{\mathbb{Q}}, (1 - \frac{1}{m}) D_F)$ is a non-toric klt log-Fano Campana orbifold with log-anticanonical class $-\bigl(K_{\mathbb{P}^2} + (1 - \frac{1}{m}) D_F\bigr) = \mathcal{O}_{\mathbb{P}^2}(3/m)$.

Log Manin's conjecture for klt Campana points (Pieropan, Smeets, Tanimoto, and Várilly-Alvarado, *Proc. LMS* **123**(1) (2021), Conjecture 1.1; `arXiv:1908.10263`) predicts the growth exponent $3/m$ off the accumulating thin subset, which for $m \in \{2, 3\}$ consists exclusively of the finite union of $\mathbb{Q}$-rational flex tangent lines $L \subset \mathbb{P}^2$ ($F|_L = c \ell^3$).

## Progress (`[Lean]`, Ready PR #845 submitted)

- `[Lean]` Formalized and kernel-verified all 10 modules under `TruthMines/PlaneCubicCampana/` (`0 sorry`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`):
  - `Model.lean`: Campana orbifold model, $S_3$ affine-chart covering (`exists_chartCampana`), $p$-adic $m$-full valuation saving (`IsMFull.step_mul_le`), and $O_{F, \varepsilon}(B^{1 + \varepsilon})$ bound on $\{F = 0\}$ (`cubic_zero_locus_bound`).
  - `WeierstrassFibre/` (6 Apache-2.0 modules documented in `TruthMines/PlaneCubicCampana/NOTICE`): curve-uniform rational point bound `weierstrass_uniform_rational_points_le` ($O_\theta(H^\theta)$ for projective height $\le H$ across all smooth Weierstrass elliptic curves over $\mathbb{Q}$).
  - `CurveBound.lean`: degree-$\ge 2$ plane-curve bound (`plane_curve_ge_two_bound`), 2D Lagrange–Gauss shifted line basis (`exists_shifted_line_basis`), integer double-root factorization on non-flex tangent lines (`simple_tangent_int_factor`, `simple_tangent_line_bound`), and Cayley-syzygy Mordell / quadratic Weierstrass twist bounds on transversal lines (`transversal_line_three_bound`, `transversal_line_two_bound`, `uniform_line_campana_bound`).
  - `Balance.lean`: 4-chart logarithmic boundary relative-Jacobian balance (`![b, f]`, `![a, f]`, `![b / a, f / a³]`, `![a, b]`) over `ShearedJacobian`, proving `plane_cubic_campana_upper` ($\#s \le C B^{3/m + \varepsilon}$ for $m \in \{2, 3\}$).
  - `DiagonalCubic.lean`: joint satisfiability and non-vacuity witness `diagCubic_campana_nonvacuous` on $X_0^3 + 2 X_1^3 + 4 X_2^3$ (zero $\mathbb{Q}$-rational flex lines and explicit primitive separated witnesses $[1 : 2 : 3]$ and $[-1 : -4 : 1]$ with values $\pm 125 = \pm 5^3$).
- `[Lean]` Passed `lean_targets.py`, `lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py --diff upstream/main`, and `check_prior_art.py`; submitted Ready PR #845 (`https://github.com/tomato414941/truth-mines/pull/845`).
