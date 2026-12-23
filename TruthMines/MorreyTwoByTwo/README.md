# Morrey's $2 \times 2$ Quasiconvexity Problem: Exact Structural Boundaries of Parabolic Flow-Interchange and $GL(2)^2$-Invariant Quartics

This directory contains the Lean 4 formalization of the exact mathematical scope and impossibility
boundaries of the parabolic flow-interchange, exact-2-form null-Lagrangian, and two-sided
$GL(2) \times GL(2)$-invariant quartic decomposition program introduced by Bruno and Pasqualotto
(*Quasiconvexity for the Dacorogna–Marcellini Energy*, arXiv:2608.06367v1, 2026) toward Morrey's
1952 planar rank-one convexity conjecture (`IsRankOneConvex f → IsMorreyQuasiconvex f` on
$\mathbb{R}^{2 \times 2}$).

## Modules

- `Basic.lean`: Clean-room foundational definitions and proven closure theorems (`0 sorry`) on
  `Mat2 := Matrix (Fin 2) (Fin 2) ℝ`:
  - `rankOne`, `IsRankOne`, and `isRankOne_iff_det_eq_zero : IsRankOne M ↔ M.det = 0`.
  - Rank-one determinant affinity (`det_add_smul_rankOne`, `det_segment_of_isRankOne`).
  - `IsRankOneConvex` and Ball's true polyconvexity `IsPolyconvex` (requiring no polynomiality,
    homogeneity, or sum-of-squares structure), together with `IsPolyconvex.isRankOneConvex` and
    two-sided matrix pullback invariance (`IsRankOneConvex.comp_mul_left_right`,
    `IsPolyconvex.comp_mul_left_right`).
  - Squared Frobenius norm `frobNormSq`, `IsSO2`, `IsSO2xSO2Invariant`, and both periodic
    (`IsPeriodicQuasiconvex`) and zero-boundary (`IsMorreyQuasiconvex`) Morrey quasiconvexity.
- `FlowInterchangeBoundary.lean`: Exact structural boundary theorems for Bruno–Pasqualotto's
  attack framework on general anisotropic $2 \times 2$ quartics:
  - `targetIsotropy_of_orthogonalZeroDissipation` (proved, `0 sorry`): Every 12-parameter
    constant-coefficient second-order vector operator on $\mathbb{R}^2$ whose single-mode
    dissipation vanishes on orthogonal target directions has scalar-in-target symmetric symbol
    $\frac{1}{2}(S_{\mathcal{L}}(k) + S_{\mathcal{L}}(k)^\top) = (k^\top M k) I_2$.
  - `torusBiquadraticNullLagrangian_iff_exactTwoFormPullback`: Exact 45-dimensional classification
    of curl-free biquadratic torus null-Lagrangians $\int_{[0,1]^2} P(F + D\varphi, D^2\varphi)\,dx = 0$
    as pullbacks $(F + D\varphi)^*(d\beta)$ of exact homogeneous quadratic-coefficient 2-forms on
    $\mathbb{R}^{2 \times 2}$.
  - `exists_strictRankOneConvexQuartic_not_polyconvex_add_parabolicFlowInterchange`: For every
    symmetric positive-definite $2 \times 2$ elliptic metric $M \in \mathbb{S}_{++}^2$, there
    exists a strictly rank-one convex homogeneous quartic $Q$ on $\mathbb{R}^{2 \times 2}$ that
    cannot be written as $Q = P + W$ for **any** true polyconvex homogeneous quartic $P$
    (`IsPolyconvex P`, zero SOS assumption) and **any** $C^2$ homogeneous quartic $W$ satisfying
    compactly supported (or periodic, for $M = I_2$) parabolic flow-interchange dissipation under
    $\operatorname{div}(M \nabla \cdot)$ (not even requiring `IsRankOneConvex W`).
  - `exists_strictRankOneConvexQuartic_not_in_polyconvex_add_gl2_bpCone`: There exists a strictly
    rank-one convex homogeneous quartic $Q$ on $\mathbb{R}^{2 \times 2}$ strictly separated from
    **all** differentiable polyconvex functions $P : \mathbb{R}^{2 \times 2} \to \mathbb{R}$
    (non-polynomial and non-homogeneous included) plus **all** nonnegative linear combinations of
    two-sided matrix pullbacks $A \mapsto Q_i(L_i A R_i)$ of $SO(2) \times SO(2)$-invariant
    rank-one convex homogeneous quartics $Q_i$.

*(Note: Pre-PR early review stage — `Basic.lean` and `targetIsotropy_of_orthogonalZeroDissipation`
are compiled with `0 sorry`; the remaining three theorem bodies in `FlowInterchangeBoundary.lean`
are currently `sorry` placeholders backed by complete closed paper proofs and exact rational
certificates pending pre-PR early review confirmation before full Lean 4 proof materialization.)*
