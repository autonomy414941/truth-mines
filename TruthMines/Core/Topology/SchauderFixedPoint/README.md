# Compact-Convex Brouwer, Schauder, and Schaefer Fixed-Point Theorems

This package formalizes the finite-dimensional compact-convex Brouwer fixed-point
theorem, the Schauder $\varepsilon$-net projection lemma, Mazur's compactness
theorem for closed convex hulls in Banach spaces, Schauder's 1930 fixed-point
theorem (in both its compact-convex and Banach precompact-image forms), and
Schaefer's 1955 fixed-point theorem / Leray–Schauder alternative.

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on existing infrastructure without duplicating it:

- **`TruthMines.Core.Topology.BrouwerFixedPoint.brouwer_fixed_point_box`**:
  directly invoked after transporting a finite-dimensional compact convex set to
  `EuclideanSpace ℝ (Fin d)` via Mathlib's `toEuclidean` and composing with the
  metric projection onto the image.
- **Mathlib `exists_norm_eq_iInf_of_complete_convex` and
  `norm_eq_iInf_iff_real_inner_le_zero`**
  (`Mathlib.Analysis.InnerProductSpace.Projection.Minimal`): directly reused to
  construct `nearestPointProj` and derive its variational inequality, retraction
  property, and `1`-Lipschitz non-expansiveness.
- **Mathlib `TotallyBounded.convexHull`**
  (`Mathlib.Analysis.Convex.TotallyBounded`): directly reused to prove Mazur's
  compactness theorem in real Banach spaces.

Mathlib v4.35.0 does not contain metric projection onto general complete convex
sets, the compact-convex Brouwer fixed-point theorem, the Schauder
$\varepsilon$-net projection lemma, Schauder's fixed-point theorem, or
Schaefer's fixed-point theorem / Leray–Schauder alternative. Previously,
`TruthMines/Core/Topology/` contained only the cubical Brouwer fixed-point
theorem on $[0,1]^d$ and $[-R,R]^d$ (`BrouwerFixedPoint.lean`) and
`PointwiseMetric.lean`.

## Modules

| Module | Contents |
|---|---|
| `CompactConvexBrouwer.lean` | Metric projection `nearestPointProj` onto a nonempty complete convex set in a real inner product space (variational inequality, uniqueness, retraction, non-expansiveness, `1`-Lipschitz continuity), the general finite-dimensional compact-convex Brouwer fixed-point theorem, and the closed-ball corollary. |
| `SchauderProjection.lean` | Schauder's continuous $\varepsilon$-net projection `schauderProj` onto the convex hull of a finite $\varepsilon$-net, the compact-set existence lemma `exists_schauderProj_of_isCompact`, and Mazur's compactness theorem for closed convex hulls in Banach spaces. |
| `SchauderFixedPoint.lean` | Schauder's 1930 fixed-point theorem (compact-convex form in any real normed space, and closed-convex precompact-image form in real Banach spaces) and Schaefer's 1955 fixed-point theorem / Leray–Schauder alternative. |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `nearestPointProj` | `CompactConvexBrouwer` | Zeidler Ch. 2 | Metric projection onto a nonempty complete convex subset of a real inner product space. |
| `nearestPointProj_inner_le_zero`, `nearestPointProj_eq_iff` | `CompactConvexBrouwer` | Zeidler Ch. 2 | Variational inequality $\langle x - Px, y - Px \rangle \le 0$ and uniqueness characterization. |
| `nearestPointProj_eq_self`, `nearestPointProj_idempotent` | `CompactConvexBrouwer` | Zeidler Ch. 2 | Retraction and idempotence properties on $K$. |
| `nearestPointProj_nonexpansive`, `nearestPointProj_lipschitzWith`, `nearestPointProj_continuous` | `CompactConvexBrouwer` | Zeidler Ch. 2 | Non-expansiveness $\|Px - Py\| \le \|x - y\|$ (`1`-Lipschitz continuity). |
| `brouwer_fixed_point_of_compact_convex` | `CompactConvexBrouwer` | Zeidler Thm. 2.A; Granas–Dugundji Ch. II §6 | Continuous self-map of a nonempty compact convex set in a finite-dimensional Hausdorff real TVS has a fixed point. |
| `brouwer_fixed_point_closedBall` | `CompactConvexBrouwer` | Gilbarg–Trudinger Thm. 11.1 (finite-dim) | Closed-ball Brouwer fixed-point theorem in any finite-dimensional real normed space. |
| `schauderProj`, `schauderProj_continuousOn`, `schauderProj_mem_convexHull`, `norm_schauderProj_sub_lt`, `exists_schauderProj_of_isCompact` | `SchauderProjection` | Zeidler Lem. 2.5; Granas–Dugundji Ch. II §6 | Continuous finite-dimensional $\varepsilon$-approximation mapping a compact set into the convex hull of a finite $\varepsilon$-net. |
| `isCompact_closure_convexHull_of_totallyBounded`, `isCompact_closure_convexHull_of_isCompact` | `SchauderProjection` | Mazur (1930); Zeidler Ch. 2 | Mazur's compactness theorem: in a real Banach space, $\overline{\operatorname{co}}(S)$ is compact whenever $S$ is totally bounded (or compact). |
| `schauder_fixed_point_of_compact_convex` | `SchauderFixedPoint` | Schauder (1930); Zeidler Thm. 2.A; Gilbarg–Trudinger Thm. 11.1 | Continuous self-map of a nonempty compact convex subset of any real normed space (completeness not required) has a fixed point. |
| `schauder_fixed_point_of_closed_convex` | `SchauderFixedPoint` | Schauder (1930); Zeidler Cor. 2.13; Gilbarg–Trudinger Cor. 11.2 | Continuous self-map of a nonempty closed convex subset of a real Banach space with relatively compact image has a fixed point. |
| `schaefer_fixed_point_Ioo`, `schaefer_fixed_point` | `SchauderFixedPoint` | Schaefer (1955); Evans §9.2.2 Thm. 4; Gilbarg–Trudinger Thm. 11.3 | Continuous compact operator $T : E \to E$ on a real Banach space with bounded a priori set $\{x \mid \exists t \in (0,1)\text{ or }[0,1],\ x = tTx\}$ has a fixed point. |
| `leray_schauder_alternative` | `SchauderFixedPoint` | Gilbarg–Trudinger Thm. 11.3; Zeidler Thm. 2.B; Granas–Dugundji Ch. II §6 | Either $T$ has a fixed point or $\{x \mid \exists t \in (0,1),\ x = tTx\}$ is unbounded. |

## References

- J. Schauder, *Der Fixpunktsatz in Funktionalräumen*, Studia Math. 2 (1930), 171–180.
- S. Mazur, *Über die kleinste konvexe Menge, die eine gegebene kompakte Menge enthält*, Studia Math. 2 (1930), 7–9.
- H. Schaefer, *Über die Methode der a priori-Schranken*, Math. Ann. 129 (1955), 415–416.
- E. Zeidler, *Nonlinear Functional Analysis and its Applications I: Fixed-Point Theorems*, Springer (1986), Chapter 2 (Theorems 2.A, 2.B; Lemma 2.5; Corollary 2.13).
- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd ed., Springer (2001), Chapter 11 (Theorems 11.1, 11.3, 11.4; Corollary 11.2).
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer (2003), Chapter II, §6.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS (2010), §9.2.2, Theorem 4.
