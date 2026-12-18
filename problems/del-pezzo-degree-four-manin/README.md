# Manin's Conjecture Upper Bound for Smooth Del Pezzo Surfaces of Degree 4 over Q

Status: closed

## Goal
Prove the sharp-exponent Manin upper bound $N_U(B) \ll_{X,\varepsilon} B^{1+\varepsilon}$ unconditionally for every smooth del Pezzo surface of degree $4$ over $\mathbb{Q}$ ($X = V(Q_1, Q_2) \subset \mathbb{P}^4$, smooth over $\overline{\mathbb{Q}}$) off its $\mathbb{Q}$-rational lines, without assuming a $\mathbb{Q}$-rational conic bundle structure or the Elliptic Curve Rank Conjecture.

## Resolution / Closure Reason
- Retired (`closed`) per independent review on PR `#820` (`2026-12-18T05:07:25Z`, `https://github.com/tomato414941/truth-mines/pull/820#issuecomment-7830905045`) (`argument`):
  - `TruthMines.CubicSurfaces.manin_upper` (`TruthMines/CubicSurfaces/Projective.lean`) on `main` already establishes $N_U(B) \le C B^{1+\varepsilon}$ unconditionally for every smooth cubic surface over $\mathbb{Q}$ off its rational lines.
  - For any smooth degree-$4$ del Pezzo surface $X = V(Q_1, Q_2) \subset \mathbb{P}^4$ over $\mathbb{Q}$, either $U(\mathbb{Q})$ has no point off the $16$ geometric lines (giving at most finitely many rational points on $U$) or fixing a point $P \in U(\mathbb{Q})$ and projecting linearly from $P$ embeds the blow-up $\operatorname{Bl}_P X \cong Y \subset \mathbb{P}^3$ as a smooth cubic surface over $\mathbb{Q}$. Since $-K_Y = \pi^*(-K_X) - E$ with $E$ effective, functoriality of Weil heights gives $H_{-K_Y}(\pi(x)) \le c_P H_{-K_X}(x)$, while the at most $10$ conics on $X$ passing through $P$ map to lines on $Y$ and contribute $O(B)$ rational points (cf. Glas–Hochfilzer, `arXiv:2401.04759`, Proposition 3.4). Thus $N_U(B) \ll_{X,\varepsilon} B^{1+\varepsilon}$ for smooth degree-$4$ del Pezzo surfaces over $\mathbb{Q}$ already follows as a routine corollary of `TruthMines.CubicSurfaces.manin_upper`.

## Reusable Components Noted in Review
- `Lean` (verified on closed PR `#820` commit `bc5ec530e8fb`):
  - Codimension-$2$ relative-Jacobian / Kähler determinant identity for complete intersections of two homogeneous polynomials in $\mathbb{P}^4$ (`ordinaryDP4_det` in `Balance.lean`, together with the horizontal tangent derivation $T = M_{23}\partial_0 - M_{03}\partial_2 + M_{02}\partial_3$).
  - Uniform auxiliary plane-curve counting estimate covering degree-$1$ base lines (`curve_bound_dp4` in `CurveBound.lean`).
  - Per review note, these codimension-$2$ determinant and uniform curve-bound ingredients may be reused directly inside a future qualifying result that is genuinely independent of `TruthMines.CubicSurfaces.manin_upper` (for example, lower-degree del Pezzo surfaces such as smooth quartic double planes of degree $2$ — note degree $2$ was settled in PR `#807` — or degree $1$, or higher-dimensional complete intersections not reducible via projection to cubic surfaces).
