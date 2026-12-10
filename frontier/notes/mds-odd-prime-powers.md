---
status: active
related: [mds-conjecture-non-prime-fields]
summary: Active campaign on the MDS conjecture over odd prime powers (GF(81), GF(121), GF(125)), with Lean exclusion of all deficient Glynn 10-arc lifts over GF(81).
---

# MDS Conjecture Over Odd Prime Powers

Checked on 2026-12-08. Over prime fields $\mathbb{F}_p$, Ball (2012) proved the MDS conjecture ($n \le q + 1$). Over odd prime powers $q = p^h$ ($h \ge 2$), the first open dimensions begin around $\mathbb{F}_{81}$ ($k \ge 5$), $\mathbb{F}_{121}$, and $\mathbb{F}_{125}$. Active work lives on `campaign/mds-odd-prime-powers`.

Machine-checked Lean 4 theorems already established on `campaign/mds-odd-prime-powers` include `FrobeniusBidegreeNrcBarrier`, `FanSystemConicRigidity`, `FanThresholdGap`, `ArcMatrixKernelRigidity`, `FanSubfieldObstruction`, and `GlynnHeightExclusion` (excluding nonzero left kernels on all lifts of the full Glynn 10-arc over $\mathbb{F}_{81}$ via exact split-row factorizations across all 71 representative pencils).

## Verified obstructions

- **Cubic double-point bounds on projective arcs have exact precedents.** For $2r-1$ points in linear general position in $\mathbf P^r$, the double points impose at least $2r^2+2$ conditions on cubics. Subtracting from $\binom{r+3}{3}$ gives nullity at most $0,1,4$ for $(r,m)=(3,5),(4,7),(5,9)$, respectively. Adding points preserves each upper bound. The catalecticant minors attain these bounds on a rational normal curve. [Chandler, Lemma 15](https://doi.org/10.1090/S0002-9947-1995-1273473-5) and [Proposition 13](https://doi.org/10.1006/jabr.1997.7393).
- **Equality at nine points in $\mathbf P^5$ has a Veronese example.** Take the nine base points of a plane cubic pencil in the configuration of Totaro's Theorem 6.1. Their quadratic Veronese images support a projective $\mathbf P^3$ of singular cubics, hence a four-dimensional vector space. The Gale dual of nine points on a rational normal quintic lies on a conic. Here the Gale dual is the original plane complete intersection, and Bézout excludes a conic through all nine points. The ten-point converse requires a separate argument. [Totaro, §§4 and 6](https://doi.org/10.1112/S0010437X08003667).
- **First-open excess equals $1$ if and only if $p = 3$ (`FanThresholdGap`).** This rules out the one-step Fan-threshold route for $p \ge 5$ (including $\mathbb{F}_{121}$ and $\mathbb{F}_{125}$).
- **Standalone $D_3^{(2)}(9)$ rigidity is unconditionally false in characteristic $3$ (`FanSubfieldObstruction`).** Universal subfield-arc left kernels (`subfield_arc_chowdhury_kernel`) and projected Glynn 9-arcs refute standalone $D_3^{(2)}(9)$ rigidity over every field $\mathbb{F}_{3^{2m}}$ containing $\sqrt{-1}$ (including $\mathbb{F}_9$ and $\mathbb{F}_{81}$), and universal 5-set descent fails even on normal rational curves.
- **1D BBT dual collapse and low-degree NRC shortcuts fail.** Both H1-BBT (1D local dual collapse $= 0$ across all open $k$), subarc Frobenius-bidegree $W(G)$ over $\mathbb{F}_{3^h}$, degree-1 NRC kernels, Frobenius–Segre $(1, t^9) \times (1, t, t^2)$ tests, and 2-pair $P_3$ sufficiency fail on 216 $\mathbb{F}_{27}/\mathbb{F}_{81}$ non-NRC 11-arcs.
- **MDS slope barrier.** The char-$p$ projected-NRC `assignSum` left-kernel obstruction imposes a slope limit $\frac{2p-3}{4p-5} < \frac{1}{2}$ (in char $3$: $7k \ge 3q + 19$, hitting $\mathbb{F}_{81}$ at $k = 38$).

## Open hypotheses

- **Restricted rigidity of `H4StarSix` on lifts of the full normal rational 10-arc over $\mathbb{F}_9 \subset \mathbb{F}_{81}$.** Compare the mixed pencil's rank-drop locus against the reciprocal heights $h_s(t) = 1/(t - s)$ ($s \in \mathbb{F}_{81} \setminus \mathbb{F}_9$, $h_s(\infty) = 0$) to either find a non-NRC counterexample or certify restricted rigidity in Lean 4.
- **Stepanov auxiliary polynomials and multivariate Hasse hyperderivatives.** Build reusable finite-field multiplicity / Hasse-derivative / Slice-Rank infrastructure in `TruthMines/Core/` to attack $p \ge 5$ prime powers where the one-step Fan route is obstructed.
