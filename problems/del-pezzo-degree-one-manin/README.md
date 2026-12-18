# Smooth Del Pezzo Surfaces of Degree One: Manin Upper Bound

Status: open

## Problem

Every smooth del Pezzo surface $X$ of degree $1$ over $\mathbb{Q}$ is realized via its
anticanonical weighted projective embedding in $\mathbb{P}(1, 1, 2, 3)$ by a Weierstrass
equation
$$y^2 = x^3 + g(u, v) x + h(u, v),$$
where $g, h \in \mathbb{Z}[u, v]$ are binary forms of degrees $4$ and $6$ such that the
weighted sextic branch locus $\{x^3 + g(u, v) x + h(u, v) = 0\}$ is smooth away from the
origin over $\overline{\mathbb{Q}}$. Let $U \subset X$ be the complement of the accumulating
anticanonical-degree-$1$ rational curves on $X$: the $\le 240$ $\mathbb{Q}$-rational
exceptional $(-1)$-curves $(x, y) = (A_2(u, v), B_3(u, v))$ and the $\le 12$
$\mathbb{Q}$-rational singular anticanonical fibres $\Delta(u, v) = 4 g(u, v)^3 + 27 h(u, v)^2 = 0$.
Prove the sharp Manin upper bound
$$N_U(B) \ll_{X, \varepsilon} B^{1 + \varepsilon}$$
for rational points of anticanonical height $\max(|u|, |v|, |x|^{1/2}, |y|^{1/3}) \le B$,
together with an unconditional zero-excluded-subvariety bound $N_X(B) \ll_\varepsilon B^{1 + \varepsilon}$
and unrestricted integer-solution bound on a concrete smooth surface of degree $1$ with
infinitely many rational points.

## Closest Prior Art

- Bonolis and Browning (2020): $N_U(B) \ll B^{3 - 1/20} (\log B)^2$ uniformly.
- Bhargava et al. (JAMS 2020) + Helfgott and Venkatesh: $N_U(B) \ll_X B^{2.87}$.
- Glas and Hochfilzer (arXiv:2401.04759v1, Thm 1.2 & Sec 8) combined with unconditional
  subexponential rank growth (`ClassGroupsAndFields` / Goel, hexagon:2612.01114v1):
  $N(B) \ll_\varepsilon B^{2 + \varepsilon}$.
- Colpo, Derenthal, and Hwang (arXiv:2612.22699v1, Dec 2026): singular index-2 surface of
  type $A_4 + K_5$ only; smooth degree-$1$ surfaces explicitly open.
- TruthMines `CubicSurfaces` ($d = 3$) and `DelPezzoDegreeTwo` ($d = 2$, PR #807): $B^{1 + \varepsilon}$
  for $d \in \{2, 3\}$; $d = 1$ is the sole remaining degree $1 \le d \le 9$ over $\mathbb{Q}$.

## Proof Plan (verified by argument and SymPy computation)

1. Weighted-primitive reduction (`gcd(u, v, x) = 1` automatic on the surface) and two
   affine weighted charts $v \ne 0$, $u \ne 0$ plus $y = 0$, $x = 0$, and base point $[0:0:1:1]$.
2. Uniform plane-curve bound `#(locus proj s p) <= X^{K + 5}` on $(a, b) = (u/v, x/v^2)$
   stratified by $(1, 2)$-weighted degree $w$:
   - $w = 1$ (smooth vertical elliptic fibres): uniform Weierstrass $O_\varepsilon(B^\varepsilon)$ bound
     at $\varepsilon = 1/4$ via explicit 2-descent and bounded-degree unramified field counting
     (attributed to `ClassGroupsAndFields` / Goel / Glas-Hochfilzer Prop 1.4).
   - $w = 2$ (non-exceptional quadratic sections): mod-$q$ Newton-Hensel square-root lifting
     with $q \in (X^{K+2}, X^{K+3}]$.
   - $w = 3$ and $w \ge 4$: weighted monomial determinant method in $\mathbb{Z}/q^L\mathbb{Z}$
     with Siegel `small_relation`, implicit Newton-Hensel lifting, and plane Bézout.
3. Weighted relative-Jacobian balance (`slope = X^{4K + 1}`) across three logarithmic charts
   `![b, c]`, `![a^3/c, b^3/c^2]`, `![a, c]` relative to $(da \wedge db)/c$, using `gcd(u,v,x)=1`
   and weighted 3-variable Nullstellensatz smoothness loss.
4. Concrete zero-excluded-subvariety diagonal-type surface
   $y^2 = x^3 - 432(u^6 + 31 u^4 v^2 + 31 u^2 v^4 + v^6)$: smooth over $\overline{\mathbb{Q}}$,
   $\Delta(u, v) > 0$ on $\mathbb{Q}^2 \setminus \{0\}$, infinitely many $\mathbb{Q}$-points
   (e.g. positive-rank fibre $[2:3]$ with $(192, 684)$), and zero $\mathbb{Q}$-rational $(-1)$-curves
   via `fermatLastTheoremThree` at $[1:0], [0:1], [1:1], [1:-1]$.
