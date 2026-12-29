# Rational Polytope Projection Areas in Dimension Four

## Problem Statement and Prior Art

In *Realizations of homology classes and projection areas* (`arXiv:2505.08881v2`, June 14, 2025,
Section 1, p. 4; see also J. Huh, *Volume polynomials*, `arXiv:2601.13249v4`, June 4, 2026,
Section 1, Example 1.2, p. 2), Daoji Huang, June Huh, Mateusz Michałek, Botong Wang, and Shouda
Wang studied the map assigning to each convex body $A \subseteq \mathbb{R}^4$ the sextuple
$$A \wedge A = (p_{12}, p_{13}, p_{14}, p_{23}, p_{24}, p_{34}) \in \bigwedge^2 \mathbb{R}^4$$
of normalized areas ($2$ times 2-dimensional Lebesgue measure, so $[0, 1]^2$ has normalized area
$2$) of the six coordinate projections $\pi_{ij} : \mathbb{R}^4 \to \mathbb{R}^2$ orthogonal to
$\mathbf{e}_i$ and $\mathbf{e}_j$. Denoting by $\Delta(\mathbb{T}_2) \subseteq \bigwedge^2
\mathbb{R}^4$ the cone of entrywise nonnegative sextuples for which
$$\sqrt{p_{12} p_{34}}, \qquad \sqrt{p_{13} p_{24}}, \qquad \sqrt{p_{14} p_{23}}$$
satisfy the triangle inequalities (equivalently, the hollow symmetric $4 \times 4$ matrix
$L(\mathbf{p})$ with off-diagonal entries $p_{ij}$ has at most one positive eigenvalue), and by
$\Delta(\mathbb{T}_2)^\circ$ its interior where all six entries are positive and all three triangle
inequalities are strict, Huang, Huh, Michałek, Wang, and Wang proved:

* Theorem 1.3 of `arXiv:2505.08881v2`: $\Delta(\mathbb{T}_2) = \{A \wedge A \mid A \text{ convex
  body in } \mathbb{R}^4\} = \{A \wedge A \mid A \text{ real convex polytope in } \mathbb{R}^4\}$.
* Theorem 1.5 of `arXiv:2505.08881v2`: $\Delta(\mathbb{T}_2) \cap \bigwedge^2 \mathbb{Q}^4 =
  \{A \wedge B \mid A, B \text{ rational polytopes in } \mathbb{R}^4\}$ (mixed projection areas of
  pairs of rational polytopes).

Immediately after Theorem 1.5 (`arXiv:2505.08881v2`, Section 1, p. 4), they formulated the
Rational Polytope Projection-Area Conjecture:
$$\Delta(\mathbb{T}_2) \cap \bigwedge^2 \mathbb{Q}^4 =
  \left\{A \wedge A \;\middle|\; A \text{ is a rational polytope in } \mathbb{R}^4\right\}.$$

Prior to this package, even the nondegenerate interior $\Delta(\mathbb{T}_2)^\circ \cap \bigwedge^2
\mathbb{Q}^4$ was open: in `arXiv:2505.08881v2`, Lemma 3.4 symmetrization requires irrational
coordinate scalings over $\mathbb{R}$, and the 3-segment construction $x D_{12|34} + y D_{13|24} +
z D_{14|23}$ of Theorem 1.3 requires irrational square-root weights $x = \sqrt{u v / w}$ even for
symmetric rational vectors such as $(3, 3, 3, 3, 3, 3)$ or $(5, 4, 3, 3, 4, 5)$. Likewise, on
zero-entry and isosceles boundary faces, Lemma 3.2(2) only transports self-projection vectors
$A \wedge A$ across $\mathbb{Q}$-equivalence $(\lambda, c_1, c_2, c_3, c_4)$ when $\lambda c_1 c_2
c_3 c_4$ is a rational square. External literature and formalization checks conducted on
2026-12-29 across arXiv, OpenAlex, Hexagon Math, Zenodo, Palomar Registry, LeftToSolve, and
`google-deepmind/formal-conjectures` confirm zero prior resolution of the conjecture or its
interior case.

## Main Result (`Claim.hhmww_rational_polytope_projection_areas`)

This package specifies `Claim.hhmww_rational_polytope_projection_areas` in `Statement.lean`,
proving unconditionally:

1. **Exact rational polytope realizability on the interior, zero-entry boundary, and isosceles
   boundary:** For every $\mathbf{p} = (p_{12}, p_{13}, p_{14}, p_{23}, p_{24}, p_{34}) \in
   \mathbb{Q}^6$ lying in $\Delta(\mathbb{T}_2)^\circ$, or in $\Delta(\mathbb{T}_2)$ with at least
   one zero coordinate, or on the isosceles positive-entry degenerate-triangle locus of
   $\partial \Delta(\mathbb{T}_2)$ (where two of $p_{12} p_{34}, p_{13} p_{24}, p_{14} p_{23}$ are
   equal and positive and the third equals four times their common value), there exists a rational
   convex polytope $A = \operatorname{conv}(V) \subseteq \mathbb{R}^4$ ($\emptyset \neq V \subseteq
   \mathbb{Q}^4$ finite) such that $A \wedge A = \mathbf{p}$.
2. **Dense realizability across $\Delta(\mathbb{T}_2)$:** Every $\mathbf{q} \in
   \Delta(\mathbb{T}_2)$ lies in the topological closure in $\mathbb{R}^6$ of $\{A \wedge A \mid
   A \text{ rational polytope in } \mathbb{R}^4\}$.

## Complete Mathematical Proof

### 1. Cauchy-Binet Area Formula for Planar Zonogons and 9-Segment Triangular Linearization

For any vectors $\mathbf{g}_1, \dots, \mathbf{g}_m \in \mathbb{Q}^4$, the rational zonotope
$$Z = \sum_{r=1}^m [0, \mathbf{g}_r] = \operatorname{conv}\left\{\sum_{r \in S} \mathbf{g}_r
  \;\middle|\; S \subseteq \{1, \dots, m\}\right\}$$
is a rational convex polytope ($V \subseteq \mathbb{Q}^4$ finite nonempty, $|V| \le 2^m$). Its
projection onto the coordinate plane $(x_a, x_b)$ ($0 \le a < b \le 3$) is the planar zonogon
$\sum_{r=1}^m [0, (g_{r, a}, g_{r, b})]$, which decomposes by standard zonogon tiling (Shephard's
theorem) into $\binom{m}{2}$ interior-disjoint parallelograms (deleting degenerate zero-area tiles)
of Euclidean area $|g_{r, a} g_{s, b} - g_{r, b} g_{s, a}|$, hence normalized area
$$|\pi_{\widehat{ab}}(Z)| = 2 \sum_{1 \le r < s \le m}
  |g_{r, a} g_{s, b} - g_{r, b} g_{s, a}|.$$

Now consider the 9-segment zonotope $Z(d, x, u, e) \subseteq \mathbb{R}^4$ generated by three
diagonally scaled antipodal segments and six coordinate-plane correction segments:
$$\mathbf{g}_1 = (-d_0 x_1, -d_1 x_1, d_2 x_1, d_3 x_1), \quad
  \mathbf{g}_2 = (-d_0 x_2, d_1 x_2, -d_2 x_2, d_3 x_2), \quad
  \mathbf{g}_3 = (-d_0 x_3, d_1 x_3, d_2 x_3, -d_3 x_3),$$
$$\mathbf{s}_{01} = (u_{01}, -e, 0, 0), \qquad \mathbf{s}_{02} = (u_{02}, 0, -e, 0), \qquad
  \mathbf{s}_{03} = (u_{03}, 0, 0, -e),$$
$$\mathbf{s}_{12} = (0, u_{12}, -e, 0), \qquad \mathbf{s}_{13} = (0, u_{13}, 0, -e), \qquad
  \mathbf{s}_{23} = (0, 0, u_{23}, -e),$$
under the open cone condition $d_k > 0$, $x_m > 0$, $u_{ab} > 0$, $e > 0$, and $e / u_{ab} <
d_b / d_a$ for all $0 \le a < b \le 3$. Under $0 < e / u_{ab} < d_b / d_a$, the orientation of
every $2 \times 2$ determinant between the nine generators is fixed, yielding the exact polynomial
map $W(d, x; u; e) = Z(d, x, u, e) \wedge Z(d, x, u, e) \in \mathbb{R}^6$ with $S = x_1 + x_2 +
x_3$:

* $W_0$ (kept plane $(2, 3)$, i.e. $p_{12}$) depends **only** on $u_{23}$, and purely linearly:
  $$W_0 = 4 d_2 d_3 (x_1 x_2 + x_1 x_3) + 2 d_2 e (3 x_1 + x_2 + x_3) + 4 d_3 e S + 12 e^2
    + (2 d_3 S + 4 e) u_{23},$$
  with strictly positive $1 \times 1$ coefficient $J_1 = 2 d_3 S + 4 e > 0$.
* Given $u_{23}$, the pair $(W_1, W_2)$ (kept planes $(1, 3)$ and $(1, 2)$, i.e. $p_{13}, p_{14}$)
  depends **only** on $(u_{12}, u_{13})$, and purely **linearly** because $u_{12}$ and $u_{13}$
  both reside in coordinate $1$ (so no $u_{12} u_{13}$ minor exists):
  $$J_2 = \begin{pmatrix} 2 d_3 S + 6 e & 2 d_3 S + 4 e \\
    2 d_2 S + 2 e + 2 u_{23} & 2 d_2 S + 4 e + 2 u_{23} \end{pmatrix}, \qquad
    \det(J_2) = 4 e (d_2 S + d_3 S + 3 e + u_{23}) > 0.$$
* Given $(u_{23}, u_{12}, u_{13})$, the triple $(W_3, W_4, W_5)$ (kept planes $(0, 3)$, $(0, 2)$,
  $(0, 1)$, i.e. $p_{23}, p_{24}, p_{34}$) depends **only** on $(u_{01}, u_{02}, u_{03})$, and
  purely **linearly** because $u_{01}, u_{02}, u_{03}$ all reside in coordinate $0$:
  $$J_3 = \begin{pmatrix}
    2 d_3 S + 6 e & 2 d_3 S + 6 e & 2 d_3 S + 4 e \\
    2 d_2 S + 4 e + 2 u_{23} & 2 d_2 S + 2 e + 2 u_{23} & 2 d_2 S + 4 e + 2 u_{23} \\
    2 d_1 S + 2(u_{12}+u_{13}) & 2 d_1 S + 2 e + 2(u_{12}+u_{13}) &
      2 d_1 S + 2 e + 2(u_{12}+u_{13})
  \end{pmatrix},$$
  with $\det(J_3) = -8 e^2 \bigl((d_1 + d_2 + d_3) S + 4 e + u_{12} + u_{13} + u_{23}\bigr) < 0$.

### 2. Elementary Zero-IFT Proof for Every Interior Point $\mathbf{p} \in \Delta(\mathbb{T}_2)^\circ \cap \mathbb{Q}^6$

For any $\mathbf{q} \in \Delta(\mathbb{T}_2)^\circ$ over $\mathbb{R}$, define $a = \sqrt{q_0 q_5}$,
$b = \sqrt{q_1 q_4}$, $c = \sqrt{q_2 q_3}$, and $\alpha = (a + b - c)/8 > 0$, $\beta = (a + c -
b)/8 > 0$, $\gamma = (b + c - a)/8 > 0$. The explicit closed-form algebraic map
$\Psi(\mathbf{q}) = (d_0, d_1, d_2, d_3, x_1, x_2, x_3) \in \mathbb{R}_{>0}^7$ given by
$$x_1 = \sqrt{\frac{\alpha \beta}{\gamma}}, \quad x_2 = \sqrt{\frac{\alpha \gamma}{\beta}}, \quad
  x_3 = \sqrt{\frac{\beta \gamma}{\alpha}},$$
$$r_{23} = \sqrt{\frac{q_0}{q_5}}, \quad r_{13} = \sqrt{\frac{q_1}{q_4}}, \quad
  r_{12} = \sqrt{\frac{q_2}{q_3}},$$
$$d_1 = \sqrt{\frac{r_{12} r_{13}}{r_{23}}}, \quad d_2 = \sqrt{\frac{r_{12} r_{23}}{r_{13}}},
  \quad d_3 = \sqrt{\frac{r_{13} r_{23}}{r_{12}}}, \quad d_0 = \frac{q_5}{a d_1}$$
satisfies $W(\Psi(\mathbf{q}); \mathbf{0}; 0) = \mathbf{q}$ identically and is continuous (and
locally Lipschitz) on $\Delta(\mathbb{T}_2)^\circ$.

Fix $\mathbf{p} \in \Delta(\mathbb{T}_2)^\circ \cap \mathbb{Q}^6$, let $z^{(0)} = \Psi(\mathbf{p})$,
and fix $\kappa \in (0, \frac{1}{4} \min_{0 \le a < b \le 3} d_b^{(0)} / d_a^{(0)})$. For small
$\eta > 0$ and rational $e \in [\frac{1}{2} \kappa \eta, \kappa \eta] \cap \mathbb{Q}_{>0}$, define
two explicit closed-form Picard iterates (requiring no Implicit Function Theorem):
$$z^{(1)} = \Psi\bigl(\mathbf{p} - (W(z^{(0)}; \eta \mathbf{1}; e) - W(z^{(0)}; \mathbf{0}; 0))\bigr),$$
$$z^{(2)} = \Psi\bigl(\mathbf{p} - (W(z^{(1)}; \eta \mathbf{1}; e) - W(z^{(1)}; \mathbf{0}; 0))\bigr).$$
Because $z \mapsto W(z; \eta \mathbf{1}; e) - W(z; \mathbf{0}; 0)$ has Lipschitz constant $O(\eta)$,
we have $\|z^{(1)} - z^{(0)}\| = O(\eta)$, $\|z^{(2)} - z^{(1)}\| = O(\eta^2)$, and hence
$$\|W(z^{(2)}; \eta \mathbf{1}; e) - \mathbf{p}\| = O(\eta^3).$$
On the other hand, solving the triangular linear system $W(z; u; e) = \mathbf{p}$ sequentially via
$J_1^{-1}$, $J_2^{-1}$, and $J_3^{-1}$ has operator norm $O(e^{-1}) = O(\eta^{-1})$ (since
$\det(J_2) = \Theta(e)$ with $O(1)$ cofactors, and $\det(J_3) = \Theta(e^2)$ with $O(e)$ cofactors
because subtracting column 3 from columns 1 and 2 of $J_3$ yields entries in $\{-2e, 0, 2e\}$).
Therefore the unique real triangular solution $u(z^{(2)}, e)$ satisfies
$$\|u(z^{(2)}, e) - \eta \mathbf{1}\| = O(\eta^{-1}) \cdot O(\eta^3) = O(\eta^2).$$
Fixing $\eta > 0$ small enough that $\|u(z^{(2)}, e) - \eta \mathbf{1}\|_\infty \le \eta / 4$,
every component satisfies $u_{ab}(z^{(2)}, e) \ge \frac{3}{4} \eta > 0$ and $e / u_{ab}(z^{(2)}, e)
\le \frac{4}{3} \kappa < d_b^{(2)} / d_a^{(2)}$. By continuity of the rational Cramer formulas in
$z \in \mathbb{R}_{>0}^7$ and density of $\mathbb{Q}_{>0}^7$ in $\mathbb{R}_{>0}^7$, choosing any
rational tuple $z = (d_0, d_1, d_2, d_3, x_1, x_2, x_3) \in \mathbb{Q}_{>0}^7$ sufficiently close
to $z^{(2)}$ produces rational lengths $u = (u_{01}, u_{02}, u_{03}, u_{12}, u_{13}, u_{23}) \in
\mathbb{Q}_{>0}^6$ satisfying $0 < e / u_{ab} < d_b / d_a$ and $Z(d, x, u, e) \wedge Z(d, x, u, e)
= W(z; u; e) = \mathbf{p}$.

### 3. Zero-Entry Boundary Faces and Isosceles Positive-Entry Boundary Rays

First note two general rational invariance operations on $\{A \wedge A \mid A \text{ rational
polytope in } \mathbb{R}^4\}$:
* **Coordinate permutations ($S_4$):** permuting coordinates of $\mathbb{R}^4$ permutes the six
  coordinate planes accordingly and maps rational polytopes to rational polytopes.
* **Diagonal rational scaling ($\mathbb{Q}_{>0}^4$):** for $(d_0, d_1, d_2, d_3) \in
  \mathbb{Q}_{>0}^4$, scaling $x \mapsto (d_0 x_0, d_1 x_1, d_2 x_2, d_3 x_3)$ maps rational
  polytopes to rational polytopes and multiplies the area on kept plane $(a, b)$ by $d_a d_b$.

**Zero-entry boundary ($\mathbf{p} \in \Delta(\mathbb{T}_2) \cap \mathbb{Q}^6$ with $\exists k,\;
p_k = 0$):**
* If $\mathbf{p} = \mathbf{0}$, the singleton rational polytope $A = \{\mathbf{0}\} =
  \operatorname{conv}\{\mathbf{0}\}$ satisfies $A \wedge A = \mathbf{0}$.
* If $\mathbf{p} \neq \mathbf{0}$ and all three opposite products $p_0 p_5 = p_1 p_4 = p_2 p_3 = 0$,
  the nonempty support of $\mathbf{p}$ contains no two disjoint coordinate pairs on $\{1, 2, 3, 4\}$,
  so up to $S_4$ permutation it has support size 1 ($\{(1, 2)\}$), size 2 ($\{(1, 2), (1, 3)\}$),
  size 3 triangle ($\{(1, 2), (1, 3), (2, 3)\}$), or size 3 star ($\{(1, 2), (1, 3), (1, 4)\}$).
  By diagonal rational scaling, these reduce immediately to $(\mu, 0, 0, 0, 0, 0)$, $(\mu, \mu, 0,
  0, 0, 0)$, $(\mu, \mu, 0, \mu, 0, 0)$, and $(\mu, \mu, \mu, 0, 0, 0)$ for arbitrary $\mu \in
  \mathbb{Q}_{>0}$, realized respectively by:
  - $\operatorname{conv}(\mathbf{0}, \mu \mathbf{e}_2, \mathbf{e}_3)$,
  - $\operatorname{conv}(\mathbf{0}, \mathbf{e}_1 + \mathbf{e}_2, \mu \mathbf{e}_3)$,
  - $\operatorname{conv}(\mathbf{0}, \mathbf{e}_0 + \mathbf{e}_1 + \mathbf{e}_2, \mu \mathbf{e}_3)$,
  - the 4-segment rational zonotope $[0, a \mathbf{e}_1] + [0, a \mathbf{e}_2] + [0, a \mathbf{e}_3]
    + [0, b(\mathbf{e}_1 + \mathbf{e}_2 + \mathbf{e}_3)]$ with any rational $a > 0$ satisfying
    $2 a^2 < \mu$ and $b = (\mu - 2 a^2) / (4 a) \in \mathbb{Q}_{>0}$ (each nonzero projection has
    normalized area $2 a^2 + 4 a b = \mu$).
* If $\mathbf{p}$ has a zero entry while at least one opposite product is positive, up to $S_4$
  permutation $p_5 = 0$ and the triangle inequality forces $p_1 p_4 = p_2 p_3 > 0$.
  - When $p_0 = 0$, diagonal scaling $(p_3, p_1, p_2 / p_1, 1) \in \mathbb{Q}_{>0}^4$ applied to
    $\operatorname{conv}(\mathbf{0}, \mathbf{e}_0 + \mathbf{e}_1, \mathbf{e}_2 + \mathbf{e}_3)$
    (which realizes $(0, 1, 1, 1, 1, 0)$) yields $(0, p_1, p_2, p_3, p_4, 0)$ directly because
    $p_3 (p_2 / p_1) = p_4$.
  - When $p_0 > 0$, setting $\mu = p_0 p_1 / p_2 \in \mathbb{Q}_{>0}$ and applying diagonal scaling
    $(p_4 / p_0, p_2 / p_0, p_2 / p_1, 1) \in \mathbb{Q}_{>0}^4$ to the 4-segment rational zonotope
    $[0, a(\mathbf{e}_0 + \mathbf{e}_1)] + [0, a \mathbf{e}_2] + [0, a \mathbf{e}_3] +
    [0, b(\mathbf{e}_0 + \mathbf{e}_1 + \mathbf{e}_2 + \mathbf{e}_3)]$ ($2 a^2 < \mu$,
    $b = (\mu - 2 a^2)/(4 a)$, which realizes $(\mu, \mu, \mu, \mu, \mu, 0)$) yields
    $(p_0, p_1, p_2, p_3, p_4, 0)$ identically.

**Isosceles positive-entry boundary (`IsIsoscelesBoundaryT2`):**
Up to $S_4$ permutation, $p_k > 0$ for all $k$, $p_1 p_4 = p_2 p_3$, and $p_0 p_5 = 4 p_1 p_4$.
Consider the 3-parameter 16-vertex asymmetric rational polytope family $A(p, q, r) =
\operatorname{conv}\{V_0, \dots, V_{15}\} \subseteq \mathbb{R}^4$ extending Proposition 4.1 of
`arXiv:2505.08881v2` across the full 3-dimensional shape space of facet offsets on the 16 rays of
Lemma 4.4 ($2 p \ge 0$, $2 p + q - r \ge 0$, $2 p - q \ge 0$, $2 p - r \ge 0$, $q \ge 0$,
$q - r \ge 0$):
$$V_0 = \left(\frac{r}{2}, -q + \frac{r}{2}, p - \frac{r}{2}, p - q - \frac{r}{2}\right), \quad
  V_1 = \left(-p + \frac{r}{2}, -p + \frac{r}{2}, -\frac{r}{2}, -\frac{r}{2}\right),$$
$$V_2 = (0, 0, -p, -p), \qquad
  V_3 = \left(-p + \frac{r}{2}, p - q + \frac{r}{2}, -\frac{r}{2}, -\frac{r}{2}\right),$$
$$V_4 = \left(-p + \frac{q}{2}, p - \frac{q}{2}, -\frac{q}{2}, -\frac{q}{2}\right), \qquad
  V_5 = (0, 0, -p, p - q),$$
$$V_6 = \left(\frac{r - q}{2}, \frac{r - q}{2}, -p + \frac{q - r}{2}, p - \frac{q + r}{2}\right),
  \quad
  V_7 = \left(\frac{r - q}{2}, \frac{r - q}{2}, p - \frac{q + r}{2}, p - \frac{q + r}{2}\right),$$
$$V_8 = \left(p - \frac{q}{2}, p - \frac{q}{2}, -\frac{q}{2}, -\frac{q}{2}\right), \qquad
  V_9 = (p, p - q, 0, -q),$$
$$V_{10} = (p, -p, 0, -q), \qquad
  V_{11} = \left(\frac{q}{2}, -\frac{q}{2}, p - \frac{q}{2}, -p - \frac{q}{2}\right),$$
$$V_{12} = \left(\frac{q}{2}, -\frac{q}{2}, -p + \frac{q}{2}, -p - \frac{q}{2}\right), \quad
  V_{13} = \left(-p + \frac{q + r}{2}, -p + \frac{r - q}{2}, \frac{q - r}{2},
    -\frac{q + r}{2}\right),$$
$$V_{14} = \left(p + \frac{r - q}{2}, -p + \frac{r - q}{2}, \frac{q - r}{2},
    -\frac{q + r}{2}\right), \quad
  V_{15} = \left(\frac{r}{2}, -q + \frac{r}{2}, p - \frac{r}{2}, -p - \frac{r}{2}\right).$$
Direct planar polygon evaluation gives
$$A(p, q, r) \wedge A(p, q, r) = \bigl(8 p^2 - 4 p r - q^2 + q r,\; 2 p (2 p - r),\;
  (2 p - q)(2 p + q - r),\; (2 p - q)(2 p + q - r),\; 2 p (2 p - r),\;
  8 p^2 - 4 p r - q^2 + q r\bigr).$$
(Remark: for $q > 0$, this family also realizes scalene non-square boundary points $(s + 1, s, 1, 1,
s, s + 1)$ whenever the genus-1 curve $W^2 = Y^4 + (2 - 4 s) Y^2 + 1$ admits a chamber rational
point, such as $s = 3/2$ at $(p, q, r) = (3/4, 1, 1/2)$.) Setting $q = 0$, for any $\mu \in
\mathbb{Q}_{>0}$ we pick rational $p_0 > 0$ with $4 p_0^2 \le \mu$ (e.g. $p_0 = \min(1, \mu)/4$) and
$r_0 = 2 p_0 - \mu / (2 p_0) \le 0$, satisfying all chamber inequalities and giving $A(p_0, 0, r_0)
\wedge A(p_0, 0, r_0) = (2 \mu, \mu, \mu, \mu, \mu, 2 \mu)$. Finally, setting $\mu = p_0^{\mathrm{in}}
p_1^{\mathrm{in}} / (2 p_2^{\mathrm{in}}) \in \mathbb{Q}_{>0}$ and applying diagonal rational
scaling $(2 p_2^{\mathrm{in}} p_3^{\mathrm{in}} / (p_0^{\mathrm{in}} p_1^{\mathrm{in}}),\;
2 p_2^{\mathrm{in}} / p_0^{\mathrm{in}},\; p_2^{\mathrm{in}} / p_1^{\mathrm{in}},\; 1) \in
\mathbb{Q}_{>0}^4$ realizes every isosceles boundary vector $\mathbf{p}^{\mathrm{in}}$.

### 4. Dense Realizability (`Δ(𝕋₂) ⊆ closure {A ∧ A | IsRationalPolytope4 A}`)

Let $\mathbf{q} \in \Delta(\mathbb{T}_2)$:
* If $\forall k,\; q_k > 0$: either $\mathbf{q} \in \Delta(\mathbb{T}_2)^\circ$, or one of the three
  triangle inequalities is an equality (say $\sqrt{q_0 q_5} = \sqrt{q_1 q_4} + \sqrt{q_2 q_3} >
  \max(\sqrt{q_1 q_4}, \sqrt{q_2 q_3})$), in which case replacing $q_0$ by $(1 - \varepsilon) q_0$
  for small $\varepsilon \in (0, 1)$ moves $\mathbf{q}$ into the open set
  $\Delta(\mathbb{T}_2)^\circ$. Since $\mathbb{Q}^6$ is dense in $\mathbb{R}^6$,
  $\Delta(\mathbb{T}_2)^\circ \cap \mathbb{Q}^6$ is dense in $\Delta(\mathbb{T}_2)^\circ$, hence
  $\mathbf{q}$ lies in the closure of rational-polytope projection vectors.
* If $\exists k,\; q_k = 0$: either all three products $q_0 q_5 = q_1 q_4 = q_2 q_3 = 0$ (approximated
  by rational vectors preserving the zero coordinates of $\mathbf{q}$, which stay in
  $\Delta(\mathbb{T}_2)$ with a zero entry), or one product vanishes while the other two are equal
  and positive (say $q_5 = 0$ and $q_1 q_4 = q_2 q_3 > 0$, approximated by rational
  $p_0^{(n)}, p_1^{(n)}, p_2^{(n)}, p_3^{(n)}$ with $p_5^{(n)} = 0$ and $p_4^{(n)} =
  p_2^{(n)} p_3^{(n)} / p_1^{(n)} \in \mathbb{Q}_{>0}$).

## Lean 4 Implementation Blueprint for `Solution.lean`

1. `TruthMines/Results/RationalPolytopeProjectionAreas/PolygonArea.lean`:
   * Prove coordinate-permutation and positive diagonal rational scaling rules for
     `IsRationalPolytope4` and `normPlaneProjArea` using `MeasureTheory.Measure.addHaar_smul` /
     product Lebesgue scaling on `ℝ × ℝ`.
   * Prove the exact area formula for convex polygons in `ℝ × ℝ` given in cyclic vertex order
     (fan triangulation into interior-disjoint triangles `convexHull ℝ {v₀, vₖ, vₖ₊₁}` of
     normalized area `|(vₖ - v₀) × (vₖ₊₁ - v₀)|`), and deduce the planar zonogon area formula for
     slope-ordered rational generators.
2. `TruthMines/Results/RationalPolytopeProjectionAreas/InteriorZonotope.lean`:
   * Formalize the 9-segment rational zonotope `Z(d, x, u, e)` as `convexHull ℝ` of its `2^9`
     subset-sum vertices in `ℚ⁴`, verify slope ordering under `0 < e / u_{ab} < d_b / d_a`, and
     derive the polynomial expression `W(d, x; u; e)` together with the triangular rational Cramer
     inverse `u(d, x, e; p)`.
   * Formalize the closed-form seed `Ψ` and the 2-step Picard estimate (or direct continuity of the
     triangular solver near `z^{(2)}`) plus `Rat.denseRange_cast` to conclude interior realizability.
3. `TruthMines/Results/RationalPolytopeProjectionAreas/BoundaryRealizations.lean`:
   * Formalize the zero-entry cases (`{0}`, the three explicit rational triangles, and the 4-segment
     zonotopes) and the `q = 0` specialization `A(p₀, 0, r₀)` of the 16-vertex rational polytope
     family via `PolygonArea.lean`, closing zero-entry and isosceles boundary realizability.
4. `TruthMines/Results/RationalPolytopeProjectionAreas/ClosureDensity.lean`:
   * Formalize the two-case approximation argument (`∀ k, 0 < q k` via `(1 - ε) q_m`, and
     `∃ k, q k = 0` via exact zero-pattern / rank-1 rational approximants) to deduce the closure
     inclusion from Part 1.
5. `TruthMines/Results/RationalPolytopeProjectionAreas/Solution.lean`:
   * Assemble `public theorem hhmww_rational_polytope_projection_areas :
     Claim.hhmww_rational_polytope_projection_areas`.
