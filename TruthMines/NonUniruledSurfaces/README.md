# Rational points off the lines on smooth non-uniruled surfaces in $\mathbb{P}^3$

Every smooth projective surface $X \subset \mathbb{P}^3$ of degree $d \ge 4$ over $\mathbb{Q}$ is non-uniruled ($K_X \cong \mathcal{O}_X(d - 4)$ is trivial for quartic K3 surfaces $d = 4$ and ample of general type for $d \ge 5$). For such a surface $F = 0$ with integer coefficients, let $N_F(B)$ count rational points of height at most $B$ lying on no rational line contained in the surface. We prove unconditionally that for every $\varepsilon > 0$,

$$
N_F(B) \ll_{F, \varepsilon} B^{1 + \varepsilon}.
$$

This exponent $1$ is sharp up to $B^\varepsilon$ over the class of smooth degree-$d$ surfaces in $\mathbb{P}^3$, since a smooth degree-$d$ surface can contain a rational conic (contributing $\gg B$ non-collinear rational points of height $\le B$).

## Main formalized theorems

1. **[`offLines_upper`](CanonicalBalance.lean)** — For every $d \ge 4$, every homogeneous form $F \in \mathbb{Z}[X_0, X_1, X_2, X_3]$ of degree $d$ whose projective hypersurface is smooth over $\overline{\mathbb{Q}}$ ([`Smooth`](../CubicSurfaces/Smooth.lean)), and every $\varepsilon > 0$, there exists $C > 0$ such that any finite set $s$ of pairwise non-proportional nonzero integral points $x \in \mathbb{Z}^4$ with $\max_i |x_i| \le B$, $F(x) = 0$, and [`OffLines F x`](../CubicSurfaces/OffLines.lean) satisfies

   $$
   \#s \le C \, B^{1 + \varepsilon}.
   $$

2. **[`diagonal_nontrivial_upper`](Diagonal.lean)** — For every $d \ge 4$, every four nonzero integer weights $a_0, a_1, a_2, a_3 \in \mathbb{Z} \setminus \{0\}$, and every $\varepsilon > 0$, pairwise non-proportional integral solutions $x \in [-B, B]^4$ to

   $$
   a_0 x_0^d + a_1 x_1^d + a_2 x_2^d + a_3 x_3^d = 0
   $$

   satisfying Salberger's non-degeneracy condition $a_0 x_0^d + a_j x_j^d \ne 0$ for $j \in \{1, 2, 3\}$ satisfy $\#s \le C \, B^{1 + \varepsilon}$ unconditionally.

3. **[`equal_sums_of_fourth_powers`](Diagonal.lean)** — Counting all ordered positive integer quadruples (allowing arbitrary common divisor $\gcd(x_0, x_1, x_2, x_3)$),

   $$
   \#\{1 \le x_0, x_1, x_2, x_3 \le B : x_0^4 + x_1^4 = x_2^4 + x_3^4,\ x_0 \ne x_2,\ x_0 \ne x_3\}
   \ll_\varepsilon B^{1 + \varepsilon}.
   $$

   Because integer multiples $(k \cdot 59, k \cdot 158, k \cdot 133, k \cdot 134)$ of Euler's primitive solution $59^4 + 158^4 = 133^4 + 134^4 = 635318657$ produce $\ge \lfloor B / 158 \rfloor$ distinct quadruples, the asymptotic growth exponent $1$ is optimal.

## Comparison with existing bounds and model scope

* **Unconditional determinant-method record (Salberger 2023)**:
  [P. Salberger, *Counting rational points on projective varieties*, Proc. London Math. Soc. (3) 126(4) (2023), 1092–1133](https://doi.org/10.1112/plms.12508), Theorem 0.5 / Corollary 6.4 proves $N(X'; B) = O_d(B^{3/\sqrt{d}} (\log B)^4 + B)$ off all lines on any smooth degree-$d$ surface $X \subset \mathbb{P}^3$ over $\mathbb{Q}$, and Corollary 0.7 / Corollary 6.5 proves $n_{a, d}(B) = O_d(B^{3/\sqrt{d}} (\log B)^4 + 1)$ for primitive non-degenerate solutions to $a_0 x_0^d + a_1 x_1^d + a_2 x_2^d + a_3 x_3^d = 0$. Notice $3/\sqrt{d} > 1$ for all $4 \le d \le 8$ (specifically $B^{3/2} (\log B)^4$ for smooth quartic K3 surfaces $d = 4$, and $B^{3/\sqrt{5}} (\log B)^4 \approx B^{1.3416}$ at $d = 5$).
* **Conditional Rank-Hypothesis record (Andreaus 2026)**:
  [L. Andreaus, *Counting rational points on non-uniruled surfaces*, arXiv:2511.07060v3](https://arxiv.org/abs/2511.07060v3), Theorem 1.3 proves $N_{X'}(B) \ll_{K, d, \varepsilon} B^{4/3 + \varepsilon}$ for smooth surfaces $X \subseteq \mathbb{P}^3$ of degree $d \ge 4$ **conditionally** on the Rank Hypothesis $r_A = o(\log N_A)$ for Abelian varieties of bounded dimension (improving $3/\sqrt{d}$ conditionally for $d \in \{4, 5\}$).
* **Sums of two fourth powers (Hooley 1999)**:
  [C. Hooley, *On Hypothesis K for biquadrates*, Proc. Indian Acad. Sci. Math. Sci. 109(4) (1999), 333–343](https://www.ias.ac.in/article/fulltext/pmsc/109/04/0333-0343) proved by sieve methods that the number of integers $\le x = B^4$ representable as a sum of two fourth powers in essentially more than one way is $O(x^{5/12 + \varepsilon}) = O(B^{5/3 + \varepsilon})$, superseded for primitive solutions by Salberger's $O(B^{3/2} (\log B)^4)$ and lowered here unconditionally to $O_\varepsilon(B^{1 + \varepsilon})$ even counting all non-primitive multiples and ordered entries.
* **Model & uniformity distinctions**:
  1. **Surface-dependent ineffective constant**: Salberger's Theorem 0.5 / Corollary 6.4 and Andreaus's conditional Theorem 1.3 give implied constants depending only on the degree $d$ (uniform across all smooth degree-$d$ surfaces in $\mathbb{P}^3$). Because [`few_of_limits_deg`](CanonicalBalance.lean) passes to an ultrafilter generic limit and invokes [`Smooth.loss`](../CubicSurfaces/Smooth.lean) (Nullstellensatz gradient lower bound), our constant $C = C(F, \varepsilon)$ depends on the individual surface $F$ (respectively on $(a, d, \varepsilon)$ in [`diagonal_nontrivial_upper`](Diagonal.lean)) and is ineffective.
  2. **Rational lines vs. geometric lines**: [`OffLines F x`](../CubicSurfaces/OffLines.lean) excludes only $\mathbb{Q}$-rational lines on $F = 0$, whereas Salberger's $X'$ removes all $\overline{\mathbb{Q}}$-lines on $X$. Since removing fewer lines enlarges the counted point set, an upper bound off $\mathbb{Q}$-rational lines immediately bounds points off all $\overline{\mathbb{Q}}$-lines as well.
  3. **Smoothness predicate**: In characteristic zero, Euler's identity $d \cdot F = \sum_{j=0}^3 X_j \frac{\partial F}{\partial X_j}$ ensures that vanishing of all four partial derivatives at $x \in \overline{\mathbb{Q}}^4 \setminus \{0\}$ automatically forces $F(x) = 0$, so [`Smooth F`](../CubicSurfaces/Smooth.lean) coincides with standard projective smoothness of $\{F = 0\} \subset \mathbb{P}^3_{\overline{\mathbb{Q}}}$ for every $d \ge 1$.

## Canonical zero-height-loss mechanism for $d \ge 4$

This directory builds directly on [`TruthMines.CubicSurfaces`](../CubicSurfaces/README.md) and the Apache-2.0 Arithmetic Tensor Geometry relative Jacobian engine in [`TruthMines.Core.NumberTheory.Vojta.Unbounded.RelativeJacobian`](../Core/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean) ([`NOTICE`](../Core/NOTICE)).

1. **Degree-$d$ auxiliary plane-curve bound ([`CurveBound.lean`](CurveBound.lean))**:
   Generalizing the auxiliary plane-curve step from $d = 3$ to arbitrary $d \ge 1$, [`collinear_card_deg`](CurveBound.lean) and [`projection_card_deg`](CurveBound.lean) bound collinear off-line fibers and vertical projection fibers by $d$, yielding `#(locus proj s p) ≤ X^(K + 3)` uniformly in the coefficients of any irreducible plane curve $p$ of degree $\le c$ ([`curve_bound_deg`](CurveBound.lean)).
2. **Eliminating the $-m K \log X$ height loss when $K_X = \mathcal{O}_X(d - 4)$ is effective ([`CanonicalBalance.lean`](CanonicalBalance.lean))**:
   For an integral chart point $x \in \mathbb{Z}^4$ with $x_3 \ne 0$ and affine frame $u = (x_0/x_3, x_1/x_3, x_2/x_3, 1)$, normalize at any place $v$ of $\mathbb{Q}$ (Archimedean or finite!) by choosing $i$ maximizing $|x_i|_v$ and setting $t = x_3 / x_i$. Because $|x_3|_v \le |x_i|_v$, we have

   $$
   |t|_v \le 1 \quad \text{at every place } v \text{ of } \mathbb{Q},
   $$

   while $t u = (x_0/x_i, \dots, x_3/x_i)$ lies in the unit $v$-box with $|(t u)_i|_v = 1$ ([`normalize_unit`](CanonicalBalance.lean)). By homogeneity of degree $d - 1$ of $\nabla F$, the Nullstellensatz gradient bound gives a coordinate $k$ with

   $$
   e^{-E(v)} \le |(\nabla F)(t u)_k|_v = |t^{d - 1} g_k|_v = |t|_v^{d - 4} \cdot |t \cdot (t^2 g_k)|_v.
   $$

   In the cubic case $d = 3$ ($K_X = \mathcal{O}_X(-1)$), the missing factor $|t|_v^{-1}$ can be as large as $B = X^K$ at $v = \infty$, creating a global height loss $-m K \log X$ that forces an iterated multi-prime sieve ($n = r + 1$ primes). Whenever $d \ge 4$, $|t|_v^{d - 4} \le 1$ at **every** place $v$, so $e^{-E(v)} \le |t \cdot (t^2 g_k)|_v$ holds with **zero height-dependent loss** ([`ordinary_bound_ge_four`](CanonicalBalance.lean)).
3. **Collapse to a single prime**:
   With zero height loss, the global product-formula Jacobian inequality ([`balance_bound_ge_four`](CanonicalBalance.lean)) simplifies to

   $$
   (m - 2) \log M - \log T - m \, \overline{E} \le \log X.
   $$

   Taking **a single prime** ($n = 1$, `budget 1 = 6`), $m = 12$ points, $\ell = r + 5$, and $K = 5 r$ gives $(m - 2) \ell = 10 r + 50 > (10 r + 1) + 1 = \log_X T + 1$, contradicting large $X$ in [`single_prime_few`](CanonicalBalance.lean), while $\operatorname{stock}(\ell, 1) / K = 5(r + 7)/(5 r) = 1 + 7/r \to 1$.
4. **Iterated polynomial derivative & Vandermonde elimination on diagonal degree-$d$ surfaces ([`Diagonal.lean`](Diagonal.lean))**:
   In [`diagonalForm_offLines`](Diagonal.lean), restricting $a_0 X_0^d + a_1 X_1^d + a_2 X_2^d + a_3 X_3^d$ to a hypothetical rational line $t \mapsto x + t v$ produces a univariate polynomial vanishing identically on $\mathbb{Q}$. Differentiating $0, 1, 2, 3$ times at $t = 0$ via [`lineSum_step`](Diagonal.lean) yields four power-sum relations of degrees $0, 1, 2, 3$ in the ratios $\alpha_i = v_i / x_i$ weighted by $A_i = a_i x_i^d$, and three-/four-point Vandermonde elimination ([`three_weights`](Diagonal.lean), [`four_weights`](Diagonal.lean)) forces $v = c x$ whenever $a_0 x_0^d + a_j x_j^d \ne 0$ ($j = 1, 2, 3$), covering both points with all four coordinates nonzero and points with a single zero coordinate.

Build and verify the entire module chain via:

```bash
lake build TruthMines.NonUniruledSurfaces.Diagonal
```
