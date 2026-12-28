# Campana points off the rational flex tangent lines on smooth plane cubic orbifolds

Let $F \in \mathbb Z[X_0, X_1, X_2]$ be a homogeneous cubic form whose projective zero locus
$D_F = \{F = 0\} \subset \mathbb P^2_{\overline{\mathbb Q}}$ is smooth, and let $m \in \{2, 3\}$.
The pair $(\mathbb P^2_{\mathbb Q}, (1 - \frac{1}{m}) D_F)$ is a non-toric klt log-Fano
Campana orbifold with log-anticanonical class

$$
-\bigl(K_{\mathbb P^2} + (1 - \tfrac{1}{m}) D_F\bigr) = \mathcal O_{\mathbb P^2}\!\left(\frac{3}{m}\right).
$$

On the standard integral model $\mathbb P^2_{\mathbb Z}$, the Zariski closure
$\mathcal D_F \subset \mathbb P^2_{\mathbb Z}$ of the generic divisor $D_F \subset \mathbb P^2_{\mathbb Q}$
([Pieropan, Smeets, Tanimoto, and Várilly-Alvarado, §3.2, Definition 3.4](https://arxiv.org/abs/1908.10263))
is defined by a **primitive** integral homogeneous cubic form $F_0 \in \mathbb Z[X_0, X_1, X_2]$
(content $\gcd(\operatorname{coeffs}(F_0)) = 1$, removing vertical prime divisors over
$\operatorname{Spec} \mathbb Z$). For any primitive defining form $F_0$, Campana $\mathbb Z$-points
of $(\mathbb P^2_{\mathbb Z}, (1 - \frac{1}{m}) \mathcal D_{F_0})$ correspond to projective points
$[x_0 : x_1 : x_2] \in \mathbb P^2(\mathbb Q)$ represented by primitive integer triples
$(x_0, x_1, x_2) \in \mathbb Z^3$ ($\gcd(|x_0|, |x_1|, |x_2|) = 1$, uniquely determined up to sign)
for which $F_0(x_0, x_1, x_2)$ is **$m$-full** ($p \mid F_0(x) \implies p^m \mid F_0(x)$ for every
prime $p$, i.e. squareful for $m = 2$ and cubeful for $m = 3$). More generally, for *every*
smooth integral homogeneous ternary cubic form $F \in \mathbb Z[X_0, X_1, X_2]$ (without requiring
coefficient primitivity; scaling $F = c F_0$ tests $m$-fullness of $c F_0(x)$, and specializing to
primitive $F = F_0$ recovers the geometric Campana orbifold model), let $N_{U, F}(B)$ count
primitive $\mathbb P^2(\mathbb Q)$-points of naive projective height
$\max(|x_0|, |x_1|, |x_2|) \le B$ with $F(x_0, x_1, x_2)$ $m$-full lying outside the finite union
(at most $9$ geometric, at most $3$ $\mathbb Q$-rational) of $\mathbb Q$-rational flex tangent
lines of $D_F$. Then for every $\varepsilon > 0$,

$$
N_{U, F}(B) \ll_{F, \varepsilon} B^{3/m + \varepsilon}.
$$

* [`plane_cubic_campana_upper`](Balance.lean) establishes this bound unconditionally for every
  smooth integral homogeneous ternary cubic $F$ ([`SmoothCubic`](Model.lean), with no
  coefficient-primitivity hypothesis), each weight $m \in \{2, 3\}$ (the klt log-Fano weights
  $m \ge 2$ with $3/m \ge 1$; $(\mathbb P^2, (1 - \frac{1}{m}) D_F)$ is klt log-Fano for every
  integer $m \ge 2$), and every
  finite set of pairwise $\mathbb P^2(\mathbb Q)$-distinct ([`ProjectiveSeparatedP2`](Model.lean))
  primitive triples ([`IsPrimitiveP2`](Model.lean)) of height at most $B$ ([`SmallP2`](Model.lean))
  satisfying [`IsMFull`](Model.lean) and [`OffFlexLines`](Model.lean) (including boundary rational
  points with $F(x) = 0$, which contribute $O_{F, \varepsilon}(B^{1 + \varepsilon}) \le
  O_{F, \varepsilon}(B^{3/m + \varepsilon})$ by [`cubic_zero_locus_bound`](Model.lean)). Applied
  to a primitive defining form of $D_F$, this gives the conjectured log-Manin upper exponent
  $3/m + \varepsilon$ for Campana $\mathbb Z$-points on $(\mathbb P^2_{\mathbb Z}, (1 - \frac{1}{m}) \mathcal D_F)$.
* [`OffFlexLines`](Model.lean) excludes the $\mathbb Q$-rational lines
  $L = \{\sum_{i=0}^2 a_i x_i = 0\} \subset \mathbb P^2$ on which $F|_L = c \cdot \ell^3$ is a
  rational scalar multiple of the cube of a $\mathbb Q$-rational linear form
  ([`IsFlexLine`](Model.lean)). Whenever a primitive linear form $\ell$ on $L \cap \mathbb Z^3$
  gives $F|_L = c \cdot \ell^3$ with $m$-full $c \in \mathbb Z \setminus \{0\}$, such a line
  genuinely carries $\Theta(B^2) \gg B^{3/m}$ primitive points with $m$-full $F(x)$, so
  `OffFlexLines` contains all accumulating rational lines (and removes at most $9$ lines in total).
* [`diagCubic_campana_nonvacuous`](DiagonalCubic.lean) verifies joint satisfiability and
  non-vacuity on the primitive form $F_{\mathrm{diag}}(X_0, X_1, X_2) = X_0^3 + 2 X_1^3 + 4 X_2^3$
  ($\gcd(1, 2, 4) = 1$): $D_{F_{\mathrm{diag}}}$ is smooth over $\overline{\mathbb Q}$, has no
  $\mathbb Q$-rational points by $2$-adic descent ([`diagCubic_no_rat_zeros`](DiagonalCubic.lean))
  and therefore no $\mathbb Q$-rational flex tangent lines
  ([`diagCubic_offFlexLines`](DiagonalCubic.lean)), and admits the projectively distinct primitive
  Campana witnesses $[1 : 2 : 3]$ and $[-1 : -4 : 1]$ with $F_{\mathrm{diag}} = \pm 125 = \pm 5^3$
  (simultaneously $2$-full and $3$-full).

## Comparison with existing results

[Pieropan, Smeets, Tanimoto, and Várilly-Alvarado, Conjecture 1.1](https://arxiv.org/abs/1908.10263)
(*Proc. London Math. Soc.* **123**(1) (2021), 57–111; see also
[Chow, Loughran, Takloo-Bighash, and Tanimoto](https://arxiv.org/abs/2403.14433)) formulate log
Manin's conjecture for klt Campana orbifolds $(X, \Delta_{\mathbf m})$ whose set of Campana
points is **not thin**, predicting growth exponent $a(X, \Delta_{\mathbf m}) = 3 / m$ for
$(\mathbb P^2, (1 - \frac{1}{m}) D_F)$ away from its accumulating thin subset.
[`plane_cubic_campana_upper`](Balance.lean) establishes the conjectured upper exponent
$3 / m + \varepsilon$ ($3/2 + \varepsilon$ for $m = 2$ and $1 + \varepsilon$ for $m = 3$)
unconditionally, leaving a matching lower bound, non-thinness, the logarithmic power, and the
leading constant open (in particular, [`diagCubic_campana_nonvacuous`](DiagonalCubic.lean)
certifies joint satisfiability and non-vacuity only, not non-thinness of Campana points). The
bound is ineffective and the implied constant depends on $F$ and $\varepsilon$.

* **Prior Campana counting and qualitative results:** Quantitative height-counting asymptotics and
  log-Manin upper bounds for Campana points were previously established for equivariant
  compactifications of vector groups
  ([Pieropan, Smeets, Tanimoto, and Várilly-Alvarado](https://arxiv.org/abs/1908.10263)), split
  toric varieties ([Pieropan and Schindler](https://arxiv.org/abs/2001.09815)), norm-form and
  hyperplane/diagonal configurations in high dimension
  ([Browning and Yamagishi](https://arxiv.org/abs/1902.07782);
  [Streeter](https://arxiv.org/abs/2009.01106);
  [Balestrieri et al.](https://arxiv.org/abs/2302.08164)), singular quadric-bundle cubic
  hypersurfaces $x^3 - (y_1^2 + \cdots + y_{4k}^2) z = 0$
  ([Ito](https://arxiv.org/abs/2605.22371)), and dimension-$1$ orbifolds on $\mathbb P^1$ or
  linear equations in powerful/squarefull numbers
  ([Shute](https://arxiv.org/abs/2104.06966);
  [Browning and Verzobio](https://arxiv.org/abs/2608.24512);
  [Bernert and Diao](https://arxiv.org/pdf/2612.27163)). Separately, qualitative existence and
  approximation results are known for hyperplane boundaries via auxiliary diagonal covers
  ([Nakahara and Streeter](https://arxiv.org/abs/2010.12555), Theorem 1.3 and Corollary 1.4, on
  non-thinness) and for smooth split quadric boundaries on $\mathbb P^n$ ($n \ge 3$)
  ([Mitankin, Nakahara, and Streeter](https://arxiv.org/abs/2209.15582), Theorem 1.3, proving
  Campana weak approximation / nonemptiness and failure of Darmon approximation, rather than a
  counting asymptotic or log-Manin upper bound). None of these papers state a height-counting
  bound for smooth nonlinear boundary divisors of degree $\ge 3$ on $\mathbb P^2$.
* **Relation to uniform affine rational-point bounds ([Barreto and Price](https://hexagonmath.org/2612.02325v1))
  and direct Vojta methods:** Directly on $(\mathbb P^2, D_F)$ (or any product power
  $(\mathbb P^2, D_F)^k$), the log-canonical divisor
  $K_{\mathbb P^2} + D_F = \mathcal O(-3 + 3) = \mathcal O_{\mathbb P^2}$ is trivial (unlike
  $(\mathbb P^1, [0] + [1] + [\infty])^k$, where $K_{\mathbb P^1} + D = \mathcal O(+1) > 0$), so
  the truncated second main theorem
  ([OpenAI, *Vojta's conjecture and strong Bombieri–Lang*](https://math.mit.edu/~drew/vojta/))
  reduces to $O_F(1) \le N^{(1)}(D_F, x) + \varepsilon h(x) + C$ and gives no nontrivial
  constraint directly on $(\mathbb P^2, D_F)$. However, the exponent $O_{F, \varepsilon}(B^{3/m + \varepsilon})$
  for $m \in \{2, 3\}$ *does* follow on paper from the unrefereed preprint of
  [Barreto and Price](https://hexagonmath.org/2612.02325v1) (`hexagon:2612.02325v1`): applying
  their affine Theorem 1.3 (via hypothesis `(V)` from the empty-boundary truncated Vojta
  inequality) together with Lemmas 2.3 and 2.5 uniformly to the affine fibres $V_n : F(x) = n$
  (whose smooth cubic compactification $F(x) = n t^3$ satisfies $K + B = 0$, hence
  $a_{\log}^+(V_n) = 0$) yields $O_\varepsilon(B^\varepsilon)$ points per fibre outside a fixed
  projected $1$-dimensional locus in $\mathbb P^2$; Lemma 2.3 restricts degree-$1$ components to
  flex tangent lines, and Heath-Brown's determinant method / Theorem 3.1 bounds fixed curves of
  degree $\ge 2$ by $O_{F, \varepsilon}(B^{1 + \varepsilon})$, so summing over the
  $O_{F, \varepsilon}(B^{3/m + \varepsilon})$ $m$-full integers $|n| \ll_F B^3$ recovers
  $O_{F, \varepsilon}(B^{3/m + \varepsilon})$ for $m \in \{2, 3\}$. That preprint does not
  explicitly state this Campana counting theorem and relies on unformalized birational geometry
  (Hironaka resolution of singularities, HMX13 boundedness, and the minimal model program). The
  contribution of this module is the first complete, self-contained, kernel-checked Lean 4 proof
  of the $O_{F, \varepsilon}(B^{3/m + \varepsilon})$ upper bound, bypassing unformalized
  Hironaka/HMX13/MMP machinery via four-chart logarithmic boundary relative-Jacobian balance
  ([`Balance.lean`](Balance.lean)) together with its in-tree uniform elliptic-curve bounds in
  [`WeierstrassFibre/`](WeierstrassFibre/).

## Proof outline

1. **Campana chart decomposition and boundary zero locus ([`Model.lean`](Model.lean)).**
   Boundary points with $F(x) = 0$ satisfy [`cubic_zero_locus_bound`](Model.lean)
   ($O_{F, \varepsilon}(B^{1 + \varepsilon})$) via [`smoothCubic_no_line`](Model.lean) and
   mod-$q$ tangency. Strict points ($F(x) \ne 0$) are covered across the three coordinate
   permutations $e \in S_3$ by [`exists_chartCampana`](Model.lean) so that $x_2 \ne 0$
   ([`ChartCampana`](Model.lean)), embedding $(x_0, x_1, x_2)$ into
   [`SurfaceSieve.Point`](../../Core/NumberTheory/SurfaceSieve/ProjectiveTangent.lean) with slot
   `2` recording $F(x_0, x_1, x_2)$.
2. **Uniform plane-curve and rational-line Campana bounds ([`CurveBound.lean`](CurveBound.lean),
   [`WeierstrassFibre/`](WeierstrassFibre/)).** Write $B = X^{m K_0}$. For irreducible plane
   curves $p \in \mathbb Q[U, V]$ of degree $2 \le \deg p \le d$,
   [`plane_curve_ge_two_bound`](CurveBound.lean) bounds `#(locus proj s p) ≤ X^(m K₀ + 3) ≤
   X^(3 K₀ + 3)` directly on the projective coordinates. For $\deg p = 1$ (rational lines
   $L = \{\sum a_i x_i = 0\} \subset \mathbb P^2$), any line containing at most one projectively
   distinct point of height $\le B$ contributes $\le 1$ directly; whenever $L$ contains at least
   two non-proportional points of height $\le B$, 2D Lagrange–Gauss reduction
   ([`exists_shifted_line_basis`](CurveBound.lean)) constructs a shifted $\mathbb Z$-basis
   $(e_1, e_2)$ of $L \cap \mathbb Z^3$ with $\|e_1\|_\infty \le 8 B$, $\|e_2\|_\infty \le 2 B$,
   $c_3 = F(e_1) \ne 0$, and point coordinates $|u| \le 2 B$, $|v| \le 8 B$:
   * **Simple tangent lines ($\operatorname{Disc}(F|_L) = 0$, off flex lines):**
     [`simple_tangent_line_bound`](CurveBound.lean) uses `OffFlexLines` to show the Hessian
     leading coefficient of $F|_L$ is nonzero, factors $F|_L(u, v) = \ell_1(u, v)^2 \ell_2(u, v)$
     over $\mathbb Z$ with $\det(\ell_1, \ell_2) \ne 0$, and counts divisor pairs of $m$-full
     integers $|F(x)| \le C_F B^3$ to obtain $O_{F, \eta}(B^{3/m + \eta})$ uniformly in $L$.
   * **Transversal lines ($\operatorname{Disc}(F|_L) \ne 0$):**
     [`HalvingFieldRankBound.lean`](WeierstrassFibre/HalvingFieldRankBound.lean) establishes the
     sub-logarithmic Mordell–Weil rank bound [`elliptic_rank_le_rpow_conductor`](WeierstrassFibre/HalvingFieldRankBound.lean)
     ($\operatorname{rank} W(\mathbb Q) \le \varepsilon \log(\operatorname{rad} N_W) + C$),
     and [`UniformWeierstrassPoints.lean`](WeierstrassFibre/UniformWeierstrassPoints.lean) combines
     this with Arakelov canonical-height lower bounds to prove [`weierstrass_uniform_rational_points_le`](WeierstrassFibre/UniformWeierstrassPoints.lean)
     ($O_\theta(H^\theta)$ points of projective height `weierstrassProjectiveHeight P = H([x : y : 1]) ≤ H`
     uniformly across all smooth Weierstrass elliptic curves over $\mathbb Q$; see [`NOTICE`](NOTICE)
     for provenance). For $m = 3$, [`transversal_line_three_bound`](CurveBound.lean) decomposes
     $F(x) = e c^3$ ($O_F(B^{3/4})$ cubeful cores $e = \pm a^4 b^5$) and maps each fibre
     $\le 3$-to-$1$ via Cayley's syzygy $(X, Y) = (4 H_L / c^2, 4 J_L / c^3)$ into the Mordell
     curve $Y^2 = X^3 - 432 D_L e^2$, yielding $O_{F, \eta}(B^{3/4 + \eta}) \le
     O_{F, \eta}(B^{1 + \eta})$. For $m = 2$, [`transversal_line_two_bound`](CurveBound.lean)
     writes $F(x) = w^3 y_0^2$ and splits at $|w| = B^{1/5}$ between the Mordell syzygy
     ($|w| > B^{1/5}$, $|y_0| \ll_F B^{6/5}$) and the quadratic Weierstrass twist
     $(w z) Y_0^2 = F|_L(X_0, 1)$ ($|w| \le B^{1/5}$, $v = z t^2$, $|z| \le 8 B$), yielding
     $O_{F, \eta}(B^{6/5 + \eta}) \le O_{F, \eta}(B^{3/2 + \eta})$.
3. **Four-chart logarithmic boundary relative-Jacobian balance ([`Balance.lean`](Balance.lean)).**
   Over the pure rational transcendence field generated by `m_batch = 18 r + 6` congruent affine
   points $(a_i, b_i) = (x_{i,0}/x_{i,2}, x_{i,1}/x_{i,2})$ sharing `n = 3 r + 1` primes in
   $(X^l, X^{l + 1}]$ (`l = widthCampana r = budget (3 r + 1) + 3 r + 9`, `K₀ = r * l`,
   `K = m * K₀`), we combine the three logarithmic boundary charts `![b_i, f_i]`, `![a_i, f_i]`,
   `![b_i / a_i, f_i / a_i³]` ($f_i = F(x_i) / x_{i,2}^3$, Jacobians $-G_0/(b_i f_i)$,
   $G_1/(a_i f_i)$, $G_2/(a_i b_i f_i)$) with the projective chart `![a_i, b_i]` (Jacobian
   $1/(a_i b_i)$) inside
   [`ShearedJacobian.supply_batch`](../../Core/NumberTheory/SurfaceSieve/ShearedJacobian.lean)
   (built on [`RelativeJacobian`](../../Core/NumberTheory/Vojta/Unbounded/RelativeJacobian.lean);
   see [`TruthMines/Core/NOTICE`](../../Core/NOTICE)). Selecting `![a_i, b_i]` at primes
   $p \nmid F(x_i)$ incurs zero boundary loss, while at primes $p \mid F(x_i)$ the boundary
   charts combine `ProjectiveSmooth.loss` with [`IsMFull.step_mul_le`](Model.lean)
   ($\text{penalty}_p \le \text{step}_p \le -\frac{1}{m} \log |F(x_i)|_p$) to save
   $(1 - \frac{1}{m}) \log |F(x_i)|_p^{-1}$. By the product formula on $x_{i,2} \ne 0$ and
   $F(x_i) \ne 0$, the global height cost per sample drops from $3 K \log X$ to
   $\frac{3}{m} K \log X = 3 K_0 \log X$, contradicting the sheared congruence gain for $X$
   large.
