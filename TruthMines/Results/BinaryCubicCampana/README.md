# Power-Saving Counting Formula for Squareful Values of Separable Binary Cubic Forms

Let $F(X, Y) = c_3 X^3 + c_2 X^2 Y + c_1 X Y^2 + c_0 Y^3 \in \mathbb{Z}[X, Y]$ be any separable
integer binary cubic form (`F.Separable`, defined by nonvanishing cubic discriminant
$\Delta(F) \ne 0$). For $B \ge 1$, let `squarefulPoints F B` count canonical projective
representatives $[x : y] \in \mathbb{P}^1(\mathbb{Q})$ (`IsCoprime x y`, with $y > 0$ or
$(x, y) = (1, 0)$) of naive Weil height $H([x : y]) = \max(|x|, |y|) \le B$ such that
$F(x, y) \ne 0$ and $|F(x, y)|$ is squareful (`Campana.Full 2`, meaning $p^2 \mid |F(x, y)|$ for
every prime $p \mid |F(x, y)|$, including $|F(x, y)| = 1$).

Depending on the factorization and integer content of $F$, this count has the following geometric
interpretation on $\mathbb{P}^1$:

- **Primitive $\mathbb{Q}$-irreducible binary cubic forms**: when $\gcd(c_3, c_2, c_1, c_0) = 1$
  and $F$ is irreducible over $\mathbb{Q}$ (so a root generates a cubic field $K/\mathbb{Q}$ that is
  either cyclic Galois $C_3$ or non-Galois with $S_3$ Galois closure), $V(F)(\mathbb{Q}) = \emptyset$,
  the Zariski closure $\mathcal{D} = \mathcal{V}(F) \subset \mathbb{P}^1_{\mathbb{Z}}$ is a single
  horizontal prime divisor with no vertical fibers, and for every primitive pair
  $(x, y) \in \mathbb{Z}^2$ and prime $p$ the intersection multiplicity $n_p(\mathcal{D}, [x : y])$
  equals $v_p(F(x, y))$. Thus `squarefulPoints F B` coincides with the set of Campana
  $\mathbb{Z}$-points of height at most $B$ on $(\mathbb{P}^1_{\mathbb{Z}}, \frac{1}{2}\mathcal{D})$
  in the sense of
  [Pieropan, Smeets, Tanimoto, and Várilly-Alvarado, Definition 3.4](https://arxiv.org/pdf/1908.10263#page=11),
  where—whenever the set of Campana $\mathbb{Z}$-points is nonempty (by `constant_pos_iff`,
  e.g. whenever $|c_3| = 1$ via $[1 : 0]$)—the power-saving formula confirms positive growth of the
  predicted order $B^{1/2}(\log B)^0$ ($a = 1/2$, $b = 1$), while $c(F) = 0$ and the count vanishes
  identically when local obstructions prevent any qualifying point.
- **Primitive reducible binary cubic forms** ($(1 + 2)$ and split $(1 + 1 + 1)$): when
  $\gcd(c_3, c_2, c_1, c_0) = 1$ and $F$ factors over $\mathbb{Q}$, $\mathcal{V}(F)$ splits into
  two or three horizontal components and $F(x, y) \ne 0$ excludes the finitely many rational
  boundary points in $V(F)(\mathbb{Q})$ (which
  [PSTVA, Definition 3.3](https://arxiv.org/pdf/1908.10263#page=10) admits with infinite
  intersection multiplicity for weight $1/2$). Thus `squarefulPoints F B` counts **weak Campana
  points on the open complement $\mathbb{P}^1 \setminus V(F)$** (requiring the product $|F(x, y)|$
  to be squareful rather than imposing multiplicity $\ge 2$ on each $\mathbb{Q}$-irreducible
  component separately; in particular, for general split forms product squarefulness is strictly
  weaker than squarefulness of each linear factor, and distinct factors can share prime divisors of
  their pairwise resultants).
- **Non-primitive forms**: when $\gcd(c_3, c_2, c_1, c_0) > 1$, the condition tests squarefulness
  of $|F(x, y)|$ directly and therefore depends on the scalar integer content as well as the
  underlying projective divisor.

## Main theorems

[`Asymptotic.lean`](Asymptotic.lean) proves the following results in pure Lean 4:

- `BinaryCubicCampana.constant` and `BinaryCubicCampana.constant_nonneg`: defines the leading
  asymptotic density constant $c(F) \ge 0$ as a convergent sum over squarefree cubic residual
  strata $d \ge 1$. Identifying this convergent series of stratum densities with any conjectural
  Tamagawa formula is outside the scope of this formalization.
- `BinaryCubicCampana.power_saving`: for every separable integer binary cubic form `F`, there exist
  $\delta > 0$ and $K > 0$ such that for all real $B \ge 1$,
  $$
  \bigl|\#(\mathrm{squarefulPoints}\; F\; B) - c(F)\sqrt{B}\bigr| \le K \, B^{1/2 - \delta}.
  $$
- `BinaryCubicCampana.asymptotic`: for every separable integer binary cubic form `F`,
  $$
  \lim_{B \to \infty} \frac{\#(\mathrm{squarefulPoints}\; F\; B)}{\sqrt{B}} = c(F).
  $$
- `BinaryCubicCampana.constant_pos_iff`: positivity criterion—for every separable `F`, $c(F) > 0$
  holds if and only if there exists at least one coprime integer pair $p = (x, y) \in \mathbb{Z}^2$
  with $F(x, y) \ne 0$ and $|F(x, y)|$ squareful (`Campana.Full 2`); because $F(-x, -y) = -F(x, y)$
  is odd, this is equivalent to existence of a canonical representative in `squarefulPoints F B` for
  some $B$. In particular, whenever
  $|c_3| = 1$ (including every monic irreducible binary cubic form), the point $[1 : 0]$ witnesses
  $c(F) > 0$.

For large squarefree residual strata $d \ge D$, both `tail_bound` and the main theorems rely on the
in-repo $abc$ estimate `TruthMines.Core.NumberTheory.ABC.abc.variants.lt_constant_mul` (invoked
through [`Core/NumberTheory/AbcCounting/SignedTriples.lean`](../../Core/NumberTheory/AbcCounting/SignedTriples.lean))
already on `main`.

## External context and closest known results

- **Pieropan, Smeets, Tanimoto, and Várilly-Alvarado** ([*Campana points of bounded height on
  vector group compactifications*](https://arxiv.org/abs/1908.10263), *Proc. London Math. Soc.* (3)
  **123** (2021), 57–117, Conjecture 1.1, Definition 3.4, and §3.3) formulated the Manin-type
  conjecture for klt Campana orbifolds $(X, \Delta)$ and proved it for equivariant vector-group
  compactifications. For binary **quadratic** forms $a x^2 + b y^2$ on $\mathbb{P}^1$ with **fixed
  positive, squarefree, coprime integers $a, b$ satisfying $a \equiv b \equiv 1 \pmod{4}$** at the
  naive height $\max(|x|, |y|) \le B$ (where a weight-$1/2$ degree-$2$ boundary has
  log-anticanonical degree $2 - 2 \cdot \frac{1}{2} = 1$, giving linear scale $B^1$, in contrast to
  $2 - 3 \cdot \frac{1}{2} = \frac{1}{2}$ and scale $B^{1/2}$ for a separable degree-$3$ cubic
  boundary), **Shute** ([*On the leading constant in the Manin-type conjecture for Campana
  points*](https://arxiv.org/abs/2104.14946), *Acta Arith.* **204** (2022), 317–346, Section 6 and
  Theorem 1.5) proved $c B + O_\varepsilon(B^{85/86 + \varepsilon})$ for squareful values and showed
  that the original PSTVA §3.3 leading constant fails even away from thin sets (building on earlier
  asymptotic work such as Pieropan and Schindler, [arXiv:2001.09815](https://arxiv.org/abs/2001.09815)),
  and **Pohl** ([*$S$-squareful values of binary quadratic forms*](https://arxiv.org/abs/2610.20316),
  Oct 2026, Definition 1.1, equation (1.1), and Theorem 1.2, under the same hypotheses $a, b \in
  \mathbb{N}$ squarefree and coprime with $a \equiv b \equiv 1 \pmod{4}$) proved
  $C B + O_\varepsilon(B^{43/44 + \varepsilon})$ for **$S$-squareful** values exempting primes
  dividing $a b$.
- **Moerman** ([*Manin's conjecture for $\mathcal{M}$-points*](https://arxiv.org/abs/2512.07654),
  Feb 2026, Example 1.3, Conjecture 1.4, Remark 1.5, and Theorem 1.12; proved for toric varieties
  in [*$\mathcal{M}$-points of bounded height on toric varieties*](https://arxiv.org/abs/2512.16746))
  formulated a general Manin-type conjecture for $\mathcal{M}$-points (encompassing both Campana
  points and weak Campana points under hypotheses excluding problematic thin sets) and proved it in
  **Theorem 1.12** for **split toric varieties over $\mathbb{Q}$** equipped with torus-invariant
  divisors and toric metrics. On $\mathbb{P}^1$, a torus-invariant boundary has degree at most $2$,
  so a separable degree-$3$ divisor lies outside Theorem 1.12.
- **Streeter** ([*Campana points and powerful values of norm forms*](https://arxiv.org/abs/2009.01106),
  *Math. Z.* **301** (2022), 627–664, Theorem 1.1, Corollary 1.3, and Theorem 1.4) studied **full
  norm forms** $N_{L/K}(\mathbf{x})$ in $n = [L : K]$ variables attached to **Galois** extensions
  $L/K$ under the hypothesis (imposed in **Theorem 1.1** and inherited by **Corollary 1.3** and
  **Theorem 1.4**) that $n$ is prime or $\gcd(m, n) = 1$: **Theorem 1.1** counts weak Campana
  points with respect to the norm boundary, from which **Corollary 1.3** (for $K = \mathbb{Q}$ and a
  norm form written in an **integral basis** of a Galois number field $L/\mathbb{Q}$) derives the
  asymptotic for $m$-full norm values, whereas **Theorem 1.4** counts Campana points under
  **Definition 2.5** and **Remark 2.7**, imposing separate multiplicity conditions on local boundary
  components (which changes the logarithmic exponent already for $n = 3$ and $m = 2$). For degree
  $3$, a full norm form has three variables on $\mathbb{P}^2$ and requires the cubic extension
  $L/\mathbb{Q}$ itself to be Galois ($C_3$), whereas an irreducible binary cubic form on
  $\mathbb{P}^1$ is a two-variable incomplete norm form and generically defines a **non-Galois cubic
  root field** (whose Galois closure over $\mathbb{Q}$ is an $S_3$ sextic field).
- **Split triples vs. projective binary cubics**: **Browning and Van Valckenborgh** ([*Sums of three
  squareful numbers*](https://arxiv.org/abs/1106.4472), *Exp. Math.* **21** (2012), 204–211,
  Conjecture 1 and Theorem 2) conjectured the $\sim c B^{1/2}$ asymptotic for primitive positive
  squareful triples $u + v = w \le B$ (componentwise Campana points for $X Y (X + Y)$) and proved
  the upper bound $O(B^{3/5}(\log B)^{12})$, while **Browning and Verzobio** ([*Sums of three
  powerful numbers*](https://arxiv.org/abs/2608.24512), Aug 2026, p. 2) noted that the $k = 2$
  asymptotic remained conjectural in the external literature—recording Heath-Brown's improved
  upper bound $O(B^{3/5 - \delta})$ for any $\delta < 3/1555$—while studying upper bounds in the
  log-general-type range $k \ge 4$. In this repository, [`SquarefulTriples/SignedSecondary.lean`](../../SquarefulTriples/SignedSecondary.lean)
  and [`SphericalPoints/Asymptotic.lean`](../SphericalPoints/Asymptotic.lean) prove power-saving
  asymptotics for ordered positive triples $u + v = w \le B$ with each summand separately
  squareful (or $(p, q, r)$-full). Here, for general split forms `squarefulPoints F B` counts
  projective points off $V(F)$ where the product $|F(x, y)|$ is squareful (strictly weaker than
  componentwise squarefulness of each linear factor), and the main advance is the power-saving
  counting formula and positivity criterion for **non-split** ($(1 + 2)$ and irreducible $C_3$ and
  $S_3$) binary cubic forms.

## Proof architecture

1. **Antipodal odd-degree bijection and squarefree-cube stratification**
   ([`Model.lean`](Model.lean)): because $F(-x, -y) = -F(x, y)$ has odd degree $3$, every canonical
   projective point in `squarefulPoints F B` corresponds bijectively
   (`card_squarefulPoints_eq_positive`) to a primitive pair $(x, y) \in \mathbb{Z}^2$ with
   $0 < F(x, y)$ squareful. Every positive squareful integer factors uniquely as $F(x, y) = d^3 u^2$
   with $d = \mathrm{resRoot}(F(x, y))$ squarefree (`decompose_squareful`), partitioning
   `positiveSquareful F B` into fixed-residual strata `stratum F B d`. Every separable binary cubic
   also transforms via $\mathrm{SL}_2(\mathbb{Z})$ to a form $F'$ with $c_3(F') > 0$
   (`exists_pos_c3`).
2. **Homogeneous Belyi–`abc` supercritical tail bound**
   ([`BelyiTail.lean`](BelyiTail.lean)): pulling back the univariate Belyi polynomial constructed in
   [`Core/NumberTheory/PowerFree/BelyiPolynomial.lean`](../../Core/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean)
   to binary homogeneous forms and combining radical saving $d^3 \operatorname{rad}(F(x, y))^6 \le
   F(x, y)^3$ with `AbcCounting.signed_count`
   ([`Core/NumberTheory/AbcCounting/SignedTriples.lean`](../../Core/NumberTheory/AbcCounting/SignedTriples.lean),
   built on `Core.NumberTheory.ABC`) yields the uniform tail estimate (`tail_bound`)
   $$
   \#\{p \in \mathrm{positiveSquareful}\; F\; B : \mathrm{resRoot}(F(p)) \ge D\}
   \ll_{F, \varepsilon} \frac{B^{1/2 + \varepsilon}}{\sqrt{D}}
   $$
   for all $B \ge 1$ and $D \ge 1$.
3. **Order-level 2-descent via Minkowski geometry of numbers in integral orders of étale $\mathbb{Q}$-algebras**
   ([`CubicAlgebra.lean`](CubicAlgebra.lean), [`QuadDescent.lean`](QuadDescent.lean),
   [`CubicDescent.lean`](CubicDescent.lean)): passes to the monic integral cubic order
   $R_g = \mathbb{Z}[T]/(g(T))$ inside the étale $\mathbb{Q}$-algebra $\mathbb{Q}[T]/(g(T))$ for
   $g(T) = T^3 + c_2 T^2 + c_3 c_1 T + c_3^2 c_0$ ($\Delta(g) \ne 0$), where
   $N_{R_g/\mathbb{Z}}(c_3 x - y T) = c_3^2 F(x, y)$. Without invoking class-group or unit-group
   finiteness of number fields, Minkowski's linear-forms theorem (`minkowski_linear_forms`) is
   applied to a triangular congruence sublattice of **determinant (index) $u_1$** inside
   $\mathbb{Z}^3$ (`cubic_minkowski_step`, and analogously of **index $u_H$** inside $\mathbb{Z}^2$
   on an irreducible quadratic cofactor in `QuadDescent.lean`), while the congruences
   $x \equiv r_0 y \pmod{u_1^2}$ and $g(r_0) \equiv 0 \pmod{u_1^2}$ force the squared-adjugate
   product $(x - y T)\,\operatorname{adj}_3(w)^2$ to be divisible by $u_1^2$ in $R_g$
   (`cubic_sublattice_dvd`, `quad_sublattice_dvd`). This produces a bounded multiplier
   $\alpha \in R_g$ with $\|\alpha\|_\infty \le C_{\mathrm{mult}} d$, $N(\alpha) > 0$, and
   $k^2(c_3 x - y T) = \alpha z^2$ in $R_g$ (`BinaryCubic.exists_bounded_multiplier`).
4. **Weil-restricted ternary conics and binary quartic charts**
   ([`TernaryConic.lean`](TernaryConic.lean), [`QuarticChart.lean`](QuarticChart.lean)): the linear
   plane condition $(1, T\text{-span}) \iff (\alpha z^2)_2 = 0$ defines a nonsingular ternary
   quadratic form $Q_\alpha(z) = 0$ of determinant $-N(\alpha) \ne 0$. Once a fixed stratum class
   contains one solution, `Sym3.exists_small_isotropic` finds a primitive isotropic basepoint $p_0$
   of height $O(\|\alpha\|_\infty) = O(d)$, and reflection parameterization (`Sym3.paramRaw`) yields
   degree-$4$ binary forms $(X_{\mathrm{orig}}(s, t), Y_{\mathrm{orig}}(s, t))$ satisfying
   $$
   F\bigl(X_{\mathrm{orig}}(s, t), Y_{\mathrm{orig}}(s, t)\bigr)
   = (c_3')^4 N(\alpha)\, N(z(s, t))^2
   $$
   with no common nonzero complex projective root (`no_common_complex_zero`), explicit homogeneous
   resultant control (`exists_uniform_chart_bezout`), and bounded real boundary-crossing complexity
   (`Cuts 28`).
5. **Exact 2-torsion fiber multiplicity, lattice sieve on quartic domains, and two-scale summation**
   ([`QuarticStratum.lean`](QuarticStratum.lean), [`Asymptotic.lean`](Asymptotic.lean)): modulo
   projective square equivalence `ProjSqEquiv`, each stratum `stratum F B d` decomposes over
   finitely many valid charts, greatest-common-divisor strata $g_0 \mid \mathrm{resTot}$, and
   congruence classes modulo $\mathrm{resTot}\cdot (g_0 d)^3$, with constant fiber multiplicity
   $\#\mu_2(R_g \otimes \mathbb{Q}) \in \{2, 4, 8\}$ (`card_fiber_eq_mu2`). Applying primitive
   lattice-point counting on `RealRegion 28` (`stratum_asymptotic`, error $O_F(d^{K_{\mathrm{str}}}
   B^{3/8})$) for small $d$ and the Belyi–`abc` tail bound for large $d$ via
   `Campana.Comparison.finite` ([`LabelVariation.lean`](../../Core/NumberTheory/Campana/LabelVariation.lean))
   yields `power_saving`, `asymptotic`, and `constant_pos_iff`.
