# Limiting Stanley depths from compact faces

Let $G$ be a nonempty finite set in $\mathbb N^n$. Put
$P=\operatorname{conv}(G)+\mathbb R_{\ge0}^n$ and assume $0\notin P$.
Let $d$ be the maximum dimension of a compact face of $P$. For real
$a>0$ let $J_a$ be the ideal with exponent set $aP\cap\mathbb N^n$ in
a polynomial ring $S$ over any field. For **every sufficiently large
real** $a$,

$$
\operatorname{sdepth}(J_a)=n-d,\qquad
\operatorname{sdepth}(S/J_a)=n-d-1.
$$

[Theorem eventual_depths](Eventual.lean) proves both equalities in the
exponent model. Both right sides are lower bounds at every positive
scale. The theorem applies equally to a rational rescaling of $P$.

## External questions

All ideals below are nonzero and proper. The following algebraic
identifications are external to Lean.

* **Symbolic powers.** For a squarefree monomial ideal $I$ the limits
  asked for in [Seyed Fakhari, Question 4.8](https://arxiv.org/pdf/1906.00262#page=14)
  are $n-\ell_s(I)+1$ for $I^{(k)}$ and $n-\ell_s(I)$ for its quotient,
  where $\ell_s$ denotes symbolic analytic spread. The earlier
  [convergence theorem](https://arxiv.org/pdf/1812.03742#page=11)
  identifies the limits with the respective minima. To compute them,
  let $Q$ be the symbolic polyhedron. By [Hà and Nguyễn, Lemma 2.4](https://arxiv.org/pdf/2111.00681#page=6)
  the exponent set is $kQ\cap\mathbb N^n$. Equivalently, on the variables
  of each minimal prime the sum of the exponents is at least $k$.
  Take $c$ clearing the vertex denominators. By
  [their Theorem 5.4](https://arxiv.org/pdf/2111.00681#page=20),
  $P=cQ$ is the Newton polyhedron of $I^{(c)}$. Apply the theorem with
  its monomial generators and $a=k/c$. This covers **all** large $k$,
  including those not divisible by $c$. Scaling preserves the dimensions
  of compact faces. By [their Corollary 4.5](https://arxiv.org/pdf/2111.00681#page=14),
  $d+1=\ell_s(I)$.
* **Integral closures of ordinary powers.** Take $G$ to generate a
  monomial ideal $I$ and $a=k$. The lattice ideal is $\overline{I^k}$
  by [Hà and Nguyễn, Lemma 2.4](https://arxiv.org/pdf/2111.00681#page=6).
  Now $d+1=\ell(I)$ by [Bivià-Ausina's formula, stated in Drabkin and
  Oltsik, Theorem 2.8](https://arxiv.org/pdf/2503.00671#page=3). If $I$
  is normal then every power is integrally closed. In particular
  polymatroidal ideals are normal by [Herzog, Rauf and Vladoiu,
  Theorem 2.4 and its proof](https://arxiv.org/pdf/1109.5834#page=9).
  This proves both formulas of [Seyed Fakhari, Conjecture 2.8](https://arxiv.org/pdf/1906.00262#page=5).
  The conclusion about ordinary powers requires the lattice description.
  The convergence question for arbitrary ordinary powers remains separate.

In the fine multigrading a nonzero homogeneous vector is a scalar
multiple of a monomial. In the ideal these monomials have exponents
in the family, and in the quotient they have exponents in its complement.
A space $x^b K[Z]$ consists of the span of all exponents at least $b$
which agree with $b$ off $Z$. Containment ensures freeness, and unique
coverage of the monomial basis is the direct sum condition.
[Decomposes](../../Core/Combinatorics/StanleyDecomposition.lean) checks precisely these two
conditions on a finite collection of spaces. For a family $D$,
`Exact D d` exhibits such a partition with all $|Z|+d\ge n$ and proves
that every partition has some $|Z|+d\le n$. These inequalities avoid
truncated subtraction. The geometric invariant
[spread](../AnalyticSpread/Newton.lean) is the maximum of one plus the
affine dimension over nonempty compact faces, using the segment
definition of a face and the span of differences for its dimension.

## Counting minimal exponents

Let $D$ be a proper upward closed exponent family. Consider its minimal
elements $x$ in a box $[0,M]^n$. In any partition of $D$ the space
covering $x$ must start at $x$. Two spaces with the same free set $Z$
and matching fixed coordinates intersect, by taking the coordinatewise
maximum of their bases. They must therefore coincide. If every space
fixes at most $d-1$ coordinates, the free set and the fixed values encode
$x$ with at most $O_n((M+1)^{d-1})$ possibilities.

A partition of the complement gives a stronger restriction. For each
minimal $x$, take the corners obtained by subtracting one on any subset
of its positive coordinates. All except $x$ itself belong to the
complement. Their number is odd, so some space covers an odd number of
these corners. [Corners](Corners.lean) shows that its base $b$ agrees
with $x$ on every free coordinate. Otherwise switching that coordinate
pairs the covered corners. On the fixed coordinates $x_i-b_i$ is zero
or one.

There is at least one fixed coordinate. No element $y$ of $D$ can be
strictly below $x$ on all the fixed coordinates. Otherwise $y_i\le b_i$
there, so increasing free coordinates in the space gives an element of
$D$. Thus, besides $Z$ and the binary difference pattern, it suffices to
record the fixed values of $x$ **minus their minimum**. Two equal codes
force equal minima by the strict comparison just proved. Then the spaces
coincide, recovering $x$. One of these reduced entries is zero. Even if
spaces may fix up to $d$ coordinates there are again at most
$O_n((M+1)^{d-1})$ codes. See [Diagonal](Diagonal.lean),
[Coding](Coding.lean) and [Upper](Upper.lean). When $d=0$ the ideal
bound is automatic and the quotient must fix at least one coordinate.

## A grid and a transfer of scale

Every point of a compact face is minimal, since the ray from a smaller
point through it would have to remain in the face. The face is the hull
of the generators it contains. Choose $d+1$ affinely independent such
generators on a [largest face](Faces.lean). Put $m=(d+1)H$. Give $d$ of
these points arbitrary integer weights in $[0,H)$, with the last weight
bringing the total to $m$. Their weighted sums give $H^d$ distinct
minimal exponents of $J_m$ in a box of side $O_G(H)$. Taking $H$ large
forces both upper bounds at this scale by the preceding count.
[Grid](Grid.lean) and [Growth](Growth.lean) give the exact inequalities.

At every positive integer scale the [integral closure theorem](../AnalyticSpread/Fakhari.lean)
and the [pullback of compact faces](Integer.lean) give the lower bounds.
To transfer both results fix any $a>0$. There is $0<b<a$ such that
$J_s=J_a$ whenever $b<s\le a$. Indeed all relevant exponents may be
clamped at a fixed integer exceeding $a$ times the maximum generator
coordinate. For each point outside the ideal in this finite box,
closedness of $P$ gives a neighborhood of $a$ in which the point stays
outside. See [Stability](Stability.lean).

For all large $r$, take $t=\lfloor r/a\rfloor+1$. Then $b<r/t\le a$,
so the inverse image of the exponents of $J_r$ under $x\mapsto tx$ is
exactly that of $J_a$. The same holds for complements. The inverse image
of a Stanley space is empty or a single space with unchanged free set
by [Restrict](Restrict.lean). Taking $r$ a large integer transfers the
lower bounds to any $a$. Taking $a=m$ at the grid scale transfers the
upper bounds to every large $r$.
