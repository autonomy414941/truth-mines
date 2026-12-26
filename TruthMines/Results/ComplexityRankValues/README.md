# Every natural number is a complexity rank

Complexity rank is an ordinal invariant of unital C\*-algebras. Let $\mathcal D_0$ be the
class of locally finite-dimensional unital C\*-algebras. For $\alpha>0$ let
$\mathcal D_\alpha$ be the class of unital C\*-algebras $A$ that *decompose* over
$\bigcup_{\beta<\alpha}\mathcal D_\beta$: for every finite $X\subseteq A$ and every
$\varepsilon>0$ there are C\*-subalgebras $C,D,E\subseteq A$ in this union, each unital
(with its own unit), and a positive contraction $h\in A$ such that

- $\|[h,x]\|<\varepsilon$ for all $x\in X$;
- $hx\in_\varepsilon C$, $(1-h)x\in_\varepsilon D$ and $h(1-h)x\in_\varepsilon E$ for all
  $x\in X$;
- every element of the unit ball of $E$ is within $\varepsilon$ of the unit ball of $C$ and
  of the unit ball of $D$;
- $he\in_\varepsilon E$ for all $e$ in the unit ball of $E$.

Here $a\in_\varepsilon S$ means that $\|a-s\|<\varepsilon$ for some $s\in S$. The
*complexity rank* of $A$ is the least $\alpha$ with $A\in\mathcal D_\alpha$.

**Theorem.** For every natural number $n$ there is a unital C\*-algebra of complexity rank
$n$.

| Lean declaration | Content |
| :--- | :--- |
| `HasComplexityRank` in [Statement.lean](Statement.lean) | the definition above |
| `exists_hasComplexityRank` in [Solution.lean](Solution.lean) (via [Main.lean](Main.lean)) | the theorem |
| `rankLE_roeN`, `not_rankLE_roeN` in [Main.lean](Main.lean) | the ranks of the uniform Roe algebras of $\mathbb N^m$ are finite and unbounded |
| `RankLE.ghost` in [Vanishing.lean](Vanishing.lean) | the obstruction to small complexity rank |

## Problem answered

Question 6.4 of Jaime and Willett,
[*Complexity rank for C\*-algebras*](https://arxiv.org/abs/2205.04704) (arXiv version 2;
Münster J. Math. 16, 2023): "Which ordinal numbers can be the complexity rank of a
$C^*$-algebra?" They add: "We did not seriously attempt to address this question, but at the
moment, the only values we know can be taken are $0$, $1$, and $2$."

The theorem answers the question for finite ordinals: all of them occur. It says nothing
about infinite ordinals.

The definition is Definitions 2.1–2.3 of Jaime and Willett. They write
$S\subseteq_\varepsilon T$ if every element of the unit ball of $S$ is within $\varepsilon$
of the unit ball of $T$.
Their introduction uses a variant in which $C$, $D$, $E$ contain $1_A$ and $h\in E$. They
show in Corollary 2.14 that it gives the same ranks.

## Closest known results

- Willett and Yu, [*The UCT for C\*-algebras with finite
  complexity*](https://arxiv.org/abs/2104.10766), Appendix A, bound the complexity rank of
  the uniform Roe algebra $C^*_u(X)$ from above by the complexity rank of the space $X$ in
  the sense of Guentner, Tessera and Yu. For $X=\mathbb N^m$ this gives the upper bound used
  here. The Lean proof is direct.
- Jaime and Willett remark after Question 6.4 that these two ranks could conceivably be equal
  for all $X$, and that many values would then occur. This is not known. The theorem here
  does not determine the rank of $C^*_u(\mathbb N^m)$.
- The lower bounds that we found in the literature only show that the rank is at least $1$ or
  at least $2$. An algebra with nontrivial $K_1$ does not have rank $0$. Jaime and Willett
  show that $K_1$ is torsion-free if the rank is at most one. An and Liu, [*Complexity rank
  one implies real rank zero*](https://arxiv.org/abs/2608.12089), show that the real rank is
  zero if the rank is at most one, and conclude that $C^*_u(\mathbb Z^2)$ has rank exactly
  two. We found no example of rank larger than two.

## Proof

**No gaps** ([Definition.lean](Definition.lean)). If no algebra had rank exactly $n+1$, then
$\mathcal D_{n+1}=\mathcal D_n$, and by induction $\mathcal D_N=\mathcal D_n$ for all
$N\ge n$. So it suffices to find, for every $n$, an algebra of finite rank larger than $n$.

**The vanishing property** ([Ghost.lean](Ghost.lean)). Let $J_i$, $i\in\iota$, be closed
ideals of $A$ for a finite set $\iota$. Consider an invertible-valued function $z$ on the
cube $[0,1]^\iota$ with $z=1$ where some coordinate is $0$ and $z-1\in J_i$ where the
coordinate $i$ is $1$. Say that $A$ has the vanishing property for $\iota$ if the value of $z$
at the corner $(1,\dots,1)$ is always joined to $1$ by invertible elements of
$1+\bigcap_iJ_i$, and if this also holds for continuous families of such functions, with
prescribed ideals $L_y$ at the parameters $y$. In K-theoretic terms, an iterated boundary map
into $\bigcap_iJ_i$ vanishes. The proof does not use K-theory.

**Rank zero** ([Base.lean](Base.lean)). Locally finite-dimensional algebras have the property
for one ideal, because finite-dimensional ideals have a unit.

**Decompositions** ([Asymptotic.lean](Asymptotic.lean), [Cover.lean](Cover.lean),
[Products.lean](Products.lean), [Steps.lean](Steps.lean), [Glue.lean](Glue.lean),
[MayerVietoris.lean](MayerVietoris.lean)). If $A$ decomposes over algebras with the property
for $\iota$, then $A$ has the property for $\iota\sqcup\iota$ and loops $z_s$, $s\in[0,1]$,
with $z_0=z_1=1$. Write $z_s=\prod_k(1+v_k(s))$ with small $v_k$ and $v_k(0)=0$, and put
$a_k=v_k(1)$, so that $\prod_k(1+a_k)=1$. The loop is homotopic to
$w_s=\prod_k(1+s\,a_k)$. Let $c_s=\prod_k(1+s\,h\,a_k)$. Then $c_s-1$ is almost in $C$,
$c_s^{-1}w_s-1$ is almost in $D$, and $c_1-1$ is almost in $E$. The property for $E$ and the
first copy of $\iota$ gives a path $g_s$ from $1$ to $c_1$ at the corner of the first cube.
Then $w_s=(c_sg_s^{-1})(g_sc_s^{-1}w_s)$ is a product of loops that are almost in $1+C$ and
in $1+D$, and the property for $C$, $D$ and the second copy of $\iota$ applies. The path $g_s$
must have bounds that do not depend on the decomposition. The polar decomposition provides
them ([Polar.lean](Polar.lean)).

**From loops to the property** ([Lift.lean](Lift.lean)). If all quotients of $A$ have the
property for $\iota$ and loops, then $A$ has the property for $\iota\sqcup\{*\}$: modulo
$J_*$ the last coordinate becomes a loop parameter, and a null-homotopy in $A/J_*$ lifts.
Quotients do not increase the rank ([Vanishing.lean](Vanishing.lean)). By induction all
algebras in $\mathcal D_n$ have the property for an index set with $2^{n+1}-1$ elements.

**Examples.** Let $C^*_u(\mathbb N^\iota)$ be the norm closure of the operators of finite
propagation on $\ell^2(\mathbb N^\iota)$ ([Kernel.lean](Kernel.lean), [Roe.lean](Roe.lean)). The
Lean files treat every set with a notion of distance and uniformly finite balls.

- Its rank is at most $|\iota|$ ([RoeDecomposition.lean](RoeDecomposition.lean),
  [RoeLocal.lean](RoeLocal.lean)). Cutting one coordinate into long intervals decomposes the
  algebra over algebras of block operators in which this coordinate is bounded on blocks. If
  all coordinates are bounded on blocks, the algebra is locally finite-dimensional.
- It does not have the vanishing property for $\iota$ ([Switch.lean](Switch.lean),
  [BoxIdeal.lean](BoxIdeal.lean), [RoeGhost.lean](RoeGhost.lean)). Let $J_i$ be the ideal of
  operators concentrated near $x_i=0$. Let $p$ be the projection onto the points with $x_i$
  even and $e$ the projection onto $x_i=0$. A unitary $V$ of propagation $2$ in the coordinate
  $i$ satisfies $VpV^{-1}=p-e$, and it is a product of two involutions, so it is joined to $1$
  by a path $V_t$. For $y$ commuting with $p$ and $V$, the commutator of $1+p(y-1)$ and $V_t$
  is $1$ for $t=0$ and $1+e(y-1)$ for $t=1$. Iterating over all coordinates, starting with the
  scalar loop $y=e^{2\pi is}$, gives a function on the cube whose corner is the loop
  $1+(e^{2\pi is}-1)e_0$, where $e_0$ is the projection onto the origin. The elements of
  $\bigcap_iJ_i$ are approximated by finite matrices, and a determinant shows that this loop
  has winding number one, so it is not null-homotopic ([Winding.lean](Winding.lean)).
