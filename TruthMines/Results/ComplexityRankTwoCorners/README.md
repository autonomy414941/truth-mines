# Complexity rank at most two does not pass to corners

Complexity rank is an ordinal invariant of unital C\*-algebras. Rank $0$ means locally
finite-dimensional, and rank at most $\alpha>0$ means that the algebra *decomposes* over the
algebras of smaller rank. The definition is `HasComplexityRank` in
[ComplexityRankValues/Statement.lean](../ComplexityRankValues/Statement.lean); it is spelled
out in the [README of that package](../ComplexityRankValues/README.md).

**Theorem.** There is a unital C\*-algebra $A$ of complexity rank $2$ with a full projection
$p\in A$ such that $pAp$ does not have complexity rank at most $2$.

One can take the uniform Roe algebra $A=C^*_u(\mathbb Z^2)$ and an explicit $p$. Since $p$ is
full, $A$ and $pAp$ are Morita equivalent. So complexity rank is not a Morita invariant.

| Lean declaration | Content |
| :--- | :--- |
| `exists_full_corner_not_complexityRankLE_two` in [Solution.lean](Solution.lean) (via [Main.lean](Main.lean)) | the theorem |
| `hasComplexityRank_roeZ` in [Main.lean](Main.lean) | $C^*_u(\mathbb Z^2)$ has complexity rank $2$ |
| `not_rankLE_two_corner` in [Main.lean](Main.lean) | the statement about the corner |
| `RankLE.pnull_pow_two` in [Obstruction.lean](Obstruction.lean) | the obstruction to rank at most two |
| `RankLE.edge` in [Obstruction.lean](Obstruction.lean) | the obstruction to rank at most one |

Fullness is stated as $\sum_i a_i\,p\,b_i=1$ for finitely many $a_i,b_i\in A$. The corner is
`Corner` in [ComplexityRankCorners/Statement.lean](../ComplexityRankCorners/Statement.lean).

## Problem answered

Question 6.7 of Jaime and Willett,
[*Complexity rank for C\*-algebras*](https://arxiv.org/abs/2205.04704) (arXiv version 2;
Münster J. Math. 16, 2023): "Does having complexity rank at most $\alpha$ pass to corners?"

- For $\alpha=0$ the answer is yes; this is elementary.
- For $\alpha=1$ the answer is yes, see [ComplexityRankCorners](../ComplexityRankCorners/README.md).
- For $\alpha=2$ the answer is **no**, by the theorem above.

The theorem says nothing about $\alpha\ge3$. It does not determine the complexity rank of $pAp$;
it only shows that this rank is not $0$, $1$ or $2$.

## Closest known results

- That $C^*_u(\mathbb Z^2)$ has complexity rank exactly two is known: the upper bound follows from
  Willett and Yu, [*The UCT for C\*-algebras with finite
  complexity*](https://arxiv.org/abs/2104.10766), Appendix A, and the lower bound from An and Liu,
  [*Complexity rank one implies real rank zero*](https://arxiv.org/abs/2608.12089). The proof of the
  lower bound here is different.
- The lower bounds that we found in the literature only exclude rank $0$ and rank at most $1$. The
  package [ComplexityRankValues](../ComplexityRankValues/README.md) has an obstruction to rank at
  most $n$ for every $n$, but it needs $2^{n+1}-1$ ideals. The obstruction here uses two ideals and
  the unit of the algebra, which is what makes it sensitive to corners.

## Proof

For a closed ideal $L$ say that $u\in 1+L$ is *null-homotopic in $1+L$* if it is joined to $1$ by
invertible elements of $1+L$ (`PNull` in [Edge.lean](Edge.lean)).

**Rank at most one.** Let $A$ have rank at most one, let $L,J$ be closed ideals, and let
$u\in1+J$ be null-homotopic in $1+L$. Then $u$ is null-homotopic in $1+L\cap J$. In K-theoretic
terms, this is an unstabilized form of injectivity of $K_1(L\cap J)\to K_1(L)$.

**Rank at most two.** Let $B$ have rank at most two and let $I_1,I_2$ be closed ideals. Let
$\omega^N=1$ with $\omega$ close to $1$, and let $v\in I_1$ be a small element with
$v\equiv\omega-1$ modulo $I_2$. Then $(1+v)^N$, which lies in $1+I_1\cap I_2$, is null-homotopic
there. In K-theoretic terms, for $\omega\ne1$ we have $I_1+I_2=B$, so
$B/(I_1\cap I_2)\cong B/I_1\oplus B/I_2$, and the boundary of the class $(0,[1])$ in
$K_1(I_1\cap I_2)$ vanishes.

Both statements follow from one Mayer–Vietoris step ([Step.lean](Step.lean),
[Gluing.lean](Gluing.lean)). Write $u=\prod_k(1+v_k)$ with small $v_k\in L$ and put
$c=\prod_k(1+hv_k)$ for a decomposition $(C,D,E,h)$. If $e\in1+E\cap L$ is null-homotopic there and
$c\equiv e$ modulo $J$ approximately, then $u=(ce^{-1})(ec^{-1}u)$ is a product of end points of
paths that are almost in $1+C\cap L$ and $1+D\cap L$, and both end points are almost in $1+J$. So
the property of rank at most one applies to $C$ and $D$. The bounds on $e$ must not depend on the
decomposition ([BoundedLift.lean](BoundedLift.lean)). It remains to find $e$ in the quotient
$\bar E$ of $E$ by $E\cap J$.

- If $E$ is locally finite-dimensional, all invertible elements of $1+M$ are null-homotopic there,
  for every closed ideal $M$ of $\bar E$.
- In the second statement $c\equiv(1+(\omega-1)h)^N$ modulo $I_2$. If $y\in\bar E$ is close to the
  compression of $h$ to the unit of $\bar E$, then $(1+(\omega-1)y)^N$ is null-homotopic in $\bar E$,
  because $\|(\omega-1)y\|<1$. The property of rank at most one for $\bar E$ moves the
  null-homotopy into the ideal.

**The projection** ([PumpAlgebra.lean](PumpAlgebra.lean), [Coefficients.lean](Coefficients.lean),
[Setup.lean](Setup.lean)). On $\ell^2(\mathbb Z^2)$ let $u$ be the shift
$\delta_{(x,y)}\mapsto\delta_{(x,y+1)}$, let $P$ be the projection onto even $x$, and let $W_1$,
$W_2$ be the involutions $2n\leftrightarrow2n+1$ and $2n-1\leftrightarrow2n$ of $x$. With the
functions $c=(\operatorname{Re}z)_+$, $s_1=c\,(\operatorname{Im}z)_+$ and
$s_2=c\,(\operatorname{Im}z)_-$ of $u$ put
$$p=c^2P+(1-c^2)(1-P)+s_1W_1+s_2W_2 .$$
While $z$ runs once around the circle, $p$ moves from the odd points to the even points and back to
the odd points, but every odd point $x$ arrives at the next odd point. It is a discrete version of a
Thouless pump. Moreover $1=\sum_ia_i\,p\,b_i$ with four terms, because $W_1$ exchanges $P$ and $1-P$.

**The corner.** Let $I_1$, $I_2$ be the ideals of operators concentrated near $x\ge0$ and near
$x\le0$. Cutting $p$ along $x\ge0$ gives $X\in pI_1p$ with $p-X\in I_2$ and $X^2=X+\kappa e$, where
$e$ is the projection onto the column $x=-1$ and $\kappa$ is a function of $u$. If $pAp$ had rank at
most two, then the obstruction, applied to a correction of $(\omega-1)X$ on the column, would show
that $1+(\varphi(u)-1)e$ is null-homotopic in $1+I_1\cap I_2$, for a function $\varphi$ of winding
number one. So $1+(u-1)e$, the shift of one column, would be null-homotopic there.

**Detection** ([Detection.lean](Detection.lean)). Suppose that such a path exists. Cut it along
$y\ge0$. Modulo the ideal $K$ of operators concentrated near $y=0$ it stays invertible, so its end
point lifts to an invertible $g\in1+I_1\cap I_2$. The operator $g$ differs from the one-sided shift
on the half column by an element of $I_1\cap I_2\cap K$, which is approximated by finite matrices.
This is impossible, because the one-sided shift is a proper isometry.

**The algebra.** The rank of $C^*_u(\mathbb Z^2)$ is at most two ([Plane.lean](Plane.lean)), by
[ComplexityRankValues/RoeLocal.lean](../ComplexityRankValues/RoeLocal.lean). It is not at most one,
because $1+(\varphi(u)-1)e$ is null-homotopic in $1+I_1$ but not in $1+I_1\cap I_2$.
