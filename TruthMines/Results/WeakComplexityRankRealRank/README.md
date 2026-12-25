# Weak complexity rank one does not imply real rank zero

A unital C\*-algebra $A$ has *weak complexity rank at most one* if for every
finite $X\subseteq A$ and every $\varepsilon>0$ there are finite-dimensional
C\*-subalgebras $C,D\subseteq A$ containing $1_A$ and a positive contraction
$h\in A$ such that $\|[h,x]\|<\varepsilon$, $hx\in_\varepsilon C$ and
$(1-h)x\in_\varepsilon D$ for all $x\in X$. It has *real rank zero* if the
self-adjoint elements with finite spectrum are dense in the self-adjoint
elements.

**Theorem.** There is a separable unital C\*-algebra of weak complexity rank at
most one that does not have real rank zero.

| Lean declaration | Content |
| :--- | :--- |
| `WeakComplexityRankLEOne`, `RealRankZero` in [Statement.lean](Statement.lean) | the definitions |
| `exists_weakComplexityRankLEOne_not_realRankZero` in [Solution.lean](Solution.lean) | the theorem |

## Problem answered

Question 6.5 of Jaime and Willett,
[*Complexity rank for C\*-algebras*](https://arxiv.org/abs/2205.04704)
(Münster J. Math. 16, 2023): "Does (weak) complexity rank at most one imply real
rank zero in general?" The question has two halves.

- For complexity rank the answer is yes: An and Liu,
  [*Complexity rank one implies real rank zero*](https://arxiv.org/abs/2608.12089),
  Theorem 4.1. Their Remark 4.2 says: "Whether weak complexity rank one implies
  real rank zero remains open."
- For weak complexity rank the theorem above shows that the answer is no.

The definition of weak complexity rank at most one is Definition 1.3 of Jaime and
Willett.

## Closest known results

- Jaime and Willett proved that weak complexity rank at most one implies real
  rank zero for *simple* separable unital C\*-algebras (Proposition 3.9). The
  theorem above shows that simplicity cannot be dropped. In particular, the algebra
  constructed here is not simple; this consequence is not formalized.
- Conversely, a separable unital C\*-algebra of real rank zero and nuclear
  dimension at most one has weak complexity rank at most one (Theorem 3.2 there).
  By the theorem above, real rank zero is not a necessary condition for weak
  complexity rank at most one.

## Relation to the UCT problem

Complexity rank was introduced by Willett and Yu,
[*The UCT for C\*-algebras with finite complexity*](https://arxiv.org/abs/2104.10766).
By their Theorem 1.7 and the results of Jaime and Willett, all separable nuclear
C\*-algebras satisfy the UCT if and only if weak complexity rank and complexity
rank agree for unital Kirchberg algebras with zero K-theory. By the theorem of An
and Liu, the algebra constructed here has weak complexity rank one but not
complexity rank one. The examples of Jaime and Willett with this property are
Kirchberg algebras with torsion in $K_1$. The present theorem is about algebras
that are not simple. It does not decide any case of the UCT problem.

The use of the theorem of An and Liu in this section is not formalized.

## Proof

**The interval algebras** ([Interval.lean](Interval.lean)). Let $W$ be a
permutation of a finite set $K$ and $P\subseteq K$. The algebra $A(W,P)$ consists
of the continuous $g:[0,1]\to M_K$ such that $g(0)$ and
$\tilde g(1)=W^{-1}g(1)W$ are block diagonal for $K=P\sqcup P^c$ and have the
same block on $P^c$. The blocks on $P$ are $\alpha(g)$ and $\beta(g)$. The
connecting map of multiplicity $v$ sends $g$ to a block diagonal path with blocks

$$g\!\left(\tfrac{s}{2}\right),\ g\!\left(\tfrac{1+s}{2}\right)\quad(0\le i\le v),
\qquad g\!\left(\tfrac{1-s}{2}\right),\ g\!\left(1-\tfrac{s}{2}\right)\quad(1\le i\le v),$$

that is, $v+1$ forward and $v$ backward copies of $g$, each cut into two halves.
The ends are matched so that the image lies in an algebra of the same kind, with
$\alpha'=\alpha^{v+1}\oplus\beta^{v}$ and $\beta'=\beta^{v+1}\oplus\alpha^{v}$ up
to permutations. If $g$ varies by at most $\delta$ over distances at most $\eta$, then
its image varies by at most $\delta$ over distances at most $2\eta$.

**The obstruction** ([Sign.lean](Sign.lean)). If $g\in A(W,P)$ is self-adjoint and
all $g(s)$ are invertible, then $\det g(0)$ and $\det g(1)$ have the same sign.
The blocks on $P^c$ agree, so $\det\alpha(g)$ and $\det\beta(g)$ have the same
sign. The path $2t-1$ in $A_0=C[0,1]$ has $\alpha=-1$ and $\beta=1$. A connecting
map preserves $\alpha^2=\beta^2=1$ and raises $\det\alpha\cdot\det\beta$ to the
power $2v+1$, so this product is $-1$ at every stage. Hence the ends of the images
of $2t-1$ are not within distance less than $1$ of the ends of a self-adjoint path
of invertible matrices.

**The decomposition** ([Decomposition.lean](Decomposition.lean)). Give the
$i$-th forward and the $i$-th backward copy the weight $i/v$, and let $h$ be the
corresponding constant diagonal path. It commutes with the image of $g$. Let $g$
vary by at most $\delta$ on $[0,1]$.

- $h\cdot(\text{image of }g)$ is within $\delta$ of a constant path in the next
  algebra: the weights of the $i$-th forward and backward copies agree, and the
  unmatched forward copy $i=0$ has weight $0$.
- $(1-h)\cdot(\text{image of }g)$ is within $2\delta+\|g\|/v$ of $UcU^*$ for a
  constant $c$ and a unitary path $U$ that does not depend on $g$. Here the
  $i$-th backward copy is paired with the forward copy $i-1$, whose weight
  differs by $1/v$, and the unmatched copy $i=v$ has weight $0$. The path $U$ is
  a product of two paths, each joining $1$ to a scalar multiple of an involution
  of the blocks.

The constant paths and the paths $UcU^*$ in the next algebra form
finite-dimensional subalgebras.

**The algebra** ([Limit.lean](Limit.lean), [Solution.lean](Solution.lean)). Start with
$C[0,1]$ and use the multiplicity $v=n+1$ at the stage $n$. Let $A$ be the closure
in $\prod_n(M_{K_n}\oplus M_{K_n})$ of the bounded sequences that eventually have
the form $(g_n(0),\tilde g_n(1))$, where $g_{n+1}$ is the image of $g_n$. The
paths $g_n$ are uniformly continuous, so by the estimate for the connecting maps the
oscillation of $g_n$ on $[0,1]$ tends to zero. Also $v$ tends to infinity, so the decomposition
gives weak complexity rank at most one. The first finitely many coordinates only
contribute finite-dimensional summands. If $A$ had real rank zero, then the
element defined by $2t-1$ would be close to an invertible self-adjoint element,
and hence to a coherent sequence with $g_n(s)$ invertible for all $s$ and all
large $n$. This contradicts the obstruction.
