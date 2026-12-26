# Complexity rank at most one passes to corners

For $a\in A$ and $S\subseteq A$ write $a\in_\varepsilon S$ if $\|a-s\|<\varepsilon$
for some $s\in S$. A unital C\*-algebra $A$ has *complexity rank at most one* if for
every finite $X\subseteq A$ and every $\varepsilon>0$ there are C\*-subalgebras
$C,D,E\subseteq A$, each unital (with its own unit) and locally finite-dimensional, and
a positive contraction $h\in A$ such that

- $\|[h,x]\|<\varepsilon$ for all $x\in X$;
- $hx\in_\varepsilon C$, $(1-h)x\in_\varepsilon D$ and $h(1-h)x\in_\varepsilon E$ for
  all $x\in X$;
- every element of the unit ball of $E$ is within $\varepsilon$ of the unit ball of $C$
  and of the unit ball of $D$;
- $he\in_\varepsilon E$ for all $e$ in the unit ball of $E$.

**Theorem.** If a unital C\*-algebra $A$ has complexity rank at most one and $p\in A$ is a
projection, then $pAp$ has complexity rank at most one.

| Lean declaration | Content |
| :--- | :--- |
| `ComplexityRankLEOne` in [Statement.lean](Statement.lean) | the definition above |
| `Corner` in [Statement.lean](Statement.lean) | the C\*-algebra $pAp$ |
| `corner` in [Solution.lean](Solution.lean) (via [Main.lean](Main.lean)) | the theorem |

## Problem answered

Question 6.7 of Jaime and Willett,
[*Complexity rank for C\*-algebras*](https://arxiv.org/abs/2205.04704)
(arXiv version 2; Münster J. Math. 16, 2023): "Does having complexity rank at most
$\alpha$ pass to corners?" They introduce it with "The following question seems basic (we
tried to find an answer and were not able to)" and add: "This would be interesting to know
even for $\alpha=1$."

The theorem answers the case $\alpha=1$. The proof uses spectral projections of elements of
$E$, so it needs $E$ to be finite-dimensional. For $\alpha=2$ the answer is no, see
[ComplexityRankTwoCorners](../ComplexityRankTwoCorners/README.md). The case $\alpha\ge3$ stays
open.

The definition is Definitions 2.1–2.3 of Jaime and Willett for $\alpha=1$. They write
$S\subseteq_\varepsilon T$ if every element of the unit ball of $S$ is within
$\varepsilon$ of the unit ball of $T$.

## Closest known results

- For *weak* complexity rank at most one the answer is yes, as Jaime and Willett remark
  after the question. In the weak version there is no condition on $E$.
- Unital Kirchberg algebras that satisfy the UCT have complexity rank one exactly when
  $K_1$ is torsion-free (Jaime and Willett, Theorem 1.6). Nonzero corners of these
  algebras have the same K-theory, so the theorem was known for them. The theorem above
  assumes neither the UCT nor simplicity.
- An and Liu, [*Complexity rank one implies real rank
  zero*](https://arxiv.org/abs/2608.12089), use Lin's theorem on almost commuting
  self-adjoint matrices to approximate a self-adjoint $a\in A$ by an element of
  $p_0Dp_0\oplus p_\diamond Ep_\diamond\oplus p_1Cp_1$ for three projections in $E$
  (Lemmas 3.2 and 3.3). They do not state that complexity rank at most one passes to
  corners. For $a=p$ their lemmas give a splitting of $p$ like the one below, and one
  could probably start from it instead. The proof here does not use Lin's theorem.
- An, Li and Liu, [*Complexity rank of AT algebras of real rank
  zero*](https://arxiv.org/abs/2610.09809), prove that separable unital AT algebras of
  real rank zero have complexity rank at most one. They do not consider corners of
  general algebras.

## Relation to the UCT problem

Complexity rank was introduced by Willett and Yu,
[*The UCT for C\*-algebras with finite complexity*](https://arxiv.org/abs/2104.10766).
All separable nuclear C\*-algebras satisfy the UCT if and only if every unital Kirchberg
algebra with zero K-theory has complexity rank at most one. The theorem is a permanence
property of this class of algebras. It does not decide any case of the UCT problem.

## Proof

**Exact identities** ([Asymptotic.lean](Asymptotic.lean),
[Calculus.lean](Calculus.lean), [Projections.lean](Projections.lean),
[Approximation.lean](Approximation.lean)). Take the data of the definition for
$\varepsilon=1/(n+1)$ and work in the algebra of bounded sequences in $A$ modulo null
sequences. Approximate relations become identities there. An identity between classes gives
estimates for large $n$ that do not depend on the dimensions of $C$, $D$ and $E$.

**Two forms of the definition** ([Definition.lean](Definition.lean),
[Equivalence.lean](Equivalence.lean)). One may take $C$, $D$, $E$ finite-dimensional with
$1_A\in C,D,E$ and $h\in E$ (`complexityRankLEOne_iff`). This is contained in Corollary
2.13 and Proposition 2.15 of Jaime and Willett. They also obtain $E\subseteq C\cap D$, by a
theorem of Christensen. The approximate inclusions suffice here.

**The cut** ([Cut.lean](Cut.lean)). Apply this form to $X\cup\{p\}$. Then $h$ almost
commutes with $p$, and $f(h)p$ is almost in $E$ for every continuous $f$ that vanishes
outside a compact subset of $(0,1)$. Let $\kappa:\mathbb R\to[0,1]$ be $0$ to the left of a window
$[a,b]\subset(0,1)$, $1$ to the right of it and linear on it. The functions
$\cos2\pi\kappa-1$ and $\sin2\pi\kappa$ vanish outside the window, so
$\cos2\pi\kappa(php)$ and $\sin2\pi\kappa(php)$ are almost in $E$. They are close to the
real and imaginary parts of a unitary $u\in E$. Let $J\in E$ be the spectral projection of
$\operatorname{Im}u$ for $(-\infty,0)$. It exists because $E$ is finite-dimensional, and it
commutes with $\theta=(1-\operatorname{Re}u)/2$. Let
$\rho=\cos^2(\pi\kappa)$ where $\kappa>1/2$ and $\rho=0$ elsewhere. Then

$$z=J\theta+\rho(php)$$

is almost a projection. Indeed $\theta\approx\sin^2(\pi\kappa(php))$, and
$\sin^2(\pi\kappa)\rho$ is $\tfrac14\sin^2(2\pi\kappa)$ where $\sin2\pi\kappa<0$ and zero
elsewhere. Hence

$$\theta\rho\approx J\theta(1-\theta),\qquad \rho^2=\rho-\sin^2(\pi\kappa)\rho\approx\rho-J\theta(1-\theta),$$

and $z^2\approx z$ follows. In general $z$ is not close to the spectral projection of
$php$ for $\kappa>1/2$, since it depends on the choice of $u$: if $A=E=\mathbb C$ and
$\kappa(php)$ is close to $1/2$, both $z\approx0$ and $z\approx1$ are possible. The next step
only uses that $z$ is almost a self-adjoint idempotent, that $J\theta$ is almost in $E$, and
that $J\theta=\theta J$. The projection $J$ need not almost commute with anything
outside $E$. It is a discontinuous function of $\operatorname{Im}u$, but the identities
only involve $J\operatorname{Im}u$, which is a continuous one, and elements of $E$ that
commute with $J$ exactly.

**The splitting** ([Split.lean](Split.lean)). Two disjoint windows, the first to the left of
the second, give $z_1$ and $z_2$ with $z_1z_2\approx z_2$. Here $z_1,z_2$ are almost in $C$,
$p-z_1,p-z_2$ are almost in $D$ and $z_1-z_2$ is almost in $E$. A ramp $g$ between the windows
satisfies $g(php)z_1\approx g(php)$ and $g(php)z_2\approx z_2$.

**The corner** ([Transport.lean](Transport.lean), [Hereditary.lean](Hereditary.lean)).
Choose projections $p_2\le p_1\le p$ close to $z_2$ and $z_1$, and projections in $C$, $D$
and $E$ close to $p_1$, $p-p_2$ and $p_1-p_2$. After conjugation by unitaries close to $1$,
the subalgebras of $pAp$ are

$$C'=p_1Cp_1+\mathbb C(p-p_1),\quad D'=(p-p_2)D(p-p_2)+\mathbb Cp_2,\quad
E'=(p_1-p_2)E(p_1-p_2)+\mathbb Cp_2+\mathbb C(p-p_1),$$

and the new positive contraction in $E'$ is close to $g(php)^2$. The conditions of the
definition are then identities between classes of sequences.
