# Exact G-stable rank of truncated polynomial multiplication

Let $T$ encode the $k$-fold product in $K[x]/(x^d)$, where $k,d\ge1$.
Write $m=k+1$, $D=d-1$, and $2D=mq+r$ with $0\le r<m$.
Then

$$
 R^G(T)=\frac{m(q+1)(q+2)}{m(q+2)-r}.
$$

This proves the sharpness expected by
[Chang, Gesmundo and Zuiddam after Theorem 3.5](https://arxiv.org/pdf/2604.19872v1#page=16).
They prove the upper bound and establish equality for $k=2,d=4$.
Their [Remark 3.8](https://arxiv.org/pdf/2604.19872v1#page=17) explicitly leaves
$k=3,d=3$ open for G-stable rank. The formula gives 2 there, while their
border subrank computation gives 1. The general border subrank question
remains open.

## A finite formula allowing unequal costs

`weighted_rank_iff` in `Upper.lean` characterizes the weighted rank for
any nonnegative real costs $\alpha_i$ and any finite set of $m\ge2$ legs.
For $t\ge0$, the inequality $R^G_\alpha(T)\ge t$ holds exactly when

$$
 t\le (D+1)\alpha_i\quad\text{for every }i,\qquad
 2t\left(\sum_i \ell_i-D\right)
 \le\sum_i\alpha_i\ell_i(\ell_i+1)
 \quad\text{for every }\ell\in\{0,\ldots,D+1\}^m .
$$

Thus it suffices to consider the single-leg covers and the covers of
positive denominator with weights
$(\ell_i-j)_+/(\sum_i\ell_i-D)$ at position $j$ in leg $i$.
The latter family gives the second set of necessary inequalities by
summing a finite arithmetic progression.

`truncated_exact` in `Exact.lean` evaluates this criterion at unit costs.
At the displayed value $t$ one has $q+1\le t\le q+2$. The quadratic
$2t\ell-\ell(\ell+1)$ therefore attains its integer maximum at $q+1$.
Taking every $\ell_i=q+1$ gives equality and proves optimality.

## Which tensor and rank are formalized?

`Tensor.lean` uses the coefficient of $x^D$ in the product of $m$ inputs.
This is the structure tensor in the coordinates of the proof of Theorem 3.5.
Indeed testing an output polynomial against $x^j$ by this coefficient
selects entry $D-j$, so this is a reversal of the output dual basis.
`standard_nonzero` checks the support equation $\sum_i a_i=D$.

`stableRank` uses the infimum over **all** choices of one basis per leg
and all real nonnegative covers of the resulting support. A cover pays
$\sum_i\alpha_i\sum_j w_i(j)$ and must satisfy $\sum_i w_i(a_i)\ge1$
at every nonzero coordinate. This is the formulation of
[Derksen, Corollary 4.2 and Theorem 4.4](https://arxiv.org/pdf/2002.08435#page=14)
for perfect fields and positive costs, also used at unit costs by
[Chang, Gesmundo and Zuiddam](https://arxiv.org/pdf/2604.19872v1#page=10).
The Lean computation of the basis infimum holds over every field.
Its value for this family is the same over any extension, including the
algebraic closure. No general descent theorem is assumed.

## Proof of sufficiency

**Eliminate in order of degree.** In any leg choose a cheapest available
basis vector with a nonzero coefficient at the current pivot. Subtract
multiples of it from all other vectors to kill that coefficient. Each
resulting vector still uses only original vectors within its own budget.
The pivot vectors lead in distinct degrees. Any tuple of them with leading
degrees summing to $D$ gives a nonzero product coefficient. Expanding in
the original bases proves that the new budgets cover the integer simplex.
This reduces the lower bound to the monomial basis (`Pivots.lean` and
`Lower.lean`).

**Construct uniform marginals.** Fix integers $0\le h_i\le D$ with
$\sum_i h_i=2D$. Form a loopless multigraph with degrees $h_i$ by
joining two vertices of largest remaining degrees at each step. Over the
reals put

$$
 P=\prod_{\{i,j\}\text{ edge}}(X_i-X_j).
$$

The polynomial is nonzero and homogeneous of degree $D$. Assign exponent
vector $a$ the mass

$$
 \bigl([X^a]P\bigr)^2\prod_i a_i!(h_i-a_i)! .
$$

After normalization the marginal on leg $i$ is uniform on $0,\ldots,h_i$.
Here is the algebraic reason. Give the monomials the indicated factorial
squared norms. On the box of degrees bounded by $h$, the total derivative
$L=\sum_i\partial_i$ has adjoint
$U=\sum_i X_i(h_i-X_i\partial_i)$. Both kill $P$, as follows factor by
factor. Write $P_j$ for the part of degree $j$ in one variable $X_i$.
Then $L(X_i P_j)=(j+1)(P_j-P_{j+1})$. Pair with $P$ for $j<h_i$ to
equate consecutive masses. The shared `Core/Combinatorics/UniformIntegerCoupling/` modules prove
these statements by finite sums. The real calculation concerns the cover
inequalities only and never divides by factorials in $K$.

**Optimize the widths.** Put $C_i=\sum_j w_i(j)$. Averaging a cover
against these masses gives $1\le\sum_i C_i/(h_i+1)$ for every feasible
$h$. Minimize this last sum over $h$. Transferring one unit between legs
shows that some $p\ge0$ satisfies

$$
 p h_i(h_i+1)\le C_i,\qquad
 C_i\le p(h_i+1)(h_i+2)\quad\text{if }h_i<D .
$$

Take $\ell_i=h_i$ when $t\le\alpha_i(h_i+1)$ and $\ell_i=h_i+1$
otherwise. In the latter case the single-leg inequality ensures $h_i<D$.
These choices give

$$
 \frac{t C_i}{h_i+1}
 \le \alpha_i C_i+p\left(2t\ell_i-th_i-\alpha_i\ell_i(\ell_i+1)\right).
$$

Sum over the legs and apply the threshold inequality. The result is
$t\le\sum_i\alpha_i C_i$ (`Exchange.lean` and `Threshold.lean`).

## Result layout

- Formal claims live in [Statement.lean](Statement.lean) (`Claim.weighted_rank_iff`, `Claim.truncated_exact`) and are proved in [Solution.lean](Solution.lean).
