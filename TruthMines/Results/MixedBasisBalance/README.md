# Simultaneous Hamming balance in arbitrary binary bases

For each integer $k\ge 0$ and real $c>0$ there are $\delta>0$ and $N$ such that
for every $n\ge N$, every $k$ invertible binary linear maps $L_i$ on
$\mathbb F_2^n$, and every choice of centers $b_i$, at least $\delta 2^n$ points
$x$ satisfy

$$
\left|d_H(L_i x,b_i)-\frac n2\right|<c\sqrt n
\qquad\text{for all }i.
$$

This is [simultaneous_balance](Solution.lean) (claims in [Statement.lean](Statement.lean)). Each $L_i$ can be chosen independently
and can depend on $n$. In particular, the number of Hamming balls of radius
$n/2-c\sqrt n$ required to cover the cube tends to infinity, even when each
ball uses its own basis. The convention $d_H(L_i x,b_i)\le r$ describes the
image of the standard ball under $L_i^{-1}$.

## Relation to the covering problem

[Green, Problem 53, p. 26](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26)
singles out the Hamming model for a question about sumsets of color classes.
[Jaber and Kumar, Theorem 1 and §1.2](https://arxiv.org/abs/2606.07918) exclude
three balls even at radius $r<n/2-7$ and ask for bounds on the number of balls
needed with different bases. At the standard deviation scale the result here
rules out **every fixed number** and bounds the density missed even after
adding all the antipodal balls. The argument does not give a sharp growth rate
or treat a constant gap below $n/2$.

The unrestricted partition question has a separate
[proposed negative solution](https://github.com/lefttosolve2/open-math-agents/pull/297587)
using nonlinear block scores and further colors on the remaining central
region. That construction does not give a bounded covering by Hamming balls.

## Proof

Write $v_p$ for the $kn$ indexed linear functionals giving the coordinates
of the maps. Equal functionals from different bases keep their indices.
Let $\chi_v(x)=(-1)^{v(x)}$. We first show that for every fixed $T>0$,

$$
\mathbb E_x\cos\left(\sum_p a_p\chi_{v_p}(x)\right)\ge -o(1)
\quad\text{uniformly for } |a_p|\le u=T/\sqrt n .
$$

1. **Weighted relations.** For $z$ in the dual space let $R_u(z)$ be the sum
   of $u^{|S|}$ over subsets of indices with $\sum_{p\in S}v_p=z$.
   [Fourier](Fourier.lean) bounds $\sum_z R_u(z)^2$ by a constant depending
   only on $k,T$, also at $2u$. By orthogonality the sum is the second moment
   of $\prod_p(1+u\chi_{v_p})$. Bound the product by an exponential and
   use the largest of the $k$ basis sums, each of which has the usual
   exponential moment of a sum of independent signs.
2. **Short representations.** Fix a length $r$ and an exceptional fraction
   $\eta$. For all but at most $\eta kn$ indices $p$, there is a bounded set
   $B_p$ meeting every representation of $v_p$ by at most $r$ indices.
   Otherwise one can greedily find many disjoint short representations. A
   sparse random sample then spans $v_p$ with probability at least $1/2$.
   Yet a sample of size $s$ spans at most $ks$ indexed functionals, since
   each basis is independent. See [Sampling](Sampling.lean) and
   [Coordinates](Coordinates.lean).
3. **Groups.** Partition the indices by the cosets of the span of those $z$
   with $R_u(z)\ge\tau$. For fixed $\tau>0$ the second moment bounds their
   number, hence the dimension of this span. Each coset contains at most a
   bounded number $D$ of indices. If $p,q$ belong to different groups then
   $R_u(v_p+v_q)<\tau$.
4. **Changing signs.** The sine-cosine expansion and character orthogonality
   leave only zero-sum subsets $S$, with coefficients at most $u^{|S|}$ in
   absolute value. Flipping the signs of whole groups changes only subsets
   with an odd number of indices in some group. Long subsets cost at most
   $2^{-r}R_{2u}(0)$. A group represented at least three times costs in total
   $O(knD^3u^3)$ by charging triples. For a singleton $p$ in its group, the
   other indices of $S$ sum to $v_p$. Exceptional singletons cost
   $u\sum_{p\text{ exceptional}}R_u(v_p)=O(\sqrt\eta)$ by Cauchy–Schwarz
   and multiplicity at most $k$. Each remaining short relation has
   $q\in S\cap B_p$ in a different group, costing at most
   $u^2 R_u(v_p+v_q)<u^2\tau$ per candidate pair. See
   [Weights](Weights.lean) and [Witnesses](Witnesses.lean).
5. **Averaging.** Choose $r$ large, then $\eta$ small, then $\tau$ small
   compared with the resulting bound on $|B_p|$. Finally let $n$ grow.
   The change under any group flips is small. Averaging the flips gives,
   pointwise in $x$, a product of cosines with arguments bounded by $Du$.
   This is nonnegative for large $n$. See [Signs](Signs.lean) and
   [Uniform](Uniform.lean).
6. **Localization.** Put $X_i=(n-2d_H(L_i x,b_i))/\sqrt n$. The estimate
   applies to $\mathbb E\cos(t\cdot X)$ for all bounded $t$, since centers
   just flip signs. For an integer $m$ put $L=m^4$. Expand
   $\prod_i\cos(X_i/m)^L$ using $L$ signs per coordinate. There are at most
   $(L+1)^k$ frequencies. Translate one of largest probability to zero and
   take real parts. This bounds the mean absolute product below by
   $(L+1)^{-k}-o(1)$ for fixed $m$. Outside $|X_i|<2c$ for all $i$, the
   contribution is $O_k(e^{-m})$ for large $m$. Indeed a coordinate in
   $[2c,m]$ in absolute value suffices by quadratic decay of cosine, and
   beyond $m$ the one-coordinate exponential moments suffice. Choose $m$
   first and $n$ last. See [Kernel](Kernel.lean),
   [Localization](Localization.lean), and [Main](Main.lean).
