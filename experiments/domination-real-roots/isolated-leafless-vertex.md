# Graphs with an isolated leafless vertex

Say that a vertex *carries* the leaves adjacent to it, and call a vertex
*leafless* when its degree is at least two and it carries no leaf. A sunlike
graph of order at least three has no leafless vertex, and every vertex that
is not a leaf carries one or two leaves. This note proves Oboudi's conjecture
for graphs that have a leafless vertex far enough from the others.

**Theorem 1.** Let $G$ be a connected graph of order at least 3 with a
leafless vertex $w$ such that

- no other leafless vertex lies within distance 2 of $w$;
- every neighbour of $w$ carries at most three leaves.

Then $D(G,x)$ has a non-real root.

So $G$ is not a counterexample to the conjecture. The theorem covers every
graph with exactly one leafless vertex whose neighbours carry at most three
leaves. The smallest such graph is the path $P_5$, with $w$ at its centre.
[Theorem 2](#neighbours-with-an-odd-number-of-leaves) drops the bound on the
leaf counts when every neighbour of $w$ carries an odd number of leaves.

## A product formula

For $m\ge1$ let $f_m(x)=(1+x)^m+x^{m-1}$. In a connected graph of order at
least 3, every vertex is a leaf, a leafless vertex, or a vertex that carries
$m_v\ge1$ leaves. Let $W$ be the set of leafless vertices, $B$ the set of
vertices that carry leaves, and $M=\sum_{v\in B}m_v$.

Take a set $S$ of vertices and let $R=S\cap(B\cup W)$. A leaf of $v$ is
dominated only by itself or by $v$. If $v\in R$, its leaves are free. If
$v\notin R$, all $m_v$ of its leaves are in $S$, and they dominate $v$. A
leafless vertex $w$ is dominated exactly when $R$ meets its closed
neighbourhood $N[w]$. Put $t_v=x\bigl(\tfrac{1+x}{x}\bigr)^{m_v}$ for $v\in B$
and $t_w=x$ for $w\in W$. Then

$$D(G,x)=x^M\sum_{R\subseteq B\cup W}\ \prod_{u\in R}t_u\cdot
\bigl[\,R\cap N[w]\ne\emptyset\text{ for every }w\in W\,\bigr].$$

Note that $1+t_v=f_{m_v}(x)/x^{m_v-1}$ and $1+t_w=1+x$.

If $W$ is empty, the sum is $\prod_{v\in B}(1+t_v)$, and
$D(G,x)=\prod_{v\in B}x\,f_{m_v}(x)$.

Now let $w$ be as in the theorem. Its closed neighbourhood $N[w]$ meets no
$N[w']$ for another leafless $w'$, because such a $w'$ is at distance at
least 3. So the condition for $w$ depends only on $R\cap N[w]$, and the
conditions for the other leafless vertices depend only on $R\setminus N[w]$.
The neighbours of $w$ are in $B$. The sum splits:

$$D(G,x)=x^M\Bigl(\prod_{u\in N[w]}(1+t_u)-1\Bigr)\,Q(x)
=x^{M-K}\,h_w(x)\,Q(x),$$

where $Q$ is a polynomial in $x$ and $1/x$, $K=\sum_{v\in N(w)}(m_v-1)$, and

$$h_w(x)=(1+x)\prod_{v\in N(w)}f_{m_v}(x)-x^{K}.$$

The constant term of $h_w$ is not zero (see below), so $h_w$ is prime to every
power of $x$. Hence $h_w$ divides $D(G,x)$ in $\mathbb Q[x]$, and every root
of $h_w$ is a root of $D(G,x)$. It remains to show that $h_w$ has a non-real
root.

## Three or more leaves give a non-real root of f_m

This part settles the case without leafless vertices. The coefficients of
$f_m$ are $\binom mk$, except that the coefficient of $x^{m-1}$ is $m+1$. A
polynomial of degree $e$ with only real roots satisfies Newton's inequality
$a_k^2\,k(e-k)\ge a_{k-1}a_{k+1}(k+1)(e-k+1)$. For $f_m$ with $m\ge3$ and
$k=m-2$, the left side minus the right side is

$$\binom m2^2\cdot2(m-2)-\binom m3(m+1)\cdot3(m-1)
=-\tfrac12\,m(m-1)^2(m-2)<0.$$

So $f_m$ has a non-real root when $m\ge3$. A connected graph of order at
least 3 with no leafless vertex therefore has only real roots exactly when it
is sunlike.

## At most 13 real roots for h_w

Let $a$, $b$, and $c$ count the neighbours of $w$ that carry one, two, and
three leaves. Then $a+b+c=\deg w\ge2$, and $h_w$ has degree $1+a+2b+3c$.

The polynomial $h_w$ has no root in $[0,\infty)$. At $x=0$ it equals $2^a$,
or $2^a-1\ge3$ when $b=c=0$. For $x>0$, $f_m(x)>x^{m-1}$ and $1+x>1$, so
the first term of $h_w$ exceeds $x^K$.

For $x<0$ write $h_w=x^K(\varphi-1)$, where

$$\varphi(x)=(1+x)\,(x+2)^a\left(\frac{f_2(x)}{x}\right)^b\left(\frac{f_3(x)}{x^2}\right)^c,$$

with $f_2=x^2+3x+1$ and $f_3=x^3+4x^2+3x+1$. The negative roots of $h_w$
are the solutions of $\varphi=1$, with the same multiplicities. The zeros of
$\varphi$ on $(-\infty,0)$ lie among five points: $-1$, $-2$, the two roots
of $f_2$, and the one real root of $f_3$ (its discriminant is $-31$). Which
of them are zeros depends on which of $a$, $b$, and $c$ are positive. Removing
the zeros leaves at most six open intervals. On an interval where
$\varphi>0$, the solutions of $\varphi=1$ are the zeros of $L=\ln\varphi$,
with the same multiplicities, and

$$L'=\frac1{1+x}+\frac a{x+2}+b\Bigl(\frac{f_2'}{f_2}-\frac1x\Bigr)+c\Bigl(\frac{f_3'}{f_3}-\frac2x\Bigr)=\frac{N(x)}{E(x)},\qquad
E(x)=(1+x)(x+2)\,x\,f_2(x)\,f_3(x).$$

The denominator $E$ has degree 8. Each of the four terms behaves like a
constant over $x$ for large $x$, with constants $1$, $a$, $b$, and $c$. So
$N$ has degree 7 and leading coefficient $1+a+b+c>0$.

Inside an interval, $L'$ is analytic and $N=E\,L'$. Where $E\ne0$, a zero of
$L'$ is a zero of $N$ of the same multiplicity. $E$ can also vanish inside an
interval, at one of the five points that is not a zero of $\varphi$. There
the identity $N=E\,L'$ still holds by continuity, so a zero of $L'$ is a zero
of $N$ of at least the same multiplicity. By Rolle's theorem, each zero of
$L$ of multiplicity $k$ is a zero of $L'$ of multiplicity $k-1$, and $L'$ has
a further zero between any two consecutive zeros of $L$. So an interval holds
at most one more zero of $L$, counted with multiplicity, than zeros of $N$.
Adding over the intervals, $h_w$ has at most $7+6=13$ real roots, counted
with multiplicity.

## The remaining cases

If $1+a+2b+3c\ge14$, the degree of $h_w$ exceeds 13, so $h_w$ has a non-real
root. That leaves the 98 triples with $a+b+c\ge2$ and $1+a+2b+3c\le13$.
`isolated_leafless_vertex.py` counts the real roots of $h_w$ for each of
them exactly with PARI's `polsturm`, and finds fewer real roots than the
degree.

The script also checks the product formula and the divisibility by $h_w$
against a direct count of dominating sets on random graphs. It checks
Newton's inequality for $f_m$ up to $m=60$, and counts the real roots of
$h_w$ for every $a,b\le20$ and $c\le6$. No $h_w$ in that range has more than
4 real roots, so the bound of 13 is far from tight.

```sh
python3 isolated_leafless_vertex.py
```

## Neighbours with an odd number of leaves

**Theorem 2.** Let $G$ be a connected graph of order at least 3 with a
leafless vertex $w$ such that

- no other leafless vertex lies within distance 2 of $w$;
- every neighbour of $w$ carries an odd number of leaves.

Then $D(G,x)$ has a non-real root.

The leaf counts have no bound. Together, Theorems 1 and 2 leave open a lone
leafless vertex only when one of its neighbours carries an even number of
leaves and one carries at least four, possibly the same neighbour.

As before, $h_w$ divides $D(G,x)$. Let $\delta=\deg w\ge2$, let $m_v$ be the
number of leaves of $v\in N(w)$, and let $T$ be the number of distinct values
among the $m_v$. The degree of $h_w$ is $d=1+\sum_vm_v$. The proof shows that
$h_w$ has at most $2T$ real roots, counted with multiplicity. That is less
than $d$. The $T$ distinct odd values sum to at least
$1+3+\dots+(2T-1)=T^2$, and the other $\delta-T$ neighbours add at least
$\delta-T$, so $d-2T\ge T^2-3T+1+\delta>0$.

**A change of variable.** Put $x=1/(u-1)$ and $q_m(u)=u^m+u-1$. Then
$1+x=u/(u-1)$ and $f_m(x)=q_m(u)/(u-1)^m$, so

$$F(u)=(u-1)^d\,h_w\Bigl(\frac1{u-1}\Bigr)=P(u)-Q(u),\qquad
P=u\prod_{v\in N(w)}q_{m_v},\qquad Q=(u-1)^{\delta+1}.$$

Because $h_w(0)\ne0$, $F$ has degree $d$, and $x\mapsto1+1/x$ carries the
roots of $h_w$ to the roots of $F$ with their multiplicities, real roots to
real roots. The intervals $x<-1$ and $-1<x<0$ become $0<u<1$ and $u<0$. Also
$F(0)=(-1)^\delta$ and $F(1)=1$. For $u>1$, $q_m(u)>u-1>0$ and $u>u-1$, so
$P>Q$. Every real root of $F$ therefore lies in $(-\infty,0)$ or in $(0,1)$.

**Increasing terms.** Let $\psi=P/Q$ and

$$\omega_m(u)=\frac{u^m\bigl((m-1)u-m\bigr)}{q_m(u)}.$$

Because $(u-1)q_m'-q_m=u^{m-1}\bigl((m-1)u-m\bigr)$,

$$u(u-1)\,\frac{\psi'}{\psi}=\sum_{v\in N(w)}\omega_{m_v}(u)-1$$

wherever $u(u-1)P(u)\ne0$. The derivative is
$\omega_m'=u^{m-1}B_m/q_m^2$, where

$$B_m(u)=(m-1)u^{m+1}+m(m-1)u^2-(2m+1)(m-1)u+m^2.$$

$B_1=1$. For $m\ge2$, $B_m$ is positive on $(0,\infty)$. For $u\ge1$,
$u^{m+1}\ge u^2$ gives $B_m\ge(m-1)\bigl((m+1)u^2-(2m+1)u\bigr)+m^2\ge m$,
because the quadratic increases on $[1,\infty)$ from its value $-m$ at
$u=1$. For $0<u<1$, $B_m$ exceeds $m(m-1)u^2-(2m+1)(m-1)u+m^2$, whose
discriminant $-(m-1)(3m+1)$ is negative. For odd $m$ and $u<0$, every term
of $B_m$ is positive, and $u^{m-1}>0$. So $\omega_m$ increases strictly on
every interval of $(0,\infty)$ where $q_m\ne0$, and, when $m$ is odd, also on
$(-\infty,0)$.

**Counting.** Let $J$ be an open interval on which $u(u-1)P$ has no zero and
$S=\sum_v\omega_{m_v}$ increases strictly. Then $S'>0$, so $S-1$ has at most
one zero on $J$, and it is simple. The same holds for $\psi'$, because
$\psi'=\psi\,(S-1)/\bigl(u(u-1)\bigr)$ and $\psi\ne0$ on $J$. By Rolle's
theorem, $\psi-1$ has at most two zeros on $J$, counted with multiplicity, and
so does $F=Q(\psi-1)$.

*The interval $u<0$.* For odd $m$, $q_m<0$ on $(-\infty,0)$. So $P$ has no
zero there, $P$ and $Q$ both have the sign $(-1)^{\delta+1}$, and $\psi>0$.
As $u\to0^-$, $\psi\to0$. As $u\to-\infty$, $\psi\to+\infty$ if some
$m_v\ge3$, and $\psi\to2^\delta$ if every $m_v=1$. So $\psi-1$ changes sign on
$(-\infty,0)$ and has an odd number of zeros there, at most two: exactly one.

*The interval $0<u<1$.* This part holds for any leaf counts. Each $q_m$
increases on $(0,\infty)$ from $q_m(0)=-1$ to $q_m(1)=1$, so it has one zero
$r_m$ in $(0,1)$, and $r_m<r_{m'}$ when $m<m'$, because $q_{m'}<q_m$ on
$(0,1)$. The zeros of $P$ cut $(0,1)$ into $T+1$ intervals. On the first,
every $q_{m_v}$ is negative, so $\psi<0$ and $F$ has no zero. On each of the
next $T-1$, $\psi\to0$ at both ends, so $F$ has an even number of zeros, at
most two. On the last, every $q_{m_v}$ is positive, so $\psi$ has the sign
$(-1)^{\delta+1}$. If $\delta$ is even, $\psi<0$ and $F$ has no zero. If
$\delta$ is odd, $\psi$ tends to 0 at the left end and to $+\infty$ at the
right end, so $\psi-1$ changes sign. Its zeros, counted with multiplicity,
are odd in number and at most two: exactly one. In total $F$ has at most $2T-1$ zeros in $(0,1)$.

So $h_w$ has at most $2T$ real roots, which proves Theorem 2. For any leaf
counts, $h_w$ still has at most $2T-1$ real roots below $-1$. Only the
interval $(-1,0)$ resists: for even $m$, $q_m$ has a zero below $-1$ and
$\omega_m$ is not monotone on $(-\infty,0)$.

`odd_leaf_counts.py` checks the identities above exactly for $m\le60$ and
for random leaf counts. It counts the real roots of $h_w$ with multiplicity
for every leaf-count vector with entries at most 15 and $\deg w\le4$, and for
every vector of odd entries at most 31 and $\deg w\le5$. The odd vectors have
exactly one root in $(-1,0)$. Every vector has at most $2T-1$ roots below
$-1$ and at most three in $(-1,0)$.

```sh
python3 odd_leaf_counts.py
```

## Vertices of degree two or three

**Theorem 4.** Let $G$ be a connected graph of order at least 3 with a
leafless vertex $w$ of degree 2 or 3 such that no other leafless vertex lies
within distance 2 of $w$. Then $D(G,x)$ has a non-real root, whatever the
leaf counts of the neighbours of $w$.

The proof tests a necessary condition for real roots on the first few power
sums of the roots. As before, $h_w$ divides $D(G,x)$; let $\delta=\deg w$
and $d=1+\sum_vm_v$. The polynomial $h_w$ is monic of degree $d$ with
$h_w(0)\ne0$, so its reversal is

$$z^dh_w(1/z)=(1+z)\prod_vg_{m_v}(z)-z^{\delta+1},\qquad
g_m(z)=(1+z)^m+z,$$

and equals $\prod_i(1-x_iz)$ over the roots $x_i$ of $h_w$. Let
$p_k=\sum_i(-x_i)^k$, so $p_0=d$. If every $x_i$ is real, then for every real
vector $c$, $\sum_i\bigl(c_0+c_1(-x_i)+c_2x_i^2\bigr)^2=\sum_{j,k}c_jc_kp_{j+k}\ge0$,
so the Hankel matrix $H=(p_{j+k})_{0\le j,k\le2}$ is positive semidefinite
and $\det H\ge0$. It therefore suffices to show $\det H<0$.

Write $g_m(z)=\prod_i(1+\beta_iz)$, so the $\beta_i$ are the negative
reciprocals of the roots of $g_m$. Their power sums $\pi_k$ come from the
series of $\ln g_m$:

$$\pi_1=m+1,\quad\pi_2=3m+1,\quad\pi_3=\tfrac12(3m^2+11m+2),\quad
\pi_4=\tfrac13(2m^3+18m^2+25m+3).$$

Power sums add over the factors, so the product has $\hat p_k=1+\sum_v\pi_k(m_v)$.
Subtracting $z^{\delta+1}$ lowers the coefficient of $z^{\delta+1}$ by one,
and Newton's identities give $p_k=\hat p_k$ for $k\le4$, except
$p_3=\hat p_3-3$ and $p_4=\hat p_4-4\hat p_1$ when $\delta=2$, and
$p_4=\hat p_4+4$ when $\delta=3$.

So $\det H$ is a polynomial of degree 5 in the leaf counts. With
$s_k=\sum_vm_v^k$ its part of degree 5 is

$$s_1\Bigl(\tfrac43s_1s_3-\tfrac94s_2^2\Bigr)
=-s_1\Bigl(\tfrac{11}{12}e_1^4-5e_1^2e_2+9e_2^2-4e_1e_3\Bigr),$$

where $e_k$ are the elementary symmetric functions of the leaf counts. Put
$\sigma=e_1$ and $q=e_2/\sigma^2$. For $\delta=2$, $e_3=0$ and $q\le\frac14$,
and $\frac{11}{12}-5q+9q^2\ge\frac{11}{48}$ on $[0,\frac14]$. For $\delta=3$,
$e_1e_3\le e_2^2/3$ and $q\le\frac13$, and
$\frac{11}{12}-5q+\frac{23}3q^2\ge\frac7{69}$, with equality at
$q=\frac{15}{46}$. So the part of degree 5 is at most $-\kappa\sigma^5$ with
$\kappa=\frac{11}{48}$ or $\frac7{69}$.

Every monomial of degree $k\le4$ with a positive coefficient $c$ is at most
$c\sigma^k$. Let $B(\sigma)$ be the sum of these bounds. Since
$B(\sigma)/\sigma^5$ decreases, $\det H<0$ as soon as $\kappa\sigma^5>B(\sigma)$, which
holds for $\sigma\ge118$ when $\delta=2$ and for $\sigma\ge939$ when $\delta=3$.
If every leaf count is at most 3, Theorem 1 applies. That leaves the vectors
with a count of at least 4 and $\sigma$ below the bound.
`low_degree_leafless_vertex.py` computes $\det H$ exactly for each of them:
3,416 vectors for $\delta=2$ and 22,961,396 for $\delta=3$. It is negative
for all of them but $(1,1,4)$, $(1,2,4)$, $(2,2,4)$, and $(2,2,5)$, and
Sturm's theorem finds a non-real root of $h_w$ for each of those four.

The script also checks the formulas for $\pi_k$ for $m\le60$, the corrected
power sums against the series of $z^dh_w(1/z)$ on random leaf counts, and the
part of degree 5 together with the identity above.

```sh
python3 low_degree_leafless_vertex.py
```

For $\deg w\ge4$ the same determinant is still negative for most leaf
counts, but not when many neighbours carry one or two leaves and one carries
four or five; for instance $(1,1,1,4)$.

## Clusters of leafless vertices

Group the leafless vertices into clusters: the classes of the relation
"within distance 2", closed under chains. Distinct clusters have disjoint
closed neighbourhoods, so the sum of the product formula splits over them:

$$D(G,x)=x^M\prod_{C}P_C(x)\prod_{v}(1+t_v),\qquad
P_C=\sum_{R\subseteq N[C]\cap(B\cup W)}\ \prod_{u\in R}t_u\cdot\bigl[R\cap N[w]\ne\emptyset\text{ for every }w\in C\bigr],$$

where the last product runs over the vertices of $B$ outside every $N[w]$.
Each $P_C$ is a polynomial divided by a power of $x$. So $D(G,x)$ has only
real roots exactly when those vertices carry at most two leaves and the
numerator of every cluster factor has only real roots. $P_C$ depends only
on the edges at the vertices of $C$ and on the leaf counts of their
neighbours. Edges between vertices of $B$ do not matter.

Let $G_C$ be the graph induced on $N[C]$, with the leaves of every vertex of
$N(C)$ attached, and let $M_C$ be the number of those leaves. The leafless
vertices of $G_C$ are the vertices of $C$, and $D(G_C,x)=x^{M_C}P_C(x)$, a
polynomial with integer coefficients. For a cluster of one vertex $w$,
$x^{M_C}P_C=x^{\deg w}h_w$. So $P_C$ has a non-real root whenever $G_C$
does.

The same factorization follows from irrelevant edges, an edge whose removal
leaves $D$ unchanged ([arXiv:2611.37797v1, §4.2][galois]). An edge between
two vertices of $B$ is irrelevant, because each end is dominated by its own
leaves whenever it is not in the dominating set. Removing all such edges
leaves one component for each cluster, which is $G_C$ without its edges
between vertices of $B$ and so has the same polynomial, and a star
$K_{1,m_v}$ for each vertex of $B$ outside every $N[w]$. The polynomial of a graph is the product
over its components, and $D(K_{1,m},x)=x\,f_m(x)$.
The search in [the README](README.md) covers every graph made from a
connected core on at most 8 vertices with at most 4 leaves at each core
vertex, and from a connected core on 9 vertices with at most 2 leaves at each
core vertex. $G_C$ is such a graph when $|N[C]|\le8$ and the vertices of
$N(C)$ carry at most 4 leaves, or when $|N[C]|=9$ and they carry at most 2,
and the search finds a non-real root in each of them. So in a counterexample
to the conjecture, every cluster has a closed neighbourhood of at least 10
vertices, or one of 9 vertices with a neighbour that carries at least 3
leaves, or a neighbour that carries at least 5 leaves. By Theorems 1, 2, and 4, a cluster of one vertex also has degree at least 4,
a neighbour that carries an even number of leaves, and a neighbour that
carries at least 4 leaves. By Theorem 3, a vertex of a larger cluster whose
closed neighbourhood lies in those of all the other vertices of the cluster
also has the last two.
A counterexample has at least one cluster, because
a graph without leafless vertices has only real roots exactly when it is
sunlike.

### Clusters of two vertices

For a cluster $\{w_1,w_2\}$ the factor is $P=ABI-A-B+1$, where $A$, $B$, and
$I$ are the products of $1+t_u$ over $N[w_1]\setminus N[w_2]$,
$N[w_2]\setminus N[w_1]$, and $N[w_1]\cap N[w_2]$. It depends only on
whether $w_1$ and $w_2$ are adjacent and on how many neighbours of each leaf
count lie in each of the three regions, not on the order of the graph.
`leafless_pairs.py` tests every such cluster with at most 7 neighbours with
one leaf, at most 7 with two leaves, and at most 1 with three leaves in each
region: 4,176,900 clusters, the largest of order 119. Each factor has a non-real
root. The script checks the factor against a direct count of dominating sets
on 1,364 small graphs first.

The closest cases found in a scan of adjacent pairs have no neighbour
private to $w_1$. Then $A=1$ and $P=B(I-1)$. $B$ has only real roots, and
$I-1$ is the factor that $w_1$ would have alone, with $w_2$ counted as a
neighbour that carries no leaf. With two common neighbours that carry one
leaf each, $I-1=(x^2+3x+1)(x^2+3x+3)$, so $P$ keeps exactly two non-real
roots however many neighbours $w_2$ has. With 15 private neighbours of
$w_2$ carrying one leaf and 15 carrying two, $P$ has degree 49 and 47 real
roots.

### A vertex dominated within its cluster

In those closest cases $N[w_1]\subseteq N[w_2]$. The factor then reduces to
the factor of $w_1$ alone, and the proofs of Theorems 1 and 2 still apply.

**Theorem 3.** Let $C$ be a cluster of leafless vertices with a vertex $w$
such that $N[w]\subseteq N[w']$ for every $w'\in C$. Suppose that the
neighbours of $w$ that carry leaves all carry at most three leaves, or all
carry an odd number of leaves. Then $D(G,x)$ has a non-real root.

For $X\subseteq N[C]$ let $\Pi(X)$ be the product of $1+t_u$ over $u\in X$.
Inclusion and exclusion over the set $S$ of vertices of $C$ that $R$ fails to
dominate give

$$P_C=\sum_{S\subseteq C}(-1)^{|S|}\,\Pi\bigl(N[C]\setminus N[S]\bigr).$$

For a nonempty $S$ without $w$, $N[S\cup\{w\}]=N[S]$, because $N[w]$ lies in
$N[w']$ for every $w'\in S$. These terms cancel in pairs, and

$$P_C=\Pi\bigl(N[C]\setminus N[w]\bigr)\bigl(\Pi(N[w])-1\bigr).$$

Every $w'\in C$ has $w\in N[w']$, so $w$ is adjacent to the other $c=|C|-1$
vertices of $C$. For $c=0$ the theorem is Theorems 1 and 2, so let $c\ge1$. Its other neighbours carry $m_v\ge1$ leaves each, so

$$\Pi(N[w])-1=\frac{g(x)}{x^K},\qquad
g(x)=(1+x)^{1+c}\prod_vf_{m_v}(x)-x^K,\qquad K=\sum_v(m_v-1).$$

Every nonzero root of $g$ is a root of $D(G,x)$. If $w$ has no neighbour
that carries leaves, then $g=(1+x)^{1+c}-1$ with $1+c=1+\deg w\ge3$, which
has non-real roots. Otherwise let $\delta'\ge1$ be the number of such
neighbours. Then $g(0)\ne0$, and $g$ has no root in $[0,\infty)$, as for
$h_w$.

*Leaf counts at most three.* In the proof of Theorem 1, $\varphi$ gains the
factor $(1+x)^c$ and $L'$ gains $c/(1+x)$. This adds $c\,E/(1+x)$, a
polynomial of degree 7 with leading coefficient $c$, to $N$. So $N$ keeps
degree 7, with leading coefficient $1+c+a+b+c_3>0$, where $a$, $b$, and
$c_3$ count the neighbours with one, two, and three leaves. So $g$ has at most 13 real roots, and
`dominated_leafless_vertex.py` finds a non-real root in each of the 327
cases of degree at most 13.

*Odd leaf counts.* In the proof of Theorem 2 the substitution gives
$F(u)=u^{1+c}\prod_vq_{m_v}(u)-(u-1)^{\delta+1}$ with $\delta=c+\delta'$.
Each neighbour in $C$ contributes $q_0(u)=u$ and the constant $\omega_0=-1$,
so $S$ still increases strictly. For $u<0$, $q_0<0$ like the other factors,
and $F$ has exactly one zero there; as $u\to-\infty$, $\psi\to+\infty$ if
some $m_v\ge3$, and $\psi\to2^{\delta'}$ otherwise. For $0<u<1$, $q_0>0$, so
on the first interval $\psi$ has the sign $(-1)^{c+1}$. If $c$ is even,
$F$ has no zero there. If $c$ is odd, $\psi\to0$ at both ends and $F$ has at
most two zeros there, and none if 1 is a leaf count: the interval is then
$(0,\tfrac12)$, where $|q_m|<1-u$ gives $|\psi|<\bigl(u/(1-u)\bigr)^{1+c}<1$.
The other intervals are as before. So $g$ has at most $2T+2$ real roots, and
at most $2T$ when $c$ is even or 1 is a leaf count. Its degree is
$d=1+c+\sum_vm_v$. Without the leaf count 1, $\sum_vm_v\ge3+5+\dots+(2T+1)=T(T+2)$,
so $d-2T-2\ge c-1+T^2>0$. With it, $\sum_vm_v\ge T^2$, so
$d-2T\ge c+(T-1)^2>0$.

`dominated_leafless_vertex.py` checks the factorization against a direct
count of dominating sets on 400 random graphs with such a cluster. It counts
the real roots of $g$ for odd leaf counts up to 21 with $c\le3$ and at most
four neighbours that carry leaves, and for leaf counts 1 to 3 with $c\le6$,
where no case has more than five real roots.

```sh
python3 dominated_leafless_vertex.py
```

### Clusters whose leafless vertices have degree at least four

The Hankel test of Theorem 4 also works for clusters of any size, as long as
the first power sums of the cluster factor are those of a product.

**Theorem 5.** Let $C$ be a cluster of leafless vertices, each of degree at
least 4. Let the $n$ vertices of $N(C)$ that carry leaves carry $m_v$ leaves
each, and put $s_k=\sum_vm_v^k$. If

$$3\,(3s_2+s_1)^2>4\,(2s_1-n)\,(2s_3+9s_2+s_1),$$

then $D(G,x)$ has a non-real root.

Let $K=\sum_v(m_v-1)$ and $e=|C|+s_1$. In the formula
$P_C=\sum_{S\subseteq C}(-1)^{|S|}\Pi(N[C]\setminus N[S])$, the term of
$S=\emptyset$ gives $x^K\Pi(N[C])=(1+x)^{|C|}\prod_vf_{m_v}(x)$, monic of
degree $e$. A term with $S\ne\emptyset$ gives a polynomial of degree
$e-|N[S]|\le e-5$, because $N[S]$ contains some $N[w]$ with at least five
vertices. So $F_C=x^KP_C$ is monic of degree $e$, its five leading
coefficients are those of the product, and every nonzero root of $F_C$ is a
root of $D(G,x)$.

Let $\beta_i$ be the negatives of the $e$ roots of $F_C$, and $p_k=\sum_i\beta_i^k$.
Then $p_0=e$. By Newton's identities, $p_k$ depends only on the $k+1$
leading coefficients, so for $1\le k\le4$ it equals the power sum of the
product: $p_k=|C|+\sum_v\pi_k(m_v)$, with $\pi_k$ as in Theorem 4 and $|C|$
from the factors $1+x$. For $c(\beta)=(\beta-1)(\beta-\lambda)$ the sum
$\sum_ic(\beta_i)^2$ is a combination of $p_0,\dots,p_4$, so it equals the
same sum over the numbers $\beta$ of the product. There each factor $1+x$
contributes $c(1)^2=0$, and the formulas for $\pi_k$ give, for each $g_m$,

$$\sum_\beta(\beta-1)^2(\beta-\lambda)^2=(2m-1)\lambda^2-(3m^2+m)\lambda+\tfrac13m(2m^2+9m+1).$$

Summing over the carriers,

$$\sum_ic(\beta_i)^2=(2s_1-n)\lambda^2-(3s_2+s_1)\lambda+\tfrac13(2s_3+9s_2+s_1).$$

If $n=0$, the inequality reads $0>0$ and the theorem says nothing. If
$n\ge1$, the leading coefficient $2s_1-n$ is positive, so this quadratic in
$\lambda$ takes a negative value exactly when its discriminant is positive,
which is the inequality of the theorem. A negative value is impossible if
every $\beta_i$ is real. So $F_C$ has a non-real root, and so does $D(G,x)$.

Its terms of degree 4 compare $27s_2^2$ with $16s_1s_3$, so it holds when
the leaf counts are not too spread out. Next to a carrier with $M$ leaves,
every choice of the other leaf counts with total at most $M-1$ satisfies
it, for each $6\le M\le30$. A majority alone is not enough: it fails for
$(4,1,1,1)$, and in general when many carriers have one or two leaves.

`cluster_moment_criterion.py` checks the cluster factor against a direct
count of dominating sets on 300 small clusters of two or three leafless
vertices. On 400 random clusters with leafless vertices of degree at least 4
and leaf counts up to 30, it checks that $p_1,\dots,p_4$ are those of the
product, checks the quadratic in $\lambda$, and finds a non-real root by
Sturm's theorem in each of the 380 clusters that satisfy the inequality. It
also computes the table for one dominant carrier.

```sh
python3 cluster_moment_criterion.py
```

### Clusters whose leafless vertices have high degree

The higher the degrees of the leafless vertices, the more power sums the
cluster factor shares with the product, and the test can use a larger
Hankel matrix.

**Theorem 6.** Let $C$ be a cluster of leafless vertices, and let $\mathcal M$
be the set of leaf counts of the vertices of $N(C)$ that carry leaves.
Suppose some vertex of $N(C)$ carries at least 3 leaves, and every vertex of
$C$ has degree at least $2\sum_{\mu\in\mathcal M}\mu$. Then $D(G,x)$ has a
non-real root.

Let $\delta_0$ be the least degree of a vertex of $C$. As in the proof of
Theorem 5, a term of $P_C$ with $S\ne\emptyset$ gives a polynomial of degree
at most $e-\delta_0-1$, so $F_C=x^KP_C$ and the product
$\Pi=(1+x)^{|C|}\prod_vf_{m_v}$ share their $\delta_0+1$ leading
coefficients, and their power sums $p_k$ agree for $k\le\delta_0$. The
product has at most $s=1+\sum_{\mu\in\mathcal M}\mu$ distinct roots: $-1$ and the
roots of the $f_\mu$. Take $N=s$. Then $2N-2\le\delta_0$, so the
$N\times N$ Hankel matrix $(p_{j+k})_{0\le j,k<N}$ is the same for $F_C$ and
for $\Pi$. By Hermite's theorem, for $N$ at least the number of distinct
roots, this matrix of $\Pi$ has signature equal to the number of distinct
real roots of $\Pi$ and rank equal to the number of distinct roots, so it is
positive semidefinite only if every root of $\Pi$ is real. A factor $f_\mu$
with $\mu\ge3$ has a non-real root, so the matrix is not positive
semidefinite. If every root of $F_C$ were real, the matrix of $F_C$ would be
$\sum_iv_iv_i^{\mathsf T}$ with $v_i=(1,\beta_i,\dots,\beta_i^{N-1})$, which is
positive semidefinite. So $F_C$, and with it $D(G,x)$, has a non-real root.

For a lone leafless vertex the theorem reads: if $w$ has degree at least
twice the sum of the distinct leaf counts of its neighbours, and one of them
carries at least 3 leaves, then $D(G,x)$ has a non-real root. Theorem 5
needs few neighbours with few leaves, and Theorem 6 needs many neighbours
with few distinct leaf counts, so the two cover opposite ends.
`cluster_moment_criterion.py` checks on 60 random clusters of one to three
leafless vertices that the power sums up to order $2N-2$ agree with those of
the product, that the Hankel matrix has a negative eigenvalue by an exact
signature computation, and that Sturm's theorem finds a non-real root.

### Clusters with leafless vertices of degree two or three

Theorem 5 assumed degree at least 4 only so that the cluster factor shares
four power sums with the product. Leafless vertices of degree 2 or 3 shift
the third and fourth power sums by amounts that can be written down.

For $S\subseteq C$ write $N[S]=\bigcup_{w\in S}N[w]$, so $|N[S]|\ge3$. For a
vertex $z$ of $N[C]$ let $m_z$ be its leaf count, with $m_z=0$ for a leafless
vertex. Put

$$D_3=\sum_{|N[S]|=3}(-1)^{|S|},\qquad
D_4=\sum_{|N[S]|=4}(-1)^{|S|}+\sum_{|N[S]|=3}(-1)^{|S|}\sum_{z\in N[C]\setminus N[S]}(m_z+1),$$

over the nonempty $S\subseteq C$. If every vertex of $C$ has degree at least
4, then $D_3=D_4=0$.

**Theorem 7.** Let $C$ be a cluster of leafless vertices, with $n\ge1$,
$s_k$, and $p_1=|C|+s_1+n$ as before. If the quadratic

$$(2s_1-n)\lambda^2-(3s_2+s_1+6D_3)\lambda+\tfrac13(2s_3+9s_2+s_1)+4D_3p_1-4D_4-6D_3$$

takes a negative value for some real $\lambda$, then $D(G,x)$ has a
non-real root.

The term of $S$ in $F_C=x^KP_C$ is $(-1)^{|S|}T_S$ with
$T_S=x^K\Pi(N[C]\setminus N[S])$, a monic polynomial of degree
$e-|N[S]|$. Its next coefficient is $\sum_{z\notin N[S]}(m_z+1)$, which is 0
when $T_S$ is a constant, since
$f_m=x^m+(m+1)x^{m-1}+\dots$, $1+x$ has next coefficient 1, and a carrier in
$N[S]$ contributes the monomial $x^{m-1}$. In the reversed polynomial, whose
coefficients are the elementary symmetric functions $e_k$ of the $\beta_i$,
this changes $e_3$ by $D_3$ and $e_4$ by $D_4$, and leaves $e_1$ and $e_2$
alone. Newton's identities $p_3=e_1^3-3e_1e_2+3e_3$ and
$p_4=e_1p_3-e_2p_2+e_3p_1-4e_4$ then change $p_3$ by $3D_3$ and $p_4$ by
$4D_3p_1-4D_4$. So the sum $\sum_i\bigl((\beta_i-1)(\beta_i-\lambda)\bigr)^2$,
whose coefficients of $p_3$ and $p_4$ are $-2(1+\lambda)$ and 1, gains
$4D_3p_1-4D_4-6(1+\lambda)D_3$ over the value in the proof of Theorem 5,
which gives the quadratic above. A negative value is impossible if every
root is real.

For a lone vertex of degree 2, $D_3=-1$ and $D_4=0$; of degree 3, $D_3=0$
and $D_4=-1$. These are the corrections in the proof of Theorem 4.
`cluster_moment_criterion.py` computes $D_3$ and $D_4$ from the structure of
600 random clusters of one to three leafless vertices of degree 2 or more,
checks the quadratic against the exact power sums of the cluster factor,
and finds a non-real root by Sturm's theorem in each of the 542 clusters
where the quadratic takes a negative value.

### What remains open

Theorems 1 and 2 settle a cluster of one vertex whose neighbours all carry
at most three leaves or all carry an odd number, Theorem 4 settles one of
degree 2 or 3, and Theorem 3 settles a cluster with a dominated vertex whose
neighbours carry at most three leaves or odd numbers. Theorem 5 settles any
cluster whose leafless vertices have degree at least 4 and whose carriers
satisfy its inequality, Theorem 7 extends it to every cluster with the
corrections $D_3$ and $D_4$, and Theorem 6 settles any cluster with a
carrier of three or more leaves whose leafless vertices have degree at least
twice the sum of the distinct leaf counts. A connected counterexample has a
leaf, by the section on pendant edges in the README, so by connectivity
every cluster in it has a neighbour that carries leaves, and $n\ge1$. So in a
counterexample the quadratic of Theorem 7 is nonnegative for every cluster, and every cluster
has only carriers with at most two leaves or a leafless vertex of degree
below twice the sum of the distinct leaf counts. Two cases remain
open: clusters of two or more leafless vertices without a dominated vertex,
and a lone leafless vertex of degree at least 4, or a dominated one of any
degree, with a neighbour that carries an even number of leaves and a
neighbour that carries four or more, in both cases outside Theorems 6 and
7. For a lone vertex
the roots below $-1$ are still at most $2T-1$, and the open part is the
interval $(-1,0)$.

When every carrier has one or two leaves, the product
$(1+x)^{|C|}\prod_vf_{m_v}$ has only real roots, and the cluster factor
shares its first $\delta_0$ power sums with it, where $\delta_0$ is the least
degree of a leafless vertex of $C$. So no test built from power sums of
order at most $\delta_0$ can find a non-real root there; such clusters need
another kind of argument, or higher power sums. A test polynomial that
vanishes at $1$, $2$, and the roots $\frac12(3\pm\sqrt5)$ of
$\beta^2-3\beta+1$ cancels the whole product and leaves only the terms of
$P_C$ with small $N[S]$, so for clusters of low degree its square sum is
decided by those terms alone.

[galois]: https://arxiv.org/abs/2611.37797v1
