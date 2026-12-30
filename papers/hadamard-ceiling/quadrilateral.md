# A separate squared-distance construction using only quadrilaterals

The [first-moment proof](geometry.md) is tailored to spectral wire
prices. Here is another solution of the general existence question in
[Tomar, Question 8.1, v2](https://hexagonmath.org/pdf/2612.08893v2).
It gives the sharp squared-distance order for a larger class of
targets, including metrics that have no segments. It uses no clipping,
barycenters, Fourier analysis or tensor theory.

Assume only that a pseudometric $d$ satisfies
$$
 d(a,c)^2+d(b,d')^2\le
 d(a,b)^2+d(b,c)^2+d(c,d')^2+d(d',a)^2.
$$
Write $P(f)$ for the mean squared distance on two independent uniform
inputs. All the energies in this note use squares, without taking
square roots.

## 1. An affine rank-one step

Let $U=\mathbb F_2^m$, $V=\mathbb F_2^n$, $M=V\times V^m$ and
$$
  \Delta_u(v)=(v,(u_i v)_{i=1}^m).
$$
For $g:M\to X$ put $D(c)=\mathbb E_x d(g(x),g(x+c))^2$.
Translation invariance and the quadrilateral on a parallelogram give
$D(c+c')\le D(c)+D(c')$. Hence
$$
 P(g)\le (m+1)\mathbb E_{x,u,v}d(g(x),g(x+\Delta_u(v)))^2.       \tag{1}
$$
Indeed, fix $u$. The sum
$$
 \Delta_u(r+\textstyle\sum_i w_i)+\sum_i\Delta_{u+e_i}(w_i)
       =(r,(u_i r+w_i)_i)
$$
is uniform for independent uniform $r,w_i\in V$. Each coefficient
$r+\sum_i w_i,w_1,\ldots,w_m$ is uniform. Apply subadditivity and
then average $u$. All $m+1$ direction marginals agree.

On $M\times U$ there are two partitions into equal-size fibres. For
the small fibres fix $x$ and vary $u$. For the large fibres fix $u$
and a coset of $\Delta_u(V)$ in $M$ and vary $x$ within that coset.
The map $v\mapsto\Delta_u(v)$ is injective for **every** $u$. Let $L,H$
denote the respective mean energies on resampling within a uniform
fibre. For $q>0$ set $a=1+1/q$, $b=4(q+1)$. Comparing a pair under
two different maps costs
$$
 P(f)\le aP(g)+b\mathbb E_x d(f(x),g(x))^2.                       \tag{2}
$$
This is the triangle inequality and weighted Cauchy–Schwarz. The
same holds for any pair law with uniform marginals.

Fix a common fresh anchor $z$ in place of both second coordinates
and apply (2). This gives
$P(f)\le a\mathbb E_z P(f(\cdot,z))+bL(f)$.
In (1) for a fixed anchor change the anchor to the actual direction
$u$ at both ends of the step, using (2) again and then averaging.
The base point at either end is uniform for every $u$. Thus
$$
 P(f)\le A H(f)+ B L(f),\qquad
 A=a^2(m+1),\quad B=(a(m+1)+1)b.                                 \tag{3}
$$

## 2. Keeping the degree bounded

Use labels $i$ from a $2^k$-element set and integer times $0,\ldots,s$.
For each $t<s$ put a permutation $\pi_t$ on the labels at time $t$
and join each label to itself at time $t+1$. Count each forward
permutation arc once. For any placement $f_t(i)$, set
$$
 D=\sum_{t<s}\mathbb E_i
   [d(f_t(i),f_t(\pi_t i))^2+d(f_t(i),f_{t+1}(i))^2].
$$
Say the diagram controls its initial layer with cost $C$ if
$P(f_0)\le C D$ for every placement and every target as above.
For each $j\le s$ telescoping and Cauchy–Schwarz give
$\mathbb E_i d(f_0(i),f_j(i))^2\le s D$.

Here is the benefit of a common path of times. On an interval of
length $s'$ we can install the same diagram of cost $C'$ separately
on every fibre of a partition of the labels. Its initial fibre
resampling energy is at most $C'$ times the contribution of that
interval to $D$, by averaging. Use $r$ disjoint intervals (sharing
endpoints is allowed) for the same partition. Apply (2) between time
zero and each interval start, then average over starts. The fibre
resampling energy at time zero is at most
$$
  (aC'/r+bs)D.                                                   \tag{4}
$$
No extra edges are needed at an interface. Every time before $s$
still has just one permutation.

For child parameters $(m,s_m,C_m)$ and $(n,s_n,C_n)$, with $m\le n$,
and a positive integer $q$, use the $2^{k}$ labels in (3) with
$k=(m+1)n+m$. Install $q$ copies for the large fibres and one for
the small ones, so $s=qs_n+s_m$. Taking $q$ also in (2), a valid cost
by (3) and (4) is
$$
 C=A(aC_n/q+bs)+B(aC_m+bs).                                      \tag{5}
$$
The term with $C_n$ must be kept accurate. A fixed multiplicative
loss on this term, repeated at every scale, would leave a gap.

## 3. Summing the losses

Start with $k_0=k_1=s_0=s_1=C_0=C_1=1$. A flip on a single bit
works. From stages $i,i+1$ form stage $i+2$ by (5), with $m=k_i$,
$n=k_{i+1}$ and $q=2^i$. Write $w=s_{i+2}=qs_{i+1}+s_i$. Then
$$
 k_{i+2}=(k_i+1)k_{i+1}+k_i,\qquad s_i\le 2^{i^2}.
$$
The latter follows by induction and monotonicity. We have
$k_{i+2}\ge k_i^2$, so $k_{2j+2}\ge2^{2^j}$. In particular
$k_i\ge 2^{4(i+4)^2}$ for $i\ge32$, by checking $32,33$ from $j=15$
and then stepping by two. Hence $s_i^2\le k_i$ for $i\ge32$ and
$q^3 m w^2\le n$ for $i\ge33$, using $n\ge k_{i-1} m$.

Suppose $C_i s_i\le M m$ and $C_{i+1}s_{i+1}\le M n$, $M\ge1$.
The first term of (5) involving a child cost, after multiplication by
$w$, is at most $a^4 (m+1)Mn$ since $w\le a q s_{i+1}$. Also
$a^4\le1+15/q$, $A\le4q(m+1)$ and $B\le24q(m+1)$. The rest after
multiplication by $w$ is
$$
 (A+B)bw^2+BaC_i w
 \le 272 q^2(m+1)M m w^2 \le (272/q)(m+1)M n.
$$
Thus $C_{i+2}s_{i+2}/k_{i+2}\le(1+287/2^i)M$ for $i\ge33$.
The factors have bounded product. Equivalently one can induct on
the increasing allowances $(2-4096/2^i)M_0$, taking $M_0$ large
enough for stages 33 and 34. This gives $C_i s_i\le M_* k_i$
for an absolute $M_*$ and all $i\ge33$.

## 4. The graph

Close each time path to a cycle. Complete the horizontal permutations
to a second permutation on the whole vertex set by also using a
permutation at the last time. For $k=k_i,s=s_i,C=C_i$, compare the
placement at any time to time zero using (2) with parameter one.
The mean squared distance over all vertices is at most $(2C+8s)D$.
The mean over each of the two permutations together, **summed** over
the permutations, is at least $D/(s+1)$. Thus it suffices to add a
constant number of permutations guaranteeing scalar expansion.

For a set of size $j$ in a vertex set of size $N$, $1\le j\le N/2$,
put $r=\lfloor 3j/2\rfloor$. The chance that a uniform permutation
sends the set into a fixed $r$-set equals
$p=\binom rj/\binom Nj\le(3/4)^j$. With 24 independent permutations,
a union bound at size $j$ gives at most
$$
 \binom Nj\binom Nr p^{24}
 \le\binom Nj^3 p^{24}
 \le 4^{3j}(3/4)^{21j}\le 2^{-j}.
$$
Here $\binom Nr\le\binom Nj^2$ since an $r$-set can be expressed
as the union of two $j$-sets. Summing the finite geometric series
gives probability less than one. Choose a family outside the bad
events. Even the forward images of each set of size at most $N/2$
now have union of size at least $3/2$ times its size.

Each permutation contributes one undirected edge out of each vertex,
keeping multiplicities and counting loops twice in the degree.
There are 26 permutations, hence degree 52. With $\mathcal E$ the
mean squared distance on a uniform edge,
$$
 P(f)\le(2C+8s)(s+1)26\,\mathcal E
      \le (4M_*+16)26\, k\,\mathcal E.
$$
The order is $N=(s+1)2^k$, so $k\le\log N/\log 2$ and these orders
are unbounded. This proof alone concerns multigraphs of unbounded
order. The simpler graph conversion and the sharper moment statement
use the [separate argument](degree.md).
