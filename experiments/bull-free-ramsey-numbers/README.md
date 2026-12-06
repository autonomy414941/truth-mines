# Sharp restricted Ramsey numbers for bull-free graphs

Let $M(s,t)$ be the largest order of a finite simple bull-free graph with clique number at most $s$ and independence number at most $t$. The bull is a triangle with two pendant edges attached to different triangle vertices. Throughout, forbidden subgraphs are induced and logarithms are natural.

**Theorem 1.** Uniformly for integers $s,t\ge2$,
$$
 M(s,t)=\Theta\!\left(\frac{s^2t^2}{(1+\log s)(1+\log t)}\right).
$$
Consequently the minimum, over all $n$-vertex bull-free graphs, of the largest clique or independent set has order $n^{1/4}\sqrt{1+\log n}$. Chudnovsky and Safra proved the $n^{1/4}$ lower bound in their Theorem 1.2 and a stronger weighted narrowness result in Theorem 1.3. The two logarithmic factors above give the matching order even when the clique and independence parameters grow at different rates. The endpoint values are $M(1,t)=t$ and $M(s,1)=s$. [Chudnovsky–Safra (2008)](https://doi.org/10.1016/j.jctb.2008.02.005)

**Reusable core & next barrier.** Theorem 2 gives a weighted inequality with constant one. It survives arbitrary graph substitution and hence preserves both logarithms through unbounded decomposition depth. The proof needs a perfect neighborhood or antineighborhood at each vertex of each prime graph in the decomposition. Extending it to a new forbidden prime graph requires a substitute for this local hypothesis that gives both the quadratic slack of Lemma 1 and the logarithmic moment of Lemma 2. In particular this argument leaves the single-forbidden-$C_6$ problem open.

## Weighted form

Write $N(v)$ for the open neighborhood and $A(v)=V\setminus(N(v)\cup\{v\})$. Call a graph **N-perfect** if for each vertex at least one of $G[N(v)]$ and $G[A(v)]$ is perfect. A graph is perfect if each induced subgraph has equal chromatic and clique numbers. N-perfection is hereditary and complement invariant by the perfect graph theorem. A substitution replaces vertices of a graph $H$ with nonempty graphs $G_i$, joining two distinct parts completely exactly when their indices are adjacent in $H$. Let $\mathcal C$ be the class generated from N-perfect graphs by finite iteration of substitution. The class contains all bull-free graphs. Indeed a prime graph has no proper module of size at least two, where a module is a set every outside vertex sees completely or misses. Every prime bull-free graph is N-perfect by Chudnovsky–Safra (1.4, 4.3), also stated as Hajebi's Theorem 2.1. Including the vertex itself among its nonneighbors only adds an isolated vertex and preserves perfection. A nonprime graph is obtained by substituting a proper module into the smaller induced graph retaining just one representative of that module. Induction on the number of vertices proves the assertion. [Chudnovsky–Safra, full text](https://web.math.princeton.edu/~mchudnov/EHbullfree.pdf) · [Hajebi (2026), Theorem 2.1](https://igt.centre-mersenne.org/item/10.5802/igt.23.pdf)

Call nonnegative vectors $x,y$ **feasible** if $x(K)\le1$ for every clique and $y(I)\le1$ for every independent set, where a vector on a set denotes the sum of its entries. Thus each entry belongs to $[0,1]$. For $0\le a\le1$ put
$$
 B_a(z)=z^2(1+a\log(1/z)),\qquad B_a(0)=0.
$$

**Theorem 2.** With $\eta=1/708$, every $G\in\mathcal C$ and every feasible $x,y$ satisfy
$$
                 \sum_{i\in V(G)} B_\eta(x_i) B_\eta(y_i)\le 1. \tag{1}
$$

We first work on N-perfect graphs. For any perfect induced subgraph $P$ and feasible $x,y$, we have $\sum_{i\in P}x_i y_i\le1$. Here is the replication argument. For rational $x$, choose a common denominator $D$ and replace $i\in P$ by a clique of $D x_i$ copies, omitting zeroes. The resulting graph is perfect and has clique number at most $D$. In a proper coloring with at most $D$ colors each color projects to an independent set, and each $i$ occurs in $D x_i$ colors. Summing the $y$-budgets proves the bound. Approximation of $x$ from below suffices for real weights.

For completeness, duplicating a vertex $v$ by an adjacent twin preserves perfection. Only induced subgraphs containing both twins need checking. Let $H$ be such a subgraph with the new twin removed and $k=\omega(H)$. If $v$ lies in a $k$-clique, the new clique number is $k+1$ and one fresh color suffices. Otherwise take the color class $S$ of $v$ in a $k$-coloring of $H$. Every $k$-clique meets $S\setminus\{v\}$. After removing $S$ in the duplicated graph, the remaining graph is isomorphic to $H-(S\setminus\{v\})$ and hence has a $(k-1)$-coloring. Giving $S$ the last color finishes the proof.

### Lemma 1. Slack in the quadratic estimate

Suppose $G$ is N-perfect and $h\ge0$ sums to at most one on each perfect induced subgraph. Write $m=\max_i h_i$ (zero on the empty graph). Then
$$\sum_i h_i^2\le (1+m)/2. \tag{2}$$
This refines the neighborhood induction of Chudnovsky–Safra (4.4). Take $u$ of maximum weight. If $m=1$, every other weight vanishes since every two vertices induce a perfect graph. For $m<1$, pass to the complement if necessary so that $N(u)$ is perfect. Its union with the universal vertex $u$ is perfect, so $\sum_{N[u]} h_i^2\le m$. Each perfect subset of $A(u)$ remains perfect with $u$ adjoined as an isolated vertex. Therefore $h/(1-m)$ on $A(u)$ is feasible for the induction hypothesis. Its maximum is at most $m/(1-m)$, and thus
$$
 \sum_{A(u)}h_i^2 \le \big((1-m)^2+m(1-m)\big)/2=(1-m)/2.
$$
Adding the contributions proves (2), including when $A(u)$ is empty. In particular (2) applies to $h_i=x_i y_i$ by replication.

### Lemma 2. A uniform logarithmic moment

Write $B=B_1$. For an N-perfect graph and feasible $x,y$,
$$\sum_i B(x_i)B(y_i)\le176. \tag{3}$$
Delete vertices with $x_i y_i=0$. Partition the remaining vertices into those assigned a perfect neighborhood and those assigned a perfect antineighborhood, resolving ties arbitrarily. On the first part, take the induced shell $H$ on which $2^{-j-1}<x_i\le 2^{-j}$, for an integer $j\ge0$. Set $r=2^{j+1}$. By the clique budget, every clique of $H$ has fewer than $r$ vertices. Each neighborhood in $H$ is perfect and thus $r$-colorable. In particular its $y$-weight is at most $r$ by summing over its color classes.

We use Davies's weighted local independence theorem. If each neighborhood is fractionally $r$-colorable and the vertex weights $w$ are positive, there is a random independent set $I$ with
$$
 \Pr(i\in I)\ge f\!\left(K(r)\frac{\sum_{v\in N_H(i)}w_v}{w_i}\right),
 \quad K(r)\le 2\log(2r),\qquad
 f(z)=\frac{z\log z-z+1}{(z-1)^2}.
$$
Here $f$ has its continuous endpoint values $f(0)=1$ and $f(1)=1/2$. It decreases, as one sees from $f(z)=\int_0^1(1-t)/(1+(z-1)t)\,dt$. Ordinary $r$-colorability of every neighborhood suffices. [Davies, Theorem 4, equations (1.5)–(1.8) and Lemma 13](https://arxiv.org/html/2609.04654v1)

Choose $w_i=y_i$ and $b_j=2r(j+2)$. The argument of $f$ is at most $b_j/y_i$. Since $b_j\ge8$ and $\log 8>2$, putting $z=b_j/y_i$ gives
$$
 f(z)\ge \frac{\log z-1}{z}\ge\frac{y_i}{b_j}(1+\log(1/y_i)).
$$
The first bound follows by enlarging the denominator to $z^2$ and dropping the positive $1$ in the numerator. The expected $y$-weight of $I$ is at most one, so $\sum_{i\in H} B(y_i)\le b_j$. On the shell, $B(x_i)\le4^{-j}(j+2)$ since $x_i^2\le4^{-j}$ and $\log(1/x_i)<(j+1)\log 2$. Its total contribution is at most $4(j+2)^2/2^j$. Summing gives $88$ since $\sum_{j\ge0}(j+2)^2/2^j=22$. On vertices assigned a perfect antineighborhood apply the same argument in the complement with $x,y$ interchanged. This proves (3).

### Recovering constant one

For $0\le a,s,t\le1$, $B_a(st)\le B_a(s)B_a(t)$ since $1+a(U+V)\le(1+aU)(1+aV)$ for nonnegative $U,V$. Also $B(z)\le z$ by $\log(1/z)\le1/z-1$. Assume some $h_i>0$ and choose $u$ with $m=x_u y_u$ maximal. On $N(u)$, dividing $x$ by $1-x_u$ preserves the clique constraints because every clique there extends by $u$. On $A(u)$ the analogous scaling divides $y$ by $1-y_u$. When a divisor vanishes, the corresponding side contributes zero. Applying (3) to the two induced subgraphs and using submultiplicativity gives
$$
 \sum_{i\ne u} B(x_i)B(y_i)
 \le176\big(B(1-x_u)+B(1-y_u)\big)\le352(1-m).
$$
Put $U=\log(1/x_u)$, $V=\log(1/y_u)$ and $L=U+V=\log(1/m)$. At $u$ the extra contribution over $m^2$ is $m^2(L+UV)$. As $mL\le1-m$ and $UV\le L^2/4$, this is at most $2(1-m)$. Hence
$$
 \sum_i\big(B(x_i)B(y_i)-h_i^2\big)\le354(1-m).
$$
The corresponding excess with $B_\eta$ is at most $\eta$ times this bound, by expansion and $\eta^2\le\eta$. With $354\eta=1/2$, (2) gives (1). All-zero products satisfy (1) directly.

### Substitution and sharpness

Suppose (1) holds in $H$ and in each $G_i$. In their substitution, let $X_i$ be the maximum $x$-weight of a clique of $G_i$ and $Y_i$ the maximum $y$-weight of an independent set of $G_i$. Combining maximizing sets shows that $X,Y$ are feasible on $H$. Within a part with $X_iY_i>0$ the normalized weights $x/X_i,y/Y_i$ are feasible. Applying submultiplicativity and (1) in the part bounds its total by $B_\eta(X_i)B_\eta(Y_i)$. Parts with $X_iY_i=0$ have zero contribution. Summing and applying (1) on $H$ proves Theorem 2 at every substitution depth.

Set $x_i=1/s,\ y_i=1/t$ in (1) for a graph counted by $M(s,t)$. This gives the explicit upper bound
$$ M(s,t)\le \frac{s^2t^2}{(1+\eta\log s)(1+\eta\log t)}. $$
For the lower bound use triangle-free graphs $T_k$ with independence number at most $k$ and order at least $c k^2/(1+\log k)$ for some absolute $c>0$ and every integer $k\ge1$. This is the lower bound for $R(3,k+1)$ due to Kim, with an improved constant from the triangle-free process. Decreasing $c$ covers small $k$. [Kim (1995)](https://doi.org/10.1002/rsa.3240070302) · [Fiz Pontiveros–Griffiths–Morris](https://arxiv.org/abs/1302.6279v2) · [Bohman–Keevash](https://people.maths.ox.ac.uk/keevash/papers/r3t.pdf)

The bull and its complement both contain a triangle, and the bull is prime. To see primeness, label its triangle $a,b,c$ and its leaves $d,e$ adjacent to $a,b$ respectively. A module containing any pair must absorb each outside vertex distinguishing two of its members. Starting with $a,b$ forces $d,e$, then $c$. Starting with $d,e$ forces $a,b$. The pairs $a,c$ and $a,d$ force $d$ and $b$, respectively, and $a,e$ forces $d$. The pair $c,d$ forces $b$ and then $e$. These pairs and their images under the reflection exchanging $a,b$ and $d,e$ exhaust the pairs. Thus substitution preserves bull-freeness, since the intersection of an induced bull with any part would be a module in the bull.

We use the construction given by Chudnovsky after Theorem 2.3 in her survey, taking the two triangle-free factors at separate scales for rectangular parameters. [Chudnovsky, §2](https://arxiv.org/html/1606.08827v1)

Take $T_{\lfloor t/2\rfloor}$ and substitute a copy of the complement of $T_{\lfloor s/2\rfloor}$ for each vertex. This graph is bull-free. Clique numbers multiply under uniform substitution, as do independence numbers. Consequently its clique number is at most $2\lfloor s/2\rfloor$ and its independence number is at most $2\lfloor t/2\rfloor$. Its order gives the lower bound of Theorem 1, with an absolute constant since $\lfloor k/2\rfloor\ge k/3$ for integers $k\ge2$.

Finally put $h=\max(\omega,\alpha)$. The upper bound on $M(h,h)$ gives $\log h\ge(\log n)/4$ and $h\ge n^{1/4}(1+\eta\log h)^{1/2}$. Conversely take $s=t=\lceil C n^{1/4}\sqrt{1+\log n}\rceil$ with a sufficiently large absolute $C$. The constructed graph then has at least $n$ vertices. Restricting to any $n$ vertices gives the matching bound.

## Verification and sources

The two standard-library checkers replay finite controls and the numerical constants used in the proofs. The review and literature records are in [audit.md](audit.md), [sources.md](sources.md) and [prior-work.md](prior-work.md).

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~
