# Permutation matrices are isolated stars in every order at least three

Let $n\ge3$. There is a relative neighborhood of each permutation matrix in $\Omega_n$ containing no other star. Consequently the set of stars has at least $n!$ singleton connected components. In particular it is disconnected and cannot be star-shaped in the usual geometric sense.

Row permutations preserve the permanent and act bijectively on the polytope. It suffices to prove isolation at the identity, which [is a star](README.md). For a matrix $D$ with zero row and column sums, let $Q_B(D)$ be the coefficient of $t^2$ in $\operatorname{per}(B+tD)$. If $B+tD\in\Omega_n$ for all sufficiently small positive $t$ and $Q_B(D)<0$, then $B$ is not a star. Indeed the excess at the midpoint of the chord with endpoints $B$ and $B+tD$ equals $-t^2Q_B(D)/4+O(t^3)$.

At the identity, only choosing two diagonal terms in the identity permutation or the two exchanged entries in a transposition can contribute to second order. Thus
$$
 Q_I(D)=\sum_{i<j}(D_{ii}D_{jj}+D_{ij}D_{ji}).
$$
Choose any directed simple cycle of length $k\ge3$, write $C$ for its permutation matrix minus $I$, and let $T$ be the transposition of two consecutive vertices minus $I$. Then
$$
 Q_I(T-aC)=2-(2k-1)a+\frac{k(k-1)}2a^2.
$$
Indeed $Q_I(T)=2$, $Q_I(C)=\binom k2$, and the cross coefficient counts $2(k-1)$ ordered pairs of distinct diagonal locations plus one pair of oppositely oriented off-diagonal entries. At $a=(2k-1)/(k(k-1))$ the value is $-1/(2k(k-1))$.

For fixed $n$ there are finitely many choices of cycle and consecutive transposition. By polynomial continuity there is a common relative neighborhood of $I$ on which the diagonal stays positive and $Q_B(T-aC)<0$ for every one of these choices. Also $Q_B(-D)=Q_B(D)$.

Take any $B\ne I$ in that neighborhood. Some off-diagonal entry is positive, since otherwise all row sums force $B=I$. The positive off-diagonal entries contain a directed simple cycle. At each vertex the total incoming and outgoing off-diagonal weights are equal, so following positive edges from any positive edge eventually repeats a vertex. If the cycle has length at least three, choose it for $C$ and use $D=T-aC$. Every negative off-diagonal entry of $D$ lies on the chosen cycle, where $B$ is positive. If the cycle has length two, take its transposition for $T$, extend that pair by a third vertex to a directed three-cycle, and use $D=aC-T$ with $a=5/6$. Now negative off-diagonal entries can occur only on the given two-cycle. In both cases the negative entries of $D$ are supported on positive entries of $B$ and row and column sums of $D$ vanish. A small positive step is feasible and has the required negative curvature. This proves isolation.

This argument uses the full relative neighborhood in the polytope. A disconnected intersection with a line segment alone would not imply disconnectedness of the whole set.
