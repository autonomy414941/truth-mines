# Exactly which points of the transposition edge are stars?

Let $P$ exchange the first two coordinates and $B_b=(1-b)I_3+bP$. Then
$$
 B_b\text{ is a star in }\Omega_3
 \quad\Longleftrightarrow\quad b\in\{0,1\}\cup[1/16,15/16].
$$
The [endpoint counterexamples and the proof for permutations](README.md) leave the closed middle interval to prove. Exchanging rows one and two reflects $b$ about $1/2$. It suffices to take $c=1-2b\in[0,7/8]$.

## From the polytope to three tetrahedra

Use the affine coordinates $(v,r,s,h)$ from the [central-block proof](central-block.md). At $B_b$ they equal $(0,0,0,c)$. Extend any nonconstant feasible ray from $B_b$ to its last point $A$ in the polytope. Along this segment it suffices to check the chord inequality from $B_b$ to $B_b+u(A-B_b)$ for every $0\le u\le1$. Write
$$
 8p(B_b+w(A-B_b))=p_0+p_1w+Q_c w^2+Cw^3.
$$
At chord parameter $t$ the deficit multiplied by eight is $u^2t(1-t)[Q_c+u(1+t)C]$. Since $0\le u(1+t)\le2$, the two inequalities $Q_c\ge0$ and $Q_c+2C\ge0$ suffice (and follow by taking limits if every chord inequality holds).

Write $q=h-c$ at $A$. Substituting $(wv,wr,ws,c+wq)$ in the permanent polynomial gives
$$
\begin{aligned}
 Q_c&=4q^2-8cqv+9v^2-r^2-s^2+4crs,\\
 C&=-4q^2v+4qrs+3(r^2+s^2)v-3v^3 .
\end{aligned}
$$
Since $|r|,|s|\le v$, we have
$$ Q_c\ge4(q-cv)^2+(7-4c-4c^2)v^2\ge4(q-cv)^2+\tfrac7{16}v^2.$$
It remains to bound $H=Q_c+2C=8F(B_b,A)$ below by zero at the last point.

At least one initially positive entry must vanish at the last point. Indeed the decreasing entries determine the finite upper bound on the ray parameter, and each was positive initially. Only entries $11,22,12,21,33$ are positive at $B_b$. Simultaneously exchanging the first two rows and columns preserves $B_b$, the permanent and $H$. We therefore need just the three faces $a_{11}=0$, $a_{12}=0$, $a_{33}=0$.

Each face is the convex hull of the four permutation matrices avoiding its specified entry. To see this, the support of a doubly stochastic matrix satisfies Hall's condition by summing the rows in any subset and using unit column sums. Subtract the least positive weight on a supported perfect matching times its permutation matrix. If the residual is nonzero, divide by its common row sum and repeat. The support strictly shrinks at each step. The resulting convex combination uses only permutations avoiding the specified zero. Thus the standard three-simplex of convex coefficients covers the whole face.

## Rational certificate for the three face inequalities

The polynomial $H$ has degree at most three in $A$ and at most two in $c$ (the $c^2v$ terms in these formulas have degree one in $A$). On the product of a tetrahedron and an interval, it has $\binom{6}{3}\cdot3=60$ Bernstein coefficients in bidegree $(3,2)$. Each Bernstein basis element is nonnegative and the basis sums to one. Nonnegative coefficients certify $H\ge0$ everywhere, including on the boundary.

Here are the coefficient and subdivision rules, which also specify the [certificate](facet-trees.txt) independently of the [checker](verify_facets.py). For fixed $c$ and three vertices $X,Y,Z$ with repetitions allowed, the cubic coefficient with those three indices is the symmetric affine polarization
$$
 \frac{27H((X+Y+Z)/3)-8\sum_{\{U,V\}}H((U+V)/2)+H(X)+H(Y)+H(Z)}6 .
$$
The sum contains the three indexed pairs. This follows by homogenizing $H$ to degree three in barycentric coordinates and extracting its symmetric trilinear form. For each triple the coefficients on an interval of $c$ are $L,\,2M-(L+R)/2,\,R$, where $L,M,R$ are the triple's values at the left endpoint, midpoint and right endpoint, respectively. Multilinearity gives the child coefficients when a vertex or interval endpoint moves.

Use zero-based permutation indices and lexicographically ordered image tuples. The permutation with image tuple $p$ has its row $i$ entry equal to one in column $p_i$. Use the full interval $[0,7/8]$ on every initial simplex. Split the face $a_{12}=0$ (one-based matrix indices) at $19I_3/20+C_-/20$ on the edge from $I_3$ to the permutation $C_-$ with zero-based images $(2,0,1)$. This split puts a zero of $H$ at $c=7/8$ at a vertex. The four certificate lines describe, in order, the $a_{11}=0$ face, the two pieces of $a_{12}=0$, and the $a_{33}=0$ face. For the initial edge split the first child replaces the identity vertex by the split point and the second replaces the cycle vertex.

Each line is a binary tree in preorder. A dot certifies a leaf. The token `c` bisects the interval of $c$ and visits the lower interval first. The token `ij` bisects the edge of the current tetrahedron between vertices $i,j$, visiting first the child with vertex $i$ replaced by the midpoint, then that with vertex $j$ replaced. Both children inherit the other vertices in order. Each such pair of closed children covers the parent, since transferring the smaller of the two barycentric weights to an equal mixture leaves a representation in one child. The same covering property holds for the initial split at any interior ratio by comparing the weights after division by that ratio and its complement.

The four leaf counts are $4,76,88,4$. Every one of the $10\,320$ rational coefficients on these leaves is nonnegative. This proves the sufficiency statement for the full closed interval. The star set in $\Omega_3$ is consequently nonconvex, and its intersection with this edge has exactly three connected components.
