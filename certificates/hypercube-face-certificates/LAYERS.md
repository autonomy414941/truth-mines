# Bounding induced paths and cycles using neighboring layers

In the binary hypercube $Q_n$, let $c(n)$ and $s(n)$ be the largest numbers of **edges** in an induced cycle (coil) and an induced path (snake), respectively. We obtain the following unrestricted upper bounds.

| $n$ | Previous $c(n)$ | New $c(n)$ | Previous $s(n)$ | New $s(n)$ |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 222 | **220** | 225 | **221** |
| 10 | 452 | **446** | 456 | **447** |
| 11 | 912 | **898** | 917 | **900** |
| 12 | 1838 | **1808** | 1844 | **1811** |
| 13 | 3698 | **3636** | 3706 | **3639** |

The comparison uses the [previous certificates](weights.json) in this directory. They already improve on [Hashimoto's bounds](https://doi.org/10.5281/zenodo.24916160) in these dimensions. The [nine-dimensional examples](lower-witnesses.json) give $192\le c(9)$ and $191\le s(9)$. The exact maxima remain open.

Two constraints strengthen the earlier face argument. A count across all layers adjoining a three-face must be an integer. Also the distribution of five-faces must come from the facets of six-faces. In the second constraint, the contribution of a facet can depend on which of its occupied vertices have a neighbor across the six-face.

## Sampling and degree terms

Write $T$ for the vertex set of a coil or snake. We may assume $|T|>16(n-3)$ for a coil and $|T|\ge2$ for a snake, since smaller examples satisfy the table. Let $e$ denote the number of endpoints, zero or two. Any subset of the cube with at most $16(n-3)$ vertices meets $T$ in a linear forest, a disjoint union of paths and isolated vertices. Indeed, a cycle in such an intersection would have to contain the entire coil.

Choose a coordinate five-face $H$ uniformly, including the values of the fixed bits. Put $M=T\cap H$ and $p=2^{5-n}$. Then $\mathbb E|M|=p|T|$. A uniform $k$-face inside $H$ is a uniform $k$-face of the whole cube, with $5-k$ of its exterior directions chosen uniformly without replacement. This follows by counting the same number of extensions for each lower face. The analogous statement holds for six-faces.

In a $k$-face $F$ let $A=T\cap F$. Write $B_j$ for the occupied mask in the neighboring layer in exterior direction $j$, using the same coordinate frame. For $v\in A$ with degree $d_A(v)$ in $A$, put

$$
R_k(v,j)=(n-k)\mathbf 1_{v\in B_j}+d_A(v)-2.
$$

Averaged over $j$, this is $-1$ at each endpoint of the whole path and zero elsewhere. For each endpoint, the probability of lying in $F$ is $2^{k-n}$. Given that it lies there, its incident direction is internal with probability $k/n$.

For each of the ten four-dimensional facets of $H$, add $\sum_{v\in A}w(A,v)R_4(v,j)$ to the score. Here $j$ denotes the direction to the opposite facet. Let $W_d$ be the maximum weight for vertices of degree $d$ in $A$, including any assigned zeros. The total expectation of these root terms is at least

$$
-\frac{5pe}{n}\big((n-4)W_0+4W_1\big).
\tag{1}
$$

There is a second term on four-faces. For a union $S$ of $k'\ge2$ components of $A$, let $L_j(S)$ count the components of $B_j$ with two contacts to $A$, both in $S$. Contacts are edges across the layers. Only the ends of a path in $B_j$ can have such edges, and a singleton has at most one. The four-face together with **all** neighboring layers has $16(n-3)$ vertices. In this forest, contracting the selected base components and keeping the connecting paths through the counted components gives a forest on $k'$ vertices. The paths have disjoint interiors outside $A$, so even a loop or a parallel pair would lift to a cycle. Thus $\sum_j L_j(S)\le k'-1$. For any $z(A,S)\le0$, the term

$$
z(A,S)\big((n-4)L_j(S)-(k'-1)\big)
$$

has nonnegative mean. Sum these terms over the selected unions and the ten facets.

## Integer counts around three-faces

Fix a three-face and a frame on it. Put $r=n-3$. Choose any integer function $h$ on **labeled** neighboring masks. It may depend on the occupied base mask $A$. Let $x_j=h(B_j)$ and $L=\sum_j x_j$. A five-face through the base samples a pair $j,k$ of distinct exterior directions. For $x=x_j$ and $y=x_k$ set

$$
K=x^2+2(r-1)xy+y^2,\qquad
K_a=r\big(K-(2a+1)(x+y)\big)+2a(a+1).
$$

Since $\mathbb E K=2L^2/r$ and $\mathbb E(x+y)=2L/r$, for each integer $a$ we have

$$
\mathbb E K_a=2(L-a)(L-a-1)\ge0.
$$

This uses the gap between consecutive integers. For example, take $r=6$ and a hypothetical binary pair law with probabilities $(1,9,9,21)/40$ for $(11,10,01,00)$. The inferred moments $\mathbb E L=3/2$ and $\mathbb E L^2=9/4$ pass the variance test but give $\mathbb E K_1=-1/2$. Such pairs cannot come from a joint distribution on six binary layers.

For each of the forty three-faces of $H$, sum the indicated $uK$ or $uK_a$ terms with $u\ge0$. Use every frame sending the base mask to its least image under cube isometries. These frames depend only on the base, so the averaging argument applies separately in each frame. Summing over them makes the result invariant even when $h$ distinguishes individual vertices.

## Consistency across six-faces

The certificate assigns three signed integers $g(M), b_0(M), b_1(M)$ to each five-face orbit. Write $c_d(M)$ for the count of occupied vertices of internal degree $d$ and $o_d(M,N)$ for the number of those also occupied in the opposite layer $N$. The finite check is that **every** induced linear forest on $Q_6$ satisfies

$$
\sum_{(M,N)}
\left[g(M)+\sum_{d=0}^1 b_d(M)
\big((n-5)o_d(M,N)-(2-d)c_d(M)\big)\right]\ge0,
\tag{2}
$$

with all twelve choices of the first facet. A uniform facet of a uniform six-face is a uniform five-face extended in a uniform exterior direction. The second term in brackets sums $b_d(M)R_5(v,j)$ over vertices of degrees zero and one. Vertices of degree two cannot have an exterior neighbor. Averaging (2) over the six-face and dividing by twelve gives

$$
\mathbb E g(M)\ \ge\
\mathbb E\sum_{v\in M\ \mathrm{endpoint}} b_{d_M(v)}(M)
\ \ge\ \frac{pe}{n}\big((n-5)m_0+5m_1\big),
\tag{3}
$$

where $m_d=\min(\{0\}\cup\{b_d(M)\mid M\})$. This is a lower bound on the mean of $g$. It allows negative values on individual five-faces.

## The length bound

Take $D=10^{16}$ and $D_6=10^{10}$. The integer score is $D|M|$ plus the four-face root and component terms, the three-face terms, and $(D/D_6)g(M)$. If $U$ is the maximum score over five-face linear forests, (1) and (3) and nonnegativity in expectation of all other adjustments give

$$
|T|\le \frac{2^{n-5}U}{D}
 +\frac{e}{n}\left(
 \frac{5((n-4)W_0+4W_1)}{D}
 -\frac{(n-5)m_0+5m_1}{D_6}\right).
\tag{4}
$$

For a path take the floor and subtract one. For a cycle round down to the largest even integer, since the cube is bipartite.

## What is checked

The search used numerical linear programming and violated moment inequalities to suggest weights. Verification uses only the [integer certificate](layers.json), Python's standard library and C++20. No optimizer, eigenvalue test or saved list of feasible extensions is trusted. The full extension check is too large for practical kernel evaluation.

A mask has bit $v$ set for each occupied vertex with binary index $v$. The `root` and `cut` entries $[A,v,w]$ and $[A,S,z]$ use least base masks. The [four-face code](verify_faces.py) expands each specified vertex or component union under the stabilizer of $A$ and counts each distinct image once. The `flags` entries $[A,a,u,h]$ give a least three-face mask, integer shift (or `null` for $K$), multiplier and sparse list of pairs $[B,h(B)]$. Missing coefficients are zero. The `six` entry gives a default $g$ and a list $[M,g,b_0,b_1]$ of overrides. Both $b_d$ default to zero.

The [score verifier](verify_layers.py) uses the complete census from the earlier proof. Among all $2^{16}$ masks on a four-face, 14,911 linear forests fall in 102 orbits. A five-face is described by an ordered pair of opposite four-faces. For each canonical first mask it suffices to try all labeled forest partners, discard induced unions with excess degree or a cycle, and keep the least pair under simultaneous four-cube isometries and all ten directed splits. Indeed, any five-cube isometry sends a facet to a facet and acts simultaneously on the two layers. Conversely these changes of frame are five-cube isometries. This gives 20,594 orbits. The verifier scores every one, and also checks frame independence and (4) with the actual mean score on every five-face of each nine-dimensional witness.

The [extension checker](extensions.cpp) independently indexes the five-face representatives by all directed splits and all transports of the first layer to a fixed representative. It checks for collisions and missing lookups. To cover (2), it proceeds as follows.

1. For each facet orbit, bound its summand from below by minimizing over $0\le o_d\le c_d$ independently and taking the minimum across all ten certificates. If a violation exists, some facet has negative lower bound. Call such an orbit an **anchor**.
2. Orient the least-index anchor of a possible violation as the first facet, in the chosen frame. Try every opposite mask that together with it induces a linear forest. The recursion visits the empty mask and adds vertices in increasing order. The new vertex and all its old neighbors must retain degree at most two, counting vertical edges. If there are two old neighbors, a disjoint-set forest checks whether they are already connected, exactly the condition for creating a cycle. Every prefix of a legal mask is legal, so these tests lose no completion.
3. For each extension, skip it if a smaller anchor is present, in which case that orientation already covers it. Otherwise sum the twelve lower bounds. If the sum is negative, evaluate (2) exactly for all ten certificates. A vertex shared with the opposite layer can only have internal degree zero or one, so testing for an internal neighbor distinguishes the two counts.

The checker visits 898,986,491 labeled completions of 141 anchors, with possible repetitions up to isometry. Each coefficient in (2) has absolute value at most $10^{13}$, checked on input. Twelve summands, each with a constant and at most 32 vertex contributions of magnitude at most $10\cdot10^{13}$, fit in signed 64-bit arithmetic. Python uses arbitrary precision for the remaining scores and (4). The [manifest](manifest.toml) includes rejection tests for a negative flag multiplier and an invalid six-face inequality on the empty mask.
