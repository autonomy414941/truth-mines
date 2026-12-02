# Weighted forests of the cube

Give each edge \(g\) of the three-dimensional cube a positive activity \(x_g\), and give each forest \(F\) probability proportional to \(\prod_{g\in F} x_g\).

**Theorem.** Every pair of distinct cube edges has strictly negative covariance at arbitrary positive activities.

**Corollary.** Every pair of distinct edges in any subdivision of the cube has strictly negative covariance at arbitrary positive activities.

## Integer coefficient certificate

For marked edges \(e,f\), let \(F_{ab}\) be the forest generating polynomial in the ten background variables with the marked edges required to have indicators \(a,b\). Exclude the weights of the marks from these polynomials. Let \(Z=F_{00}+x_eF_{10}+x_fF_{01}+x_ex_fF_{11}\). Expanding the covariance gives

\[
\operatorname{Cov}(\mathbf 1_e,\mathbf 1_f)
=-\frac{x_e x_f}{Z^2}\Delta,
\qquad
\Delta=F_{10}F_{01}-F_{00}F_{11}.
\]

Every variable has degree at most two in \(\Delta\). Over an interval \([l,h]\), substitute \(x=(lu+hv)/(u+v)\) and multiply by \((u+v)^2\). A coefficient triple \((a,b,c)\) for \(1,x,x^2\) becomes

\[
(a+lb+l^2c,\quad 2a+(l+h)b+2lhc,\quad a+hb+h^2c)
\]

for \(u^2,uv,v^2\). Applying this operation along all ten variables gives a polynomial in the ten pairs \((u_g,v_g)\). The verifier checks that every coefficient is nonnegative and that the coefficient of \(\prod_g v_g^2\), which equals \(\Delta(h_1,\ldots,h_{10})\), is positive. For \(l_g<x_g\le h_g\) take \(u_g=h_g-x_g\) and \(v_g=x_g-l_g>0\). The positive term survives because every \(v_g\) is positive. Dividing by the positive denominators gives \(\Delta>0\).

Label the cube vertices by the integers 0 through 7 in binary. Edges join vertices differing in one bit. The verifier uses coordinate permutations and binary translations to partition the 66 unordered pairs, with the first edge fixed at `01` in the representatives. The table gives the background edges whose intervals are split into \((0,1]\) and \((1,3]\). Each of the other edges has interval \((0,3]\).

| Second edge | Pair type | Orbit size | Split edges | \(\Delta(3,\ldots,3)\) |
| --- | --- | ---: | --- | ---: |
| `02` | Incident | 24 | None | 9,328,862,916 |
| `23` | Parallel in a common face | 12 | None | 6,726,754,116 |
| `67` | Opposite parallel | 6 | `23`, `45` | 1,638,185,796 |
| `26` | Skew | 24 | `02` | 857,553,156 |

For the first two rows, the verifier also checks that the original coefficients of \(\Delta\) are nonnegative and one is positive.

The verifier constructs the four sectors by enumerating the \(2^{12}\) edge sets and rejecting any set that closes a cycle in union-find. It encodes a monomial by its exponent vector in base three, so the two products are computed by adding array indices. For each representative it checks the full arrays over the integers. The script uses only the Python standard library.

```sh
python3 experiments/uniform-connected-subgraphs/verify_cube_forests.py
```

## Cycle squares for opposite parallel edges

Take \(e=01\) and \(f=67\), oriented from the smaller vertex to the larger one. For a background forest \(A\), keep it if adding either mark alone preserves acyclicity and adding both creates a cycle \(C(A)\). This is equivalent to the endpoints of \(e\) lying in distinct components of \(A\), with the endpoints of \(f\) lying one in each of those components. Write \(B(A)=C(A)\setminus\{e,f\}\). The sign \(c(S,A)\) is positive if 0 and 6 belong to the same component of \(A\), and negative otherwise, with one rule for changing signs.

For \(B(A)=\{02,15,23,37,45,46\}\), reverse the sign when \(S\) is \(\{23\}\), \(\{45\}\), or \(\{23,45\}\). Use the component sign in every other case. The verifier checks the identity

\[
\Delta=\sum_{S} x^S\left(\sum_{A:\ S\subseteq B(A)} c(S,A)x^{A\setminus S}\right)^2,
\]

where \(S\) ranges over subsets of the background edges and \(x^S=\prod_{g\in S}x_g\). The cycle is recovered by deleting each edge of \(A\) in turn and asking whether the remaining graph with both marks is acyclic. Its background edges are exactly the successful deletions. The verifier expands the squares and checks every coefficient against the forest sectors.

For each of the six cycles \(C\) through both marks, use \(S=C\setminus\{e,f\}\). A cycle containing these edges and both marks must be \(C\) itself. The orientation sign is constant on its forests, and no sign reversal applies to the full cycle. The term \(A=S\) contributes a constant of absolute value one. Thus the identity gives \(\Delta\geq\sum_{C\ni e,f}x^{C\setminus\{e,f\}}>0\) at positive activities.

## Gram certificate for the skew pair

Take the representative \(e=01, f=26\). The certificate writes its Rayleigh difference as

\[
\Delta=P^2+R(x)+D^{-1}\sum_b x^{S_b}v_b(x)^{\mathsf T} H_b v_b(x).
\]

Here \(P^2\) is the degree-twelve spanning-tree square described below, \(R\) has nonnegative coefficients and a positive degree-four coefficient, and \(D\) is a positive integer. Each \(H_b\) is a symmetric integer matrix with positive leading principal minors. Sylvester's criterion gives positive definiteness, so each summand is nonnegative at positive activities. The degree-four term of \(R\) gives strict positivity.

The [certificate file](cube-skew-gram.jsonl) starts with \(D=2^{21}\). Each following line is a JSON array with the total degree, the monomial index of \(x^{S_b}\), the entries of \(v_b\), and the upper triangle of \(H_b\) in row order. Each polynomial entry is a list of pairs giving a monomial index and its coefficient. The indices use base three, with the least significant digit first, in the background edge order `02, 04, 13, 15, 23, 37, 45, 46, 57, 67`. Every monomial inside \(v_b\) is squarefree and disjoint from \(S_b\). The verifier checks those conditions and the degree before it adds the indices in a product.

The verifier recomputes \(\Delta\) from the four forest sectors and checks that \(P^2\) matches its degree-twelve part. It checks the leading principal minors of every \(H_b\) by fraction-free elimination. It then subtracts the expanded blocks from \(D(\Delta-P^2)\) and checks the coefficients of the remainder. The blocks cover degrees seven through eleven, with respective counts 109, 269, 354, 308, and 178. Semidefinite optimization was used to find candidate matrices. The certificate checks use integer arithmetic and the Python standard library.

```sh
python3 experiments/uniform-connected-subgraphs/verify_cube_forests.py
python3 experiments/uniform-connected-subgraphs/verify_unrestricted_cube_activities.py
```

The four orbits in the table exhaust the pairs. The first script checks that the incident and face-parallel pairs have nonnegative Rayleigh coefficients with a positive term and verifies the opposite-parallel cycle squares. The second script checks the skew certificate.

## Bounding ratios at every scale

The following three sections give separate certificates for restricted activities. The Gram certificate above handles arbitrary positive activities on the skew pair.

Write \(x_g=s y_g\) for the background activities, with \(s=\min_g x_g\). Write \(\Delta_k(y)\) for the part of total degree \(k\), so that

\[
\Delta(sy)=\sum_{k=0}^{12} s^k\Delta_k(y).
\]

A forest on eight vertices has at most seven edges. The degrees of \(F_{00},F_{10},F_{01},F_{11}\) are therefore at most \(7,6,6,5\), respectively. For the opposite parallel and skew orbits the verifier checks the identity \(\Delta_{12}=P^2\) over the integers. For marked edges \(ab,cd\), take \(P\) to be the sum of the background monomials of spanning two-component forests pairing \(a,c\) and \(b,d\), minus the sum for the other pairing \(a,d\) and \(b,c\). In each pairing the two pairs lie in different components. This is the spanning-tree Rayleigh square. [Çiçeksiz and Ravichandran, Section 2](https://arxiv.org/html/2610.00549v1#S2)

For each lower-degree part with a negative coefficient, apply the coefficient transformation above to the box \([1,10]^{10}\). Subdivide a box if its transformed coefficients still include a negative entry. For a transformed triple \((a,b,c)\), the two half intervals have triples

\[
(4a,\,4a+2b,\,a+b+c),\qquad
(a+b+c,\,2b+4c,\,4c).
\]

These follow by substituting \((u,v)=(p+q/2,q/2)\) and \((p/2,q+p/2)\), respectively, and multiplying by four. The verifier tries each coordinate and bisects along the one leaving the fewest negative coefficients in the two child boxes. Each successful leaf has all coefficients nonnegative, including the coefficients for the closed boundary of the box. The two children cover the parent, so the checked leaves prove \(\Delta_k(y)\geq 0\) throughout the original box. The degree-four part has nonnegative coefficients and a positive one, which gives strict positivity of \(\Delta(sy)\) for every \(s>0\).

| Pair type | Degree 7 | Degree 8 | Degree 9 | Degree 10 | Degree 11 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Opposite parallel | 0 | 1 | 1 | 1 | 29 |
| Skew | 1 | 1 | 1 | 3 | 44 |

Zero boxes means the original coefficients already give nonnegativity. The verifier counts the leaves for each other degree.

## Two background activities

For a skew pair, let each background edge have either activity \(a\) or activity \(b\). Swapping the labels lets us give the last edge activity \(b\), leaving \(2^9=512\) assignments, including a common activity. For each assignment and each homogeneous part of degree \(d<12\), collect monomials into a bivariate polynomial \(P_d(a,b)=\sum_{k=0}^d c_k a^k b^{d-k}\).

When \(a\ge b>0\), write \(a/b=1+z\) with \(z\ge0\). The coefficient of \(z^j\) in \(P_d(a,b)/b^d\) is \(\sum_{k\ge j}c_k\binom{k}{j}\). For \(b\ge a>0\) the same substitution uses the reversed coefficients. Integer coefficient checks give nonnegativity in both regions. The shift is needed only for two assignments in degree ten and 46 assignments in degree eleven. The degree-twelve square remains nonnegative after substitution, and the degree-four part is strictly positive, so the Rayleigh difference is strictly positive.

## Three background activities

Partition the ten background edges into three nonempty groups. There are 9,330 unordered partitions. The verifier chooses the group containing the first edge, then the group containing the first remaining edge, and uses the rest as the third group. For each partition it collects each homogeneous part of degree \(d<12\) in three activities. It checks the six assignments of the ordered values \(a\le b\le c\) to the groups. Equal values are allowed, so a weight assignment with fewer than three values is also covered.

Set \(b=a+t\) and \(c=a+t+u\) with \(t,u\ge0\). The coefficient at \(t^i u^j\) contributed by \(a^{d-h-k} b^h c^k\) is \(\binom{k}{j}\binom{h+k-j}{i}\), with the remaining power of \(a\) determined by \(d\). This follows by expanding \(c^k\) in \(u\) and then expanding \((a+t)^{h+k-j}\) in \(t\).

For a negative term \(M\) in a shifted polynomial, the verifier looks for two positive monomials \(P,Q\) whose exponents average to that of \(M\), so \(PQ=M^2\). It allocates portions \(\alpha,\beta\) of their coefficients to cover a portion \(\gamma\) of the negative coefficient. The integer check \(4\alpha\beta\ge\gamma^2\) guarantees \(\alpha P+\beta Q\ge\gamma M\) by the arithmetic–geometric mean inequality. Budgets are in units of \(1/1024\) of a coefficient and can be used only once. A successful check covers the entire negative coefficient of every term.

Two ordered partitions in degree eleven use a bound with thirds. Write \(M_{i,j}=a^{11-i-j}t^iu^j\), \(P=M_{6,4}\), and \(Q=M_{9,1}\). Then \(M_{7,3}=(P^2Q)^{1/3}\) and \(M_{8,2}=(PQ^2)^{1/3}\). The verifier checks that subtracting

\[
  2(2P+Q-3M_{7,3})+(P+2Q-3M_{8,2})
\]

from three times the shifted polynomial leaves nonnegative coefficients. Both bracketed polynomials are nonnegative by the same inequality with three terms.

The degree-twelve square is unchanged as a nonnegativity certificate. The degree-four part is strictly positive at positive activities. Thus the full Rayleigh difference is positive for each partition.

```sh
python3 experiments/uniform-connected-subgraphs/verify_three_cube_activities.py
```

## Subdividing the edges

Start with independent edge selections on the subdivision, with probabilities \(r_i=x_i/(1+x_i)\), then condition on the selected set being a forest. For a path \(P\) replacing a cube edge, let \(Y_P\) indicate that every edge on it was selected, and put \(t_P=\prod_{i\in P}r_i\). A cycle in the subdivision uses entire replacement paths. Consequently the vector \(Y\) under the conditioned law is a weighted forest on the cube with effective activities

\[
\frac{t_P}{1-t_P}
=\frac{\prod_{i\in P} x_i}{\prod_{i\in P}(1+x_i)-\prod_{i\in P} x_i}.
\]

An effective activity is at most each activity on its path, since \(t_P\le r_i\). The formula is the usual series reduction for the weighted forest measure. [Huang, Lemma 6.3](https://arxiv.org/html/2311.00965v1#S6)

Given \(Y\), selections on separate paths are independent. On path \(P\), the conditional expectation of the indicator \(X_i\) of edge \(i\) is \(q_i+(1-q_i)Y_P\), where \(q_i=(r_i-t_P)/(1-t_P)<1\). Thus for edges on different paths \(P,Q\), the covariance is \((1-q_i)(1-q_j)\operatorname{Cov}(Y_P,Y_Q)\). The theorem makes this strictly negative at all positive effective activities.

For distinct edges \(i,j\) on one path \(P\), write \(t=t_P\) and \(p=\Pr(Y_P=1)\) under the forest law. Given \(Y_P=0\), the probability that both edges are selected is \((r_ir_j-t)/(1-t)\). Substituting this and the individual probabilities into the covariance gives

\[
\operatorname{Cov}(X_i,X_j)
=\frac{(1-p)(p-t)(1-r_i)(1-r_j)}{(1-t)^2}.
\]

The cube edge corresponding to \(P\) is on a cycle. In the independent law on the cube, setting \(Y_P=1\) can only decrease the probability of being a forest, and it decreases it strictly. Selecting just the other edges of a cycle through \(P\) has positive probability and gives a forest exactly when \(Y_P=0\). Therefore conditioning on a forest makes \(p<t\), and the covariance is strictly negative. This proves the corollary.

## Relation to earlier work

Erickson reports a verification of a prescribed cycle-square identity on the cube, attributed to Wagner by private communication. The explicit sign rule above checks this identity for the opposite parallel pair. The skew pair has a coefficient obstruction to the prescribed identity. The Gram certificate allows general matrices and independently verifies the covariance sign. [Erickson, Conjecture 1.3](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p075.pdf#page=3), [Cube obstruction](FOREST-SQUARES.md#a-coefficient-obstruction-on-the-cube)

The prescribed identity does hold for [all proper minors of the cube](FOREST-SQUARES.md#proper-minors-of-the-cube).
