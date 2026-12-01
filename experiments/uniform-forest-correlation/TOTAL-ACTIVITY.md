# Negative edge correlation at small total activity

Let \(G\) be a finite simple graph with positive edge activities \(x_g\). Give each acyclic edge set weight equal to the product of its edge activities. Fix distinct edges \(e,f\) and put \(s=\sum_{g\ne e,f} x_g\).

**Theorem.** If \(s<1/40\), the indicators for \(e,f\) have nonpositive covariance. The covariance is strictly negative exactly when \(e,f\) lie on a common simple cycle. The activities of the two marked edges can be arbitrary positive numbers.

**Corollary.** Let \(G\) have \(m\ge 3\) edges. Replace every edge with an internally disjoint path of length at least

\[
\left\lceil \log_2(40(m-2)+2) \right\rceil.
\]

Under the uniform forest measure on the resulting graph, edge indicators have nonpositive pairwise covariance. Two distinct indicators have strictly negative covariance exactly when their edges lie on a common simple cycle.

## Proof of the theorem

For \(i,j\in\{0,1\}\), let \(A_{ij}\) sum the weights of forests in which the indicators of \(e,f\) are \(i,j\), with the factors for \(e,f\) omitted. Put \(\Delta=A_{10}A_{01}-A_{00}A_{11}\). With \(Z\) the full forest partition function, the negative covariance is \(x_ex_f\Delta/Z^2\).

For each common cycle \(C\), write \(P_C=\prod_{g\in C\setminus\{e,f\}}x_g\). Distinct cycles give distinct monomials. The coefficient of each \(P_C\) in \(\Delta\) is one. To see this, set the activities outside \(C\) to zero. On the cycle the only exclusion is the full cycle, so \(\Delta=P_C\prod_{g\in C\setminus\{e,f\}}(1+x_g)\).

Every monomial with nonzero coefficient in \(\Delta\) is divisible by a \(P_C\). Indeed, restrict to the support of that monomial together with \(e,f\). The coefficient persists. If the restricted graph has no common cycle, the marks lie in distinct blocks. Forests factor over blocks, so \(\Delta=0\) on that support. This argument also applies in a multigraph, with parallel pairs as cycles of length two and with loops omitted from every forest.

### Suppress paths within the support of a monomial

Each variable in \(\Delta\) has degree at most two. Consider an exponent vector \(\alpha\) for which the coefficient of \(x^\alpha\) is negative. Let \(H\) consist of the edges in its support and the two marks. In \(H\), retain the endpoints of the marks and all vertices of degree different from two. Compress each path of unmarked edges through nonretained vertices into one edge of a multigraph \(K\). A path can start and end at the same retained vertex, giving a loop. Leave components with no retained vertex as they are, with each edge a separate path. Both marks are single edges in \(K\).

For an unmarked path \(P\), set

\[
L_P=\prod_{g\in P}x_g,\qquad N_P=\prod_{g\in P}(1+x_g)-L_P.
\]

A subset of \(H\) is a forest exactly when the edges of \(K\) corresponding to its full paths, together with its selected marks, form a forest. Every cycle in \(H\) that uses an edge of a compressed path traverses that path in full. Conversely, a cycle in \(K\) lifts to a cycle in \(H\), including when the compressed edge is a loop. If \(\Delta_K(y)=\sum_\beta c_\beta y^\beta\), summing over full and proper path subsets in each of the four \(A_{ij}\) gives the polynomial identity

\[
\Delta_H(x)=\sum_\beta c_\beta\prod_P L_P^{\beta_P}N_P^{2-\beta_P}.
\]

For each negative \(c_\beta\), choose one common cycle in the support of \(\beta\) together with the marks. Such a cycle exists by the block argument. Assign that term's negative contribution to the corresponding cycle \(C\) in \(H\). Every unmarked path of \(C\) has \(\beta_P\ge1\).

### Bound the contribution assigned to one cycle

Fix \(\alpha\) and one cycle \(C\) receiving a contribution. The magnitude of a negative \(c_\beta\) is at most the number of ordered pairs of forests counted by \([y^\beta]A_{00,K}A_{11,K}\). The expansion by \(L_P,N_P\) counts pairs of subsets of the original paths. Each pair determines \(\beta\) through its full paths, so the bound can sum over all \(\beta\) assigned to \(C\) without counting a pair twice.

In each such pair the multiplicities of original edges are \(\alpha\). An edge with multiplicity two is present in both subsets. An edge with multiplicity one is assigned to one subset. On a path of \(C\), one subset must contain the whole path. All edges of multiplicity one on that path must therefore go to the same subset. There are at most two assignments per unmarked path of \(C\), regardless of its length. Each edge outside \(C\) gives at most two assignments.

Write \(r=|E(H)\setminus E(C)|\). A vertex on \(C\) is retained only if it is an endpoint of a mark or incident to an edge outside \(C\). Hence there are at most \(4+2r\) retained vertices on \(C\). The compressed cycle has as many edges as retained vertices on it, two of which are the marks. The total magnitude assigned to \(C\) in the coefficient of \(x^\alpha\) is thus at most

\[
2^{(2+2r)+r}=4\cdot 8^r.
\]

Put \(k=\deg x^\alpha-\deg P_C\). Since \(x^\alpha\) is divisible by \(P_C\), we have \(k\ge r\). Also \(k\ge 1\), because the coefficient of \(P_C\) itself is positive. For fixed \(C,k\), the normalized monomials \(x^\alpha/P_C\) are distinct monomials of degree \(k\) in the unmarked variables. Their sum is at most \(s^k\) by the multinomial expansion. These estimates bound the entire negative part of \(\Delta\) at the specified activities by \(4\sum_{k\ge1}(8s)^k\sum_C P_C\). Adding the positive cycle monomials gives

\[
\Delta\ \ge\ \frac{1-40s}{1-8s}\sum_{C\ni e,f}P_C
\qquad (s<1/8).
\]

For \(s<1/40\) the factor is positive. If the cycle sum is empty, block independence gives equality.

## Transfer to uniform forests on subdivisions

For a base edge whose path has length \(\ell\), its full-path indicator has effective activity \((2^\ell-1)^{-1}\). The bound on \(\ell\) in the corollary gives \((m-2)/(2^\ell-1)<1/40\). For two marked edges in distinct paths, the original indicators have covariance equal to the base covariance multiplied by a positive factor. For two marks in the same path, the covariance is nonpositive and is strictly negative exactly when that path lies on a cycle. Both transfers follow by conditioning on the full-path indicators. The calculation appears in [Small edge weights and subdivisions](SMALL-WEIGHTS.md#application-to-uniform-forests).

The earlier length bound \(2m-3\) also suffices. Take the smaller bound for each \(m\). For example, \(m=100\) gives a sufficient length of 12.

## Prior work

The path substitution is the series reduction in [Huang, Lemma 6.3](https://arxiv.org/abs/2311.00965v1). The support and cycle coefficient argument is from [Small edge weights and subdivisions](SMALL-WEIGHTS.md). [Çiçeksiz and Ravichandran](https://arxiv.org/abs/2610.00549v1) analyze the two highest-degree coefficients on arbitrary graphs at large common fugacity. [Schubr, edition 10](https://research.luminaryoddities.org/negative-edge-correlation-three-terminal-forest-interface/v/10) treats incident pairs and three-terminal interfaces. Section 12 of that paper uses a support argument to bound a three-terminal replacement defect at small weights, with a graph-dependent constant. The estimate here suppresses paths separately for each monomial support. It gives a bound on the sum of activities for arbitrary marked pairs and yields a logarithmic subdivision length for arbitrary base graphs.

The December 1, 2026 search checked arXiv, OpenAlex, GitHub repositories and code, formal-conjectures, Palomar, and lefttosolve. It found the original Grimmett and Winkler paper and related statements and reductions. None of the reviewed matches gives the small total-activity estimate or the logarithmic subdivision length.

## Reproduce the coefficient checks

Run `python3 -B verify_series_coefficients.py` from this directory. It compares the substitution with direct forest enumeration and checks the assignment bound on negative coefficients in graphs with chords, subdivisions, and a cycle attached at one vertex. It also checks one coefficient supported on a graph with a length-12 path, where counting assignments edge by edge gives a larger bound than counting by compressed paths.
