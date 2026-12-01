# Small edge weights and subdivisions

Let \(G=(V,E)\) be a finite simple graph with \(m\) edges. Give each forest \(F\) weight \(\prod_{g\in F}x_g\), with all \(x_g>0\), and draw it with probability proportional to its weight.

**Proposition.** Fix distinct edges \(e,f\). If every other edge has weight less than \(4^{-(m-2)}\), the covariance of the indicators for \(e,f\) is nonpositive. It is strictly negative exactly when a simple cycle contains both edges. The two marked weights can be arbitrary positive numbers.

With a common weight \(t\), if the shortest cycle containing \(e,f\) has length \(L\), the first term of the negative covariance as \(t\downarrow0\) is \(a t^L\), where \(a\) is the number of those shortest cycles.

## Proof

For \(i,j\in\{0,1\}\), let \(A_{ij}\) sum the weights of forests with indicators \(i,j\), omitting the factors for \(e,f\) from each weight. Write \(Z\) for the total forest weight with those factors included. Then

\[
-\operatorname{Cov}(\mathbf 1_e,\mathbf 1_f)
=\frac{x_ex_f}{Z^2}\Delta,\qquad
\Delta=A_{10}A_{01}-A_{00}A_{11}.
\]

Fix a monomial of \(\Delta\) with nonzero coefficient and let \(S\) be its support among the unmarked edges. Setting all weights outside \(S\cup\{e,f\}\) to zero preserves this coefficient. If that subgraph has no cycle containing both marked edges, the marks belong to different blocks. A forest is a choice of a forest in each block, so the indicators are independent and \(\Delta\) vanishes identically on this restriction. This contradiction shows that every nonzero monomial is divisible by

\[
P_C=\prod_{g\in C\setminus\{e,f\}}x_g
\]

for some simple cycle \(C\) containing \(e,f\). The coefficient of each \(P_C\) is one. To see this, restrict the graph to \(C\). Put \(Q_C=\prod_{g\in C\setminus\{e,f\}}(1+x_g)\). The three polynomials \(A_{00},A_{10},A_{01}\) all equal \(Q_C\), and \(A_{11}=Q_C-P_C\). Hence \(\Delta=Q_CP_C\) on this restriction.

Write \(s=\max_{g\ne e,f}x_g\), taking \(s=0\) if there are no unmarked edges. Each negative monomial is divisible by a \(P_C\) with at least one additional factor. When \(s\le 1\), its value is at most \(sP_C\), prior to multiplication by the absolute value of its coefficient. The sum of absolute values of all negative coefficients is at most \(A_{00}(\mathbf 1)A_{11}(\mathbf 1)\le 4^{m-2}\), since each of the two forest counts is at most \(2^{m-2}\). It follows that

\[
\Delta\ \ge\ (1-4^{m-2}s)\sum_{C\ni e,f}P_C.
\]

If the cycle sum is empty, the marks are in different blocks and covariance is zero at all weights. Otherwise the inequality proves the strict claim. At the common weight \(t\), the support statement rules out terms of degree below \(L-2\) in \(\Delta\). Each monomial of this degree equals \(P_C\) for a shortest common cycle. Its coefficient is one. Since \(Z(0)=1\), multiplying by \(t^2/Z(t)^2\) gives the stated first term.

## Application to uniform forests

**Corollary.** Let \(H\) be obtained from a simple graph \(G\) with \(m\ge 3\) edges by replacing each edge with an internally disjoint path of length at least \(2m-3\). Here \(m\) counts the edges of \(G\) before subdivision. Under the uniform forest measure on \(H\), every pair of distinct edges has nonpositive covariance. The covariance is strictly negative exactly when a simple cycle of \(H\) contains both edges.

For a base edge \(g\), let \(\ell_g\) be its path length and \(Y_g\) indicate that the entire path is present. A set of subdivision edges is acyclic exactly when the base edges with \(Y_g=1\) are acyclic, since a cycle traverses each path it uses in full. There are \(2^{\ell_g}-1\) possible proper subsets of a path and just one full set. Thus \(Y\) follows the weighted forest law on the base graph with weights

\[
x_g=(2^{\ell_g}-1)^{-1}<4^{-(m-2)}.
\]

This weight formula is the path case of [Huang's series reduction, Lemma 6.3](https://arxiv.org/abs/2311.00965v1). The reduction transfers the inequality at the resulting base weights. The small-weight bound above certifies those weights for any base graph.

Conditionally on \(Y\), paths are independent, and an incomplete path is uniform over its proper subsets. For a marked subdivision edge in the path for \(g\), its conditional mean is \(q_g+(1-q_g)Y_g\) with \(q_g=(2^{\ell_g-1}-1)/(2^{\ell_g}-1)\). For two marks in distinct paths \(g,h\), their covariance is therefore \((1-q_g)(1-q_h)\operatorname{Cov}(Y_g,Y_h)\). The proposition gives its sign and strictness. In this case the marks share a cycle exactly when \(g,h\) do.

For two marks in the same path, put \(\ell=\ell_g\), \(d=2^\ell-1\), and \(p=\Pr(Y_g=1)\). Their conditional co-occurrence for an incomplete path is \((2^{\ell-2}-1)/d\). Their covariance, after averaging over \(Y_g\), is

\[
\frac{(1-p)2^{\ell-2}}{d^2}(2^\ell p-1).
\]

For each forest on the base graph with \(g\) absent, it is legal to add \(g\) precisely when its endpoints are disconnected. The two possibilities, when both are legal, have relative weights \(1:x_g\). Therefore \(p\le x_g/(1+x_g)=2^{-\ell}\), strictly if the endpoints are connected by some forest omitting \(g\). Such a forest exists exactly when \(g\) belongs to a cycle, which is also the condition for both subdivision marks to belong to a common cycle.
