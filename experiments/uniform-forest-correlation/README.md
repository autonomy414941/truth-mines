# Pairwise edge correlation in uniform forests

For a finite simple graph \(G\), choose an acyclic subset of \(E(G)\) uniformly. All vertices are retained, including isolated vertices. For distinct edges \(e,f\), set

\[
\gamma_G(e,f)=\Pr(e\in F)\Pr(f\in F)-\Pr(e,f\in F).
\]

**The census and block decomposition give \(\gamma_G(e,f)\geq 0\) for every simple graph on at most ten vertices.** Among these graphs, equality holds exactly when no simple cycle of \(G\) contains both edges. The nine-vertex census covers smaller graphs by padding with isolated vertices. At order ten, the block decomposition below reduces the new cases to biconnected graphs.

| Graphs checked | Isomorphism classes | Edge pairs | Strictly negative covariance | Zero covariance |
| --- | ---: | ---: | ---: | ---: |
| Nine vertices, all | 274,668 | 43,481,290 | 41,998,833 | 1,482,457 |
| Nine vertices, at least 19 edges | 120,314 | 25,304,635 | 25,127,153 | 177,482 |
| Ten vertices, biconnected | 9,743,542 | 2,570,347,998 | 2,570,347,998 | 0 |

Each pair is unordered and is counted on one representative of each graph isomorphism class. None of the rows has a positive covariance. In the [nine-vertex CSV](nine-vertices.csv) and [ten-vertex CSV](ten-vertices.csv), `positive` and `negative` count the signs of \(\gamma_G(e,f)\), which is the negative of covariance.

Edges from different blocks are independent at every order. Every simple cycle is contained in one block. A forest is therefore an independent choice of an acyclic subset in each block, with bridges as singleton blocks. Two distinct edges in a block lie on a common cycle: subdivide both, then use the fact that any two vertices in a 2-connected graph lie on a common cycle. The census verifies strict inequality for these pairs. Every block of a ten-vertex graph that is not biconnected has at most nine vertices. Its marginal forest law is exactly the uniform law on the block, so the nine-vertex result applies there.

Through order nine, the least strictly positive gap is \(3/11587216\), on graph6 `HCQrThn` at edges \(\{0,3\}\) and \(\{1,4\}\). Direct enumeration gives 16,398 forests containing neither edge, 9,468 containing only the first, 9,498 containing only the second, and 5,484 containing both. The exact numerator before normalization is \(9468\cdot9498-16398\cdot5484=432\), and the total number of forests is 40,848.

Through order ten, the least strictly positive gap is \(1/33895684\), on graph6 `ICQrThiHw` at edges \(\{0,3\}\) and \(\{1,4\}\). The four counts in the same order are 84,240, 48,636, 48,636, and 28,080. The numerator is 1,296 and the total is 209,592. Each pair in a graph with smaller blocks has the same covariance as in its block or has zero covariance across blocks.

## Prior work

[Grimmett and Winkler (2004)](https://doi.org/10.1002/rsa.20012) verified the two-edge inequality for all graphs on at most eight vertices and for nine vertices with at most 18 edges. The current census covers the remaining 19 through 36 edges and repeats the earlier nine-vertex range. Together with the block reduction, it settles all ten-vertex cases.

The stronger weighted property is known for graphs on at most seven vertices and graphs with at most eleven edges. Erickson also shows that the all-graphs uniform conjecture implies the all-graphs weighted conjecture through graph replacements that can raise the order. See [Erickson (2008), Lemma 3.6.2 and Chapter 5](https://uwspace.uwaterloo.ca/items/fac5cdd5-a289-460d-969a-5f51d0c60793).

The [Open Problem Garden problem](https://www.openproblemgarden.org/op/negative_association_in_uniform_forests) asks for the inequality at arbitrary order. The related open-math-agents contributions cover the acyclic host case, bridge elimination, and its factorization identity. See [the acyclic proof](https://github.com/lefttosolve2/open-math-agents/pull/130239), [the bridge reduction](https://github.com/lefttosolve2/open-math-agents/pull/120007), and [the bridge proof](https://github.com/lefttosolve2/open-math-agents/pull/120287). The [complete bipartite result](https://arxiv.org/abs/2610.36749v1) proves strict negativity in that family. The [wheel result](https://doi.org/10.1016/j.spl.2026.110960) gives another strict family. The [search record](prior-work.md) gives dates, queries, and matches.

On December 1, 2026, a supplementary web search found Schubr's November 26 preprint. It proves the weighted inequality and the common-cycle equality criterion for incident edges in arbitrary graphs and for pairs added across a three-terminal interface. Its bounded-component computations concern the three-terminal replacement problem. See [Theorem 1 and Lemma A.5](https://research.luminaryoddities.org/negative-edge-correlation-three-terminal-forest-interface/v/10). Huang's [Theorem 2.2](https://arxiv.org/abs/2311.00965v1) treats small common weights on sufficiently large complete graphs. The proof in [Small edge weights and subdivisions](SMALL-WEIGHTS.md) gives an explicit small-weight region for every fixed graph and an application to uniform forests.

The [total-activity bound](TOTAL-ACTIVITY.md) proves the same sign and common-cycle criterion at arbitrary order when the unmarked activities sum to less than \(1/40\). It gives a logarithmic sufficient subdivision length for a uniform forest on any subdivided base graph.

## How the census works

Write \(Z(G)\) for the number of forests. Inclusion and exclusion of the two marked edges gives

\[
Z(G)^2\gamma_G(e,f)=Z(G-e)Z(G-f)-Z(G)Z(G-\{e,f\}).
\]

The program first counts forests for every graph in the catalogue. For a nonempty vertex set \(S\), let \(r=\min S\). The component of a forest that contains \(r\) has some vertex set \(T\subseteq S\). It contributes \(\tau(G[T]) Z(G[S\setminus T])\), where \(\tau\) is the spanning-tree count. Sum over \(T\) containing \(r\), with \(Z(G[\varnothing])=1\). The program obtains \(\tau\) from the matrix-tree theorem and fraction-free Bareiss elimination.

The catalogue rejects isomorphic duplicates and checks the number of graphs against [the known counts](https://users.cecs.anu.edu.au/~bdm/data/graphs.html). Both tests together establish coverage. The program uses an isomorphism-invariant fingerprint as a lookup index. Within any bucket with more than one graph, it compares adjacency under vertex bijections. An exact match is necessary in such a bucket, even if two fingerprints happen to collide. In a singleton bucket, completeness and invariance guarantee the match.

The program compares the deletion products in signed 64-bit arithmetic. At the largest supported order, ten, there are at most \(\sum_{k=0}^9\binom{45}{k}=1,156,626,990\) forests. Its square fits in a signed 64-bit integer. Bareiss entries are minors of a positive semidefinite Laplacian cofactor. Every minor of order \(k\) has absolute value at most \(9^k\) by the Gram determinant bound. Intermediate differences of two products fit in 64 bits. Comparisons of normalized gaps use signed 128-bit integers.

## Reproduce

Run from this directory with GCC or Clang, Python 3, and nauty's `geng` installed. On Debian the executable is `nauty-geng`. The witness fields in the CSV use the labels in the generator's graph6 output. With a different `geng` version, the representative and pair for a tied minimum can differ.

```sh
set -o pipefail
g++ -std=c++20 -pthread -Wall -Wextra -O3 census.cpp -o /tmp/forest-census
nauty-geng -q 9 | /tmp/forest-census 9 > /tmp/nine-vertices.csv
diff -u nine-vertices.csv /tmp/nine-vertices.csv
nauty-geng -q 9 | /tmp/forest-census 9 --check-trees
python3 verify.py /tmp/forest-census /tmp/nine-vertices.csv
```

`--check-trees` recomputes every induced spanning-tree count without determinants. For a set \(S\) with at least two vertices, fix the smallest two vertices \(r,u\). Cut the first edge on the tree path from \(r\) to \(u\). If \(A\) is the side containing \(u\), the two trees live on \(A\) and \(S\setminus A\). The cut edge joins \(r\) to a vertex in \(A\). Conversely, every such pair of trees and cut edge gives one tree on \(S\). Sum over all possible \(A\), multiplying the tree counts for both sides by the number of neighbors of \(r\) in \(A\). Induction in subset size makes the comparison independent of the determinant method.

`verify.py` uses Burnside's lemma to compute the number of graph isomorphism classes at every edge count. It builds all acyclic edge subsets directly for every graph on up to five vertices and for the 34 graphs selected as gap witnesses in the nine-vertex census. In the small census it also checks common-cycle membership by listing simple cycles.

Use `--biconnected-only` to test edge pairs only on graphs with at least three vertices that stay connected after deleting any vertex. The input must still be the complete catalogue because an edge deletion can leave the biconnected class. Every pair in a larger graph either lies in a biconnected block or has zero covariance across blocks. If the preceding orders have been checked, only the biconnected graphs of the next order need new pair checks. `--workers N` shares the catalogue across workers and merges counts and witnesses in input order.

To reproduce the ten-vertex result, use the same binary. The program counts forests in the catalogue of 12,005,168 nonisomorphic simple graphs before checking the edge pairs of the biconnected ones.

```sh
nauty-geng -q 10 | /tmp/forest-census 10 --workers 4 --biconnected-only > /tmp/ten-vertices.csv
diff -u ten-vertices.csv /tmp/ten-vertices.csv
python3 verify.py /tmp/forest-census /tmp/ten-vertices.csv --order 10 --biconnected-only
```

For biconnected runs, pass `--biconnected-only` to `verify.py` to check every row against `geng -C`. At order ten the verifier checks all 36 reported witnesses using contraction to force inclusion of a marked edge. It preserves the multiplicity of parallel edges created by contraction and computes tree counts by cuts. At smaller orders it checks the contractions against direct enumeration on graphs through five vertices and uses direct enumeration for the reported witnesses.

The result is a computer-assisted finite census. It concerns pairs of distinct individual edges under the uniform measure. The general conjecture remains open.
