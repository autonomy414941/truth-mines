# Cycle squares for weighted forests

The marked pair in Guo's eight-vertex core has strictly negative covariance under the forest measure for every assignment of positive edge weights. The certificate is a polynomial identity checked over the integers. A second calculation gives a 13-equation obstruction to the prescribed cycle-square identity on two skew edges of the cube.

## The identity

For marked edges \(e,f\), let \(F_{ab}\) be the generating polynomial for background edge sets that form a forest with exactly the marks specified by \((a,b)\). Mark weights are excluded from these four polynomials. With \(Z\) the full forest partition function, the covariance of the marked-edge indicators is \(-x_e x_f \Delta/Z^2\), where

\[
\Delta=F_{10}F_{01}-F_{00}F_{11}.
\]

Write \(x^S=\prod_{g\in S}x_g\). In the identity [Erickson states as Conjecture 1.3](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p075.pdf#page=3), the sum runs over background sets \(S\) on cycles through both marks. The collection \(\mathcal A(S)\) consists of background forests \(A\) such that \(A\cup\{e,f\}\) has exactly one simple cycle \(C(A)\) and that cycle contains \(S\cup\{e,f\}\). The sign depends on \(S\) and \(C(A)\).

\[
\Delta=\sum_S x^S\left(\sum_{A\in\mathcal A(S)}
    c(S,C(A))x^{A\setminus S}\right)^2,
\qquad c(S,C)\in\{-1,1\}.
\]

Each cycle \(C\) through the two marks gives a specific summand with \(S=C\setminus\{e,f\}\). The only cycle containing \(S\cup\{e,f\}\) is \(C\) itself. Every coefficient inside this square therefore has the same sign, and \(A=S\) supplies a constant of absolute value one. For positive weights the identity gives \(\Delta\ge\sum_{C\ni e,f}x^{C\setminus\{e,f\}}\).

## Guo's core

Use the [graph in the main example](README.md#graph) before subdivision and label \((u_1,u_2,u_3,w_1,w_2,w_3,x,y)\) by \((0,1,2,3,4,5,6,7)\). For the pair \(01,67\) the verifier finds the identity, with 30 cycles through the pair. Guo's Section 5 groups the background weights into four activities. The coefficient check below keeps all 15 background variables independent. The formula also applies to the marked pair with arbitrary subdivisions of the background edges, using the effective activities of those paths. [Guo, Section 5](https://hexagonmath.org/2611.01368v1)

Over the whole core, the identity holds for seven edge-pair orbits, covering 64 pairs. The sign constraints are incompatible for the orbits represented by \((03,14)\), \((03,24)\), and \((23,47)\), covering 72 pairs.

The verifier enumerates forests by inserting edges into a union-find structure. Adding either mark separately must preserve acyclicity. Adding both must create a cycle, found by following the path between the endpoints of the second mark in the forest with the first mark inserted. For all 15 background variables, every exponent in the expansion is at most two, so a coefficient's array index is its exponent vector in base three.

For a given \(S\), group the inner sum by cycle. The products within a group have sign \(+1\). Each product of two different groups has an unknown sign shared across the coefficients it contributes to. Subtract the known contributions from a target coefficient \(t\). If setting an unknown sign to \(s\) would leave \(|t-sc|>B\), where \(c\) is its contribution and \(B\) is the sum of the magnitudes of the other unknown contributions, that choice is impossible. Known products of two signs also propagate along paths of known products for the same \(S\). These steps only force necessary signs. A coefficient with neither choice possible, or a nonzero residual after every sign product has been determined, certifies incompatibility. For each successful orbit, the verifier expands the squares from scratch with the resulting signs and compares every coefficient with \(\Delta\).

```sh
cd experiments/uniform-connected-subgraphs
c++ -std=c++20 -O3 verify_forest_squares.cpp -o /tmp/verify_forest_squares
/tmp/verify_forest_squares
```

## A coefficient obstruction on the cube

Keep the two marks \(03,14\) and the following ten background edges of the core.

| Letter | a | b | c | d | e | f | g | h | i | j |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Edge | 05 | 13 | 67 | 15 | 24 | 25 | 26 | 06 | 37 | 47 |

This is the cube, as seen by assigning binary triples \((000,101,110,001,111,100,010,011)\) to vertices \(0\) through \(7\). The marks change different coordinates and share no endpoint.

A squarefree coefficient indexed by \(M\) in the identity receives contributions from ordered partitions \(M=S\sqcup L\sqcup R\). The two forests must be \(S\cup L\) and \(S\cup R\), since their monomials in the inner square are \(x^L\) and \(x^R\). If both belong to \(\mathcal A(S)\) and have the same cycle, the contribution is one. If they have different cycles \(C,D\), it contributes to the coefficient of an unknown \(p_{S,C,D}=c(S,C)c(S,D)\), indexed by the unordered pair of cycles. For the left-hand side of the identity, enumerate the ordered partitions \(M=L\sqcup R\) in the two sector products. Subtract the same-cycle contributions from that coefficient to get the target in the table.

| \(M\) | Multiplier | Target |
| --- | ---: | ---: |
| `abefgh` | 3 | 2 |
| `abcdefgi` | −1 | −2 |
| `abcefgj` | 1 | 2 |
| `bceghj` | 3 | 2 |
| `abcfghj` | 1 | 2 |
| `abcefghj` | −1 | 18 |
| `abdefij` | −1 | −2 |
| `abcdfgij` | −1 | −2 |
| `abcdhij` | −1 | −2 |
| `abcdeghij` | −1 | −6 |
| `bcdfghij` | −1 | −2 |
| `abdefghij` | −1 | −6 |
| `abcdefghij` | 1 | −16 |

The weighted sum of these equations has zero coefficient for every unknown and target four. The checker obtains the cycle of each eligible forest by testing deletion of each background edge in turn. Exactly the edges on the unique cycle restore acyclicity when deleted. It recomputes the sector and square coefficients and checks the cancellation.

```sh
python3 experiments/uniform-connected-subgraphs/verify_sign_obstruction.py
```

This contradicts Erickson's report that the cube was verified for this identity. The contradiction uses the common sign within each cycle group and its unit square. It leaves the existence of an unrestricted monomial-weighted sum of squares and the sign of the covariance for this cube pair at arbitrary weights open here. [Erickson, p. 77](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p075.pdf#page=3), [Çiçeksiz and Ravichandran, Conjecture 1.3](https://arxiv.org/html/2610.00549v1)

An [integer coefficient certificate](CUBE-FORESTS.md) shows strict negative covariance for every cube pair when the background weights are at most three, including this skew pair.

### Unit vectors assigned to individual forests

The skew pair also rules out a larger class of representations. In the binary labeling of the cube, take marks `01` and `26`. For each eligible forest \(A\), allow a real unit vector \(v_{S,A}\) for every subset \(S\subseteq C(A)\setminus\{e,f\}\), including the empty set. Ask for the identity

\[
\Delta=\sum_S x^S\left\|\sum_{A\in\mathcal A(S)}v_{S,A}x^{A\setminus S}\right\|^2.
\]

Each vector can depend on the whole forest. Dimension one permits an independent sign for each \((S,A)\). Higher dimensions permit several squares per \(S\) with the same monomial support and unit total squared coefficient for each forest monomial.

Expand the right-hand side. The diagonal contribution of a forest is one, and each pair of different forests contributes twice their inner product. Subtract the diagonal terms from the Rayleigh coefficient and divide by two. After substituting vector equalities already forced, each coefficient equation has a residual \(r\) and a weighted sum of remaining inner products. Its absolute value is at most \(B\), the sum of the absolute weights. If \(|r|=B>0\), every inner product with nonzero weight must be \(+1\) or \(-1\) according to the signs of its weight and \(r\). Equality in Cauchy–Schwarz then identifies the corresponding vectors up to sign.

The verifier derives the coefficient equations directly from the forest sectors and checks 59 such steps over the integers. The coefficient for the product of all ten background variables then has residual 9 and bound 7. This is impossible in any dimension. The argument uses unit vector coefficients and the specified cycle support. The possibility of general sum-of-squares identities and the sign at unrestricted activities are still undetermined by this obstruction.

```sh
python3 experiments/uniform-connected-subgraphs/verify_unit_vector_obstruction.py
```

## Proper minors of the cube

The cube is a minor-minimal obstruction to the prescribed cycle-square identity. Every proper minor satisfies the identity for every marked pair. In particular, the forest measure of each proper minor has strictly negative covariance at every positive activity for pairs on a common cycle, and zero covariance for other pairs.

Use the usual deletion and contraction operations, retaining parallel edges as distinct edges. The cube is edge-transitive because binary translations and coordinate permutations take any edge to any other. Its proper minors therefore come from just two first steps, deletion and contraction of `01` in the binary labeling. Each resulting graph has eleven edges. For each one, the checker constructs the graph, marks each of its 55 unordered edge pairs in turn, finds signs, and expands the resulting squares over the integers. Both checks pass for every pair.

Erickson's minor lemma preserves the prescribed identity under further deletions and contractions. Loops do not occur in forests, so they can be ignored and a marked loop has zero covariance. Removing an isolated vertex leaves every forest monomial unchanged. For a pair on a common cycle the cycle lower bound above is strictly positive. A pair on no common cycle has an empty sum and therefore zero Rayleigh difference. [Erickson, Lemma 2.3](https://arxiv.org/pdf/1008.3660#page=4)

For a cube pair and any background edge `g`, write its Rayleigh difference as \(A+B x_g+C x_g^2\). Here \(A\) is the Rayleigh difference after deleting `g` and \(C\) is the Rayleigh difference after contracting it. The checker finds a common cycle for every pair in both of the one-edge minors. Thus \(A,C>0\) whenever the other activities are positive. A negative value at fixed other activities would require \(B<-2\sqrt{AC}\).

```sh
cd experiments/uniform-connected-subgraphs
c++ -std=c++20 -O3 verify_forest_squares.cpp -o /tmp/verify_forest_squares
/tmp/verify_forest_squares --cube-minors
```
