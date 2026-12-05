# The strong self-conjugate permanent inequality for bipartite supports

For every finite complex positive semidefinite matrix $A$ with bipartite off-diagonal support, we prove
$$
\operatorname{per}(A\circ\overline A)\ \le\ \operatorname{per}(A)\prod_i a_{ii}.
$$
Both parts of the support graph can have arbitrary size. We classify equality and bound the logarithmic gap from below by a sum over the edges, with a constant independent of dimension. The proof bounds the two permanents separately. One bound uses the first two factorial moments of the exponents in a product of orthonormal linear forms. The other counts the directed cycles of independent neighbor choices on the support graph.

## Theorem

The off-diagonal support graph of a Hermitian matrix $A$ has one vertex for each index and an edge between distinct $u,v$ whenever $a_{uv}\ne0$. The bar denotes entrywise conjugation, $\circ$ is the entrywise product, and $\operatorname{per}A=\sum_\pi\prod_u a_{u,\pi(u)}$.

**Theorem.** Suppose that $A$ is Hermitian positive semidefinite and its support graph is bipartite. Then the displayed inequality holds. If some diagonal entry is zero, both sides vanish. Otherwise let $C$ be the diagonal normalization with $c_{uv}=a_{uv}/\sqrt{a_{uu}a_{vv}}$. Then
$$
\log\frac{\operatorname{per} C}{\operatorname{per}(C\circ\bar C)}
\ \ge\ \frac1{648}\sum_{\{u,v\}\,\text{an edge}} |c_{uv}|^2(1-|c_{uv}|^2). \tag{1}
$$
The sum counts each undirected edge once. For positive diagonal entries, equality in the permanent inequality holds precisely when a simultaneous permutation of rows and columns puts $C$ into a direct sum of $[1]$ blocks and blocks $\left(\begin{smallmatrix}1&\omega\\\bar\omega&1\end{smallmatrix}\right)$ with $|\omega|=1$.

### Normalization

The two-by-two principal minors give $|a_{uv}|^2\le a_{uu}a_{vv}$, so a zero diagonal entry forces a zero row. With positive diagonal, write $A=DCD$, where $D_{uu}=\sqrt{a_{uu}}$. Scaling rows and columns in the permanent multiplies each side of the inequality for $C$ by $(\prod_u a_{uu})^2$. We can therefore work with $C$.

Order the vertices by the two color classes. Simultaneous row and column permutations preserve both permanents. Set
$$
 C=\begin{pmatrix}I_m&X\\ X^*&I_n\end{pmatrix},
 \qquad P=\operatorname{per} C,\qquad Q=\operatorname{per}(C\circ\bar C).
$$
In a Gram representation the two classes give orthonormal families $(u_i)_{i=1}^m$ and $(v_j)_{j=1}^n$, with $X_{ij}=\langle u_i,v_j\rangle$. Put $y_{ij}=|X_{ij}|^2$, $r_i=\sum_j y_{ij}$, and $s_i=\sum_j y_{ij}^2$. Bessel's inequality for each family gives row and column sums at most one for $Y=(y_{ij})$. In particular $0\le s_i\le r_i^2\le1$. The identity permutation contributes one to the nonnegative permanent $Q$, and the next lemma gives $P\ge1$.

## A lower bound from the Gram vectors

**Lemma 1.** The first permanent satisfies
$$
 \log P\ \ge\ \sum_i \bigl[r_i\log 2-(r_i^2-s_i)\log(4/3)\bigr]. \tag{2}
$$

**Proof.** Use an orthonormal basis of the joint span beginning with $u_1,\ldots,u_m$. For a vector $v$ with coordinates $v_k$ write $\ell_v(z)=\sum_k v_k z_k$. Give polynomials the inner product under which distinct monomials are orthogonal and $\|z^\nu\|^2=\nu!=\prod_k\nu_k!$. Use the inner product conjugate-linear in its first argument. For any two lists of $h$ vectors,
$$
 \left\langle\prod_{a=1}^h\ell_{v_a},\prod_{b=1}^h\ell_{w_b}\right\rangle
 =\operatorname{per}\bigl(\langle v_a,w_b\rangle\bigr)_{a,b=1}^h.
$$
Indeed, expand the products. A pair of coordinate lists contributes on the left exactly when their multiplicities agree. For common multiplicities $\nu$, precisely $\nu!$ bijections match the first list to the second coordinate by coordinate in the permanent expansion.

Let $q=\prod_{j=1}^n\ell_{v_j}=\sum_\nu c_\nu z^\nu$. The identity gives $\|q\|^2=1$, so $|c_\nu|^2\nu!$ is a probability law on the exponent vectors $\nu$. Writing $\mathbb E$ for expectation under this law, multiplication by the coordinate variables of the first family gives
$$
 P=\|z_1\cdots z_m q\|^2=\mathbb E\prod_{i=1}^m(1+\nu_i). \tag{3}
$$
The monomial norms also give $\|\partial_i q\|^2=\mathbb E\nu_i$ and $\|\partial_i^2q\|^2=\mathbb E[\nu_i(\nu_i-1)]$. For each fixed number of omitted factors, the products of the remaining $\ell_{v_j}$ form an orthonormal family. The cross Gram matrix of two different subsets has a zero row, while that of a subset with itself is an identity matrix. Differentiating $q$ once and twice now gives
$$
 \mathbb E\nu_i=\sum_j y_{ij}=r_i,\qquad
 \mathbb E\binom{\nu_i}{2}
 =2\sum_{j<k}y_{ij}y_{ik}=r_i^2-s_i. \tag{4}
$$
Each pair appears twice in the second derivative. Squaring its coefficient gives four, and dividing the factorial moment by two gives (4).

For integers $k\ge0$ one has
$$
 \log(1+k)\ge k\log 2-\binom{k}{2}\log(4/3).
$$
The forward second difference on the left is $\log(1-1/(k+2)^2)\ge-\log(4/3)$, the second difference on the right. The sequences agree at $k=0,1$. Applying $\log\mathbb E Z\ge\mathbb E\log Z$ to the positive product in (3), then taking the expectations in (4), proves (2). $\square$

## An upper bound from directed cycles

**Lemma 2.** For $\sqrt2\le t\le2$ one has
$$
 Q\ \le\ \prod_i \bigl[1+(t-1)r_i+(2-t)s_i\bigr]. \tag{5}
$$

**Proof.** Independently at every vertex choose the neighbor across edge $ij$ with probability $y_{ij}$, using the same probability in either direction. With the remaining probability choose no neighbor. Let $K$ count the directed cycles in the resulting partial map, counting a mutual pair as one directed cycle. Then
$$
 Q=\mathbb E\,2^K. \tag{6}
$$
In fact, $2^K$ counts the subsets of the realized cycles. Each prescribed collection of disjoint directed cycles occurs with probability equal to the product of its directed edge weights. These are exactly the nonzero permutation terms in $Q$ when the vertices outside the cycles are fixed, including the empty collection.

Write $M$ for the number of mutual pairs and $N$ for the number of left vertices that chose a neighbor. Directed cycles of the map are disjoint. A mutual pair uses one active left vertex, and every longer cycle uses at least two by bipartiteness. Hence $N-M\ge2(K-M)$ and
$$
 2^K\le t^N(2/t)^M .
$$
Expand $(2/t)^M$ over subsets of the realized mutual pairs. A prescribed subset $S$ is a matching. Its contribution to $\mathbb E[t^N(2/t)^M]$ is
$$
 \prod_{(i,j)\in S}(2-t)y_{ij}^2
 \prod_{i\text{ left, unmatched in }S}(1+(t-1)r_i).
$$
Indeed, each prescribed pair has probability $y_{ij}^2$, contributes $t$ from its active left endpoint, and has coefficient $2/t-1$ from the subset expansion. Unmatched left vertices choose independently, and the remaining right choices have total probability one. At $t=2$ only the empty selection has a nonzero expansion coefficient, equal to one. All terms are nonnegative. Dropping the requirement that different selected pairs have distinct right endpoints allows each left vertex to select an edge or stay unmatched, independently in the sum. The enlarged sum is the product (5). $\square$

## The scalar comparison and equality

Take $t=17/12$ in (5). This gives $t^2=289/144>2$. For one row the difference between the lower bound (2) and the logarithm of the upper bound (5) is
$$
 D(r,s)=r\log2-(r^2-s)\log(4/3)-\log(1+5r/12+7s/12).
$$
On $0\le r\le1$, $0\le s\le r^2$, the argument of the last logarithm is at most two. Therefore
$$
 \partial_s D\le\log(4/3)-7/24<-1/648,
$$
where the alternating series for the logarithm gives $\log(4/3)<1/3-1/18+1/81$.

It remains to bound $D(r,r^2)$. Set $h(r)=1+5r/12+7r^2/12$ and $F(r)=2^r-h(r)$. The endpoints are $F(0)=F(1)=0$. Since $1+3/4+(3/4)^2/2>2$, we have $\log2<3/4$, and
$$
 F''(r)\le 2(\log2)^2-7/6<-1/24.
$$
Thus $F(r)-r(1-r)/48$ is concave and vanishes at both endpoints. In particular $h(r)\le2^r\le2$. Integrating $1/x$ from $h(r)$ to $2^r$ gives
$$
 D(r,r^2)\ge F(r)/2\ge r(1-r)/96 .
$$
Integration in $s$ and summation over rows yield
$$
 \log(P/Q)\ \ge\
 \sum_i\left[\frac{r_i(1-r_i)}{96}+\frac{r_i^2-s_i}{648}\right]
 \ \ge\ \frac1{648}\sum_{i,j}y_{ij}(1-y_{ij}). \tag{7}
$$
The last step uses $r_i(1-r_i)+r_i^2-s_i=r_i-s_i$. This proves (1).

If $P=Q$, all $y_{ij}$ are zero or one by (7). Their row and column sums are at most one, so the unit entries form a matching and all other entries vanish. Conversely, each matched pair gives a correlation block with off-diagonal entries $\omega,\bar\omega$ of modulus one. Both that block and its entrywise squared modulus have permanent two. Isolated vertices contribute one, and permanents multiply across direct sums. Together with the normalization this proves the equality assertion. $\square$

## Relation to earlier work

Bapat and Sunder asked whether $\operatorname{per}(A\circ B)\le\operatorname{per}(A)\prod_i b_{ii}$ for all positive semidefinite $A,B$. Drury gave an order-seven counterexample already with $B=\bar A$. The present theorem takes $B=\bar A$ throughout and identifies a support class admitting arbitrary complex edge phases. [Bapat and Sunder, *On majorization and Schur products* (1985)](https://doi.org/10.1016/0024-3795(85)90147-8), [Drury, *A counterexample to a question of Bapat and Sunder* (2016)](https://doi.org/10.13001/1081-3810.3178).

For complex bipartite supports, Schubr's consolidated Theorems 1.1 and 1.2 establish the strong self-conjugate inequality and the same equality classification whenever the smaller part has at most five vertices. Equations (2) and (5) give estimates valid at every width. Pant and Singh's Theorem 3.1 gives the strong two-factor bound $|\operatorname{per}(A\circ B)|\le \operatorname{per}(A)\prod_i b_{ii}$ for any positive semidefinite $B$ when $A$ is a real symmetric matrix with nonnegative diagonal, nonpositive off-diagonal entries, and bipartite support. [Schubr, *Strong permanent inequalities on structured supports, with an application to graph Laplacians*](https://doi.org/10.5281/zenodo.24409106), [Schubr, five-row paper](https://doi.org/10.5281/zenodo.24472308), [Pant and Singh, *Structural Classes for Chollet's Permanent Conjecture*, §3](https://arxiv.org/html/2604.24192v3).

Schubr also proves $\operatorname{per}(H\circ T)\le\operatorname{per}(T)\prod_i h_{ii}$ when $H$ has positive diagonal and is scaled diagonally dominant, for every positive semidefinite $T$. His Theorem 6 gives $Q\le P$ for correlation matrices when every squared off-diagonal row sum is at most $2/5$. His random-map identity expresses a permanent as an expectation of a product over cycles. Formula (6) uses the same expansion. Here the choices have probabilities $|X_{ij}|^2$, and (5) uses the different numbers of left vertices required by mutual pairs and longer cycles. To see the difference in hypotheses, take $X$ to be the normalized $k$-point Fourier matrix for $k\ge6$. Both sides then exceed five vertices. The four-cycle through rows and columns $0,1$ has phase $e^{2\pi i/k}$, so diagonal changes of phase cannot make all entries real. The matrix $X$ is unitary, every squared off-diagonal row sum in $C$ is one, and the entrywise absolute value $|C-I|$ has spectral radius $\sqrt k$. Schubr's scaled diagonal dominance condition in the unit-diagonal normalization requires this radius to be at most one. [Schubr, *Chollet's permanent inequality for diagonally dominant factors and every graph Laplacian*](https://doi.org/10.5281/zenodo.24430651).

The ordinary Chollet bound has $\operatorname{per}(A)\operatorname{per}(B)$ on the right. In the normalized self-conjugate case it reads $Q\le P^2$, which follows here from $Q\le P$ and $P\ge1$. McBee reports it through order ten, and Liu reports an all-dimension proof. Liu's manuscript and its computational supplement have separate records. [Jon McBee, *Chollet's Permanent Conjecture Through Order Ten*](https://doi.org/10.5281/zenodo.24596018) ([concept record](https://doi.org/10.5281/zenodo.24596016)), [Zhouding Liu, *Gram variance and permutation information in Chollet's permanent inequality*](https://doi.org/10.5281/zenodo.24423034), [Liu, *The computer assisted proof of Chollet Permanent Conjecture* (supplement)](https://doi.org/10.5281/zenodo.24421755).

## Exact verification

Run the following from this directory using Python 3. The verifiers use only the standard library.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The first verifier enumerates all 81 partial maps in a rational two-by-two example, checks both occupation moments, and reproduces the rational derivative and curvature bounds used in (7). It computes the two permanents on a dense complex six-by-seven cross block by subset recursion. A saturated matching attains equality, reducing the modulus of a matched entry gives strict inequality, and a nonbipartite positive semidefinite Gram matrix of order seven reverses the inequality.

The [blind verification and manuscript review](audit.md) describe the independent checks. The two [general](prior-work.md) and [bipartite-specific](prior-work-strong.md) search records preserve the original ten-venue output.
