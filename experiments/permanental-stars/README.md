# Direct sums of permanental stars can fail in order three

Let $\Omega_n$ be the nonnegative real matrices with all row and column sums one. Write $p(X)=\operatorname{per}(X)$. A **star** is a fixed $B\in\Omega_n$ such that, for every $A\in\Omega_n$ and every $0\le t\le1$,
$$
p((1-t)B+tA)\le (1-t)p(B)+tp(A). \tag{1}
$$

**Theorem.** For each $n\ge3$ there are stars of orders two and $n-2$ whose direct sum is not a star. Order three is the smallest possible order of failure. This disproves Karuppan Chetty–Maria Arulraj's direct-sum conjecture and the sufficiency direction of Conjecture 29′ in the Cheon–Wanless survey. It also gives a counterexample to the order-three sufficiency theorem in the original paper. [Sources and precise statements](sources.md)

**Sharp order-three classification on the transposition edge.** The matrix $S(x)\oplus[1]$ is a star exactly for $x\in\{0,1\}\cup[1/16,15/16]$, where $S(x)$ has diagonal entries $x$ and off-diagonal entries $1-x$. [Proof and rational certificate](edge-classification.md)

For every $n\ge3$ each permutation matrix is an isolated star, so the entire star set is disconnected. [Proof by a feasible cycle perturbation](isolated-permutations.md)

## The counterexample

Take
$$
 B=\frac1{20}\begin{pmatrix}19&1&0\\1&19&0\\0&0&20\end{pmatrix},\qquad
 A=\frac1{25}\begin{pmatrix}24&1&0\\0&24&1\\1&0&24\end{pmatrix}.
$$
Both are doubly stochastic. Their midpoint is
$$
 M=\frac1{200}\begin{pmatrix}191&9&0\\5&191&4\\4&0&196\end{pmatrix}.
$$
Summing products over permutations gives $p(B)=181/200$, $p(A)=553/625$ and
$$
p(M)=\frac{191^2\cdot196+9\cdot5\cdot196+9\cdot4\cdot4}{200^3}
     =\frac{178981}{200000}
     >\frac{178980}{200000}=\frac{p(A)+p(B)}2 .
$$

Every matrix of order two in $\Omega_2$ has the form
$S(x)=\left(\begin{smallmatrix}x&1-x\\1-x&x\end{smallmatrix}\right)$. Its permanent $x^2+(1-x)^2$ is convex on $[0,1]$, so every such matrix is a star.

The identity $I_m$ is a star in every order. For a given $A$, sample a map $f$ by choosing each row's image independently with probabilities given by that row of $A$. The probability that $f$ is a bijection is $p(A)$. Independently in each row, use $f(i)$ with probability $t$ and $i$ otherwise. The new map has bijection probability $p((1-t)I_m+tA)$. Conditional on any nonbijective $f$, choose a column $j$ missing from its image. The new map can hit $j$ only if row $j$ uses its identity choice, an event of probability $1-t$. Conditioning on $f$ yields the bound $p(A)+(1-p(A))(1-t)$, as required.

For $n>3$ append $I_{n-3}$ to both endpoints. The permanent of a direct sum is the product of the permanents, since contributing permutations preserve each block. The gap is unchanged and the proposed star is $S(19/20)\oplus I_{n-2}$. The two preceding paragraphs prove that both summands are stars. In orders one and two all matrices are stars, giving minimality.

## Failure near the permutation endpoints

Let $P$ exchange rows one and two of $I_3$, and let $C$ have ones at $(1,2),(2,3),(3,1)$. Put $B_b=(1-b)I_3+bP$ and $A_a=(1-a)I_3+aC$. At $b=5s$, $a=4s$ the exact midpoint gap is
$$
p((B_{5s}+A_{4s})/2)-\tfrac12(p(B_{5s})+p(A_{4s}))=\tfrac12s^2(1-90s).
$$
Thus every $0<s<1/90$ gives a strict midpoint violation. This family includes the displayed witness at $s=1/100$.

Allowing $t$ to vary gives a larger explicit interval of failure. For $g(t)=p((1-t)B+tA)$ define
$$
F(B,A)=p(B)-p(A)+g'(1)
=p(B)+2p(A)-\sum_{ij}B_{ij}p(A_{ij}),
$$
where $A_{ij}$ deletes row $i$ and column $j$. The identity follows by differentiating the permanent and summing its degree-three monomials. The chord deficit $(1-t)p(B)+tp(A)-g(t)$ equals $(1-t)F(B,A)+O((1-t)^2)$ as $t$ tends to one. Thus (1) requires $F\ge0$. On the two edges above, expansion gives
$$
F(B_b,A_a)=2b^2-5ba+(3+2b)a^2.
$$
At $a=5b/(2(3+2b))$ this is $b^2(16b-1)/(4(3+2b))$. Hence $B_b$ fails to be a star for $0<b<1/16$. Exchanging the first two rows takes $B_b$ to $B_{1-b}$ and preserves the star property when the same permutation is applied to $A$. This also excludes $15/16<b<1$. For the displayed witness $F=-1/25000$, contradicting the nonnegativity in equation (2.1), which the authors apply on the boundary on p. 52 of the 1998 paper.

At $b=0,1$ the matrices are permutation stars. The [proof for the central block](central-block.md) establishes (1) at $b=1/2$ for every $A$ and $t$. In particular Wang's original conjecture that only permutations can be stars for $n\ge3$ is false. For every remaining parameter, $1/16\le b\le15/16$, the [face certificate](edge-classification.md) proves the full star inequality.

## Exact checks

Run `python3 -E -B -O verify.py` from this directory. It checks the rational witness, the edge formulas, the central-block polynomial identity and the cycle-curvature formula in orders three through eleven. It also derives the face polynomial from permanental minors on an interpolating grid and extracts curvature from the padded permanent directly in cycle lengths three through five. Run `python3 -E -B -O verify_facets.py` for the 172-leaf certificate proving sufficiency on the closed middle interval. Run `python3 -E -B -O independent.py` for a clean-room verifier that recomputes the coefficients directly from the permanent and its minors at every leaf. It also rejects an unsplit face and two malformed trees. [Audit results](audit.md)
