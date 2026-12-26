# An upper rate of 0.3994026 bits for binary four-subset-sum designs

A binary count test reports how many of the chosen items belong to a specified
pool. An order-$4$ design distinguishes every two different $4$-element subsets
of the items from the vector of $n$ coordinate sums. Write $M_4(n)$ for the
largest number of items in such a design.

Theorem `four_design_rate` in [Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves that for all
sufficiently large $n$,

$$
M_4(n) \le 2^{0.3994026\, n}.
$$

It quantifies directly over binary matrices satisfying
[Design](../../Core/InformationTheory/SubsetSumFourier.lean) for $s = 2$ (four summands). In particular,
the same upper bound holds for binary $B_4$ codes, where multisets of size four
must also have distinct coordinate sums.

[D'yachkov, Section 5.1.1](https://arxiv.org/pdf/1401.7505#page=45) asks for
sharper upper bounds on the zero-error rate of fixed-order binary adder designs;
see also [D'yachkov, Polyanskii, Shchukin and Vorobyev, Proposition 1 and Section III.F](https://arxiv.org/pdf/1701.06085#page=5),
which distinguish the zero-error separable-code rate from the Shannon capacity
(the binomial entropy bound, about $0.507660$ bits at order $4$) and study the
large-order regime. At fixed order $4$, classical upper bounds give about
$0.4451$ bits for binary $B_4$ codes (D'yachkov and Rykov, *Problems of Control
and Information Theory* 10(5):301–307, 1981, quoted in
[Fan, Gu, Hachimori and Miao, Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8))
and $0.471$ bits for $4$-subset-sum designs
([Gabrys, Pattabiraman and Milenkovic, Theorem 14](https://par.nsf.gov/servlets/purl/10573116#page=5)),
while algebraic BCH-type constructions achieve rate $1/4$.
The earlier [even-order Gaussian bound](../EvenSums/README.md) lowered the
order-$4$ design rate to $0.41698915$ bits. Replacing the Gaussian suffix
kernel with the compactly supported $\pm\pi/4$ phase kernel of
[TripleGap](../TripleGap/README.md) and tilting directly by odd-difference
coordinates drops the bound by more than $0.0175$ bits to $0.3994026$ bits.

## Weighted collisions and odd-difference control

Split the $n$ rows into a prefix of length $a$ and a suffix of length $b$.
For an ordered quadruple $u$ of items (allowing repeats), write $d_k(u) \in
\{-2,-1,0,1,2\}$ for the sum of the first two bits minus the sum of the last
two bits in row $k$. Restrict to quadruples with $d_k(u) = 0$ on the prefix,
and weight each by the product over the suffix of the perpendicular-phase
kernel from [TripleGap](../TripleGap/Angle.lean):

$$
K(0) = 1, \qquad K(\pm 1) = r = 1/\sqrt{2}, \qquad K(\pm 2) = 0.
$$

Let $Q$ be the total weight of all prefix-matching quadruples and $M$ the
number of items. By [Lower](../TripleGap/Lower.lean),

$$
\gamma^b M^4 \le (8/3)^a Q, \qquad \gamma = (3 + 4r)/8.
$$

Fix a suffix coordinate $k$. On every quadruple with $K(d_k) \ne 0$, the parity
product $\prod_{i} (-1)^{g(u_i)_k}$ equals $+1$ when $d_k = 0$ and $-1$ when
$|d_k| = 1$. Hence

$$
2 \cdot \mathbf{1}_{|d_k(u)| = 1} \cdot w(u)
= \Bigl(1 - \prod_i (-1)^{g(u_i)_k}\Bigr) w(u).
$$

Applying the quarter-turn sign-modulation inequality from
[Switch](../TripleGap/Switch.lean) and summing over all $b$ suffix coordinates
gives ([Budget](Budget.lean))

$$
\sum_{u} c(u)\, w(u) \le b \mu Q, \qquad \mu = \frac{4r}{3 + 4r},
$$

where $c(u)$ counts suffix coordinates with $|d_k(u)| = 1$.

## Tilted colored packing

Unlike the order-$3$ argument (which omits one slot to reduce to triples), an
order-$4$ design already determines a quadruple $u$ with distinct entries from
its prefix-matching condition, a $4$-coloring of the items that assigns each
entry $u_i$ its own slot color $i$ (`LeftInverse` in
[SubsetSumPacking](../../Core/InformationTheory/SubsetSumPacking.lean)), and its suffix difference vector. Averaging over all $4$-colorings shows
that each suffix difference vector appears at most $4^4$ times among distinct
quadruples, with no extra factor of $M$.

Weight each difference $d \in \{-2,-1,0,1,2\}$ by the tilted price
$K(d)\, (2/3)^{\mathbf{1}_{|d| = 1}}$. Its sum over all five values is

$$
L = 1 + \frac{4r}{3} = \frac{8}{3}\gamma.
$$

Let $t = \ln(3/2)$ and $S_4 = \ln L + \mu \ln(3/2)$. The expression
$w(u)\,(1 + t(b\mu - c(u)))$ sums to at least $Q$ over all prefix-matching
quadruples. On distinct quadruples, $1 + t(b\mu - c(u)) \le e^{t b\mu}
(2/3)^{c(u)}$, so colored packing bounds their contribution by
$4^4 e^{b S_4}$. On repeated quadruples, the multiplier is at most
$D = 1 + t b\mu$, and [Repeats](../TripleGap/Repeats.lean) with $d = 2D$
bounds their contribution $D \sum_{u \in \mathrm{bad}} w(u)$ by
$Q/2 + (32 D M)^2 / 2$. Subtracting $Q/2$ and multiplying by $2$ gives
([Upper](Upper.lean))

$$
Q \le 2 \cdot 4^4 e^{b S_4} + (32 D M)^2.
$$

## Balancing the prefix and suffix

If $M^2 \le e^{b S_4}$, then $M \le e^{b S_4 / 2}$ directly. Otherwise
$Q \le (2 \cdot 4^4 + (32 D)^2) M^2$, and the lower bound on $Q$ together with
$L = (8/3)\gamma$ gives

$$
M^2 \le \frac{(8/3)^n}{L^b} \bigl(2 \cdot 4^4 + (32 D)^2\bigr).
$$

Choosing $b = \lfloor 0.64315220\, n \rfloor$ gives $b S_4 / 2 \le 0.27684473\, n$
and, allowing an extra factor of $L$ (an additive $(\ln L)/2$ in the log
bound) from rounding $b$ down, $(8/3)^n / L^b \le L e^{2 \cdot 0.27684473\, n}$,
with $0.27684473 < 0.3994026 \ln 2$. [Numbers](Numbers.lean) and
[Solution](Solution.lean) verify the logarithm bounds and absorb the constant and
polynomial factor in $n$.
