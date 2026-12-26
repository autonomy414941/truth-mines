# Upper rates for binary subset sums of every even order

Let $M$ binary columns of length $n$ have distinct coordinatewise integer sums for distinct subsets of exactly $2s$ columns. Equivalently, $n$ fixed counting tests must identify any $2s$ defective items among $M$ candidates. For fixed $s\ge2$ and any $t\ge0$, put

$$
P=\ln\frac{4^s}{\binom{2s}{s}},\qquad
S=\ln\sum_{d=-s}^s\exp\big(t(s/2-d^2)\big).
$$

Then

$$
\limsup_{n\to\infty}\frac{\ln M}{n}\le \frac{PS}{s(P+S)}.
$$

[Solution](Solution.lean) gives `even_design_rate` (specified in [Statement](Statement.lean)), with a uniform length threshold for every strictly larger rate. The condition `Design` in [SubsetSumFourier](../../Core/InformationTheory/SubsetSumFourier.lean) lists a subset by an injection from two copies of a set of size $s$. Equality of the sums must imply equality of the ranges. There is no condition on sums with repeated items. [Solution](Solution.lean) also checks `four_design_rate`, the explicit consequence **$M\le2^{0.41698915n}$ for all sufficiently large $n$ when $2s=4$**.

## External problem and comparison

[D’yachkov, Sections 1 and 5.1](https://arxiv.org/pdf/1401.7505#page=45) distinguishes the adder design rate $R_A$ from the $B_h$ code rate $R$ requiring uniqueness even for multisets. His Theorem 2 gives a stronger bound than the entropy bound for certain small orders under the multiset hypothesis and asks for improvements for designs. The binary design is also the binary compositional channel in [D’yachkov, Polyanskii, Shchukin and Vorobyev, Sections II.D and III.F](https://arxiv.org/pdf/1701.06085#page=5).

For four summands, [Fan, Gu, Hachimori and Miao, Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8) quote D’yachkov and Rykov’s 1981 upper rate of 0.4451 for $B_4$ codes. [Gabrys, Pattabiraman and Milenkovic, Section III.A, Theorem 14](https://par.nsf.gov/servlets/purl/10573116#page=5) state 0.471 using distinct subsets. The new bound improves both. Some evaluations in bits follow. For the new column use $t=\ln(1.565)$ at order four and $t=1/s$ thereafter. The entries are rounded upwards for comparison.

| Order | Binomial entropy divided by order | New bound |
| ---: | ---: | ---: |
| 4 | 0.507660 | 0.416990 |
| 6 | 0.388894 | 0.325450 |
| 8 | 0.318025 | 0.269566 |
| 10 | 0.270643 | 0.231554 |
| 20 | 0.160387 | 0.140656 |

For perspective, with $t=1/s$, Stirling’s formula and the Gaussian Riemann sum give $P=\frac12\ln(\pi s)+o(1)$ and $S=\frac12\ln(\pi s)+\frac12+o(1)$. The upper bound in nats is therefore $(\ln(\pi s)+1/2+o(1))/(4s)$, compared with $(\ln(\pi s)+1+o(1))/(4s)$ from the entropy bound. The leading factor-of-two gap to the random-coding lower bound remains. These asymptotic comparisons and the table are explanatory. Lean proves the fixed-order formula and the sharper eight-decimal order-four bound.

## Counting collisions

Split off a prefix of $a$ coordinates, leaving $b=n-a$. Use $s$ positive and $s$ negative slots. Let $Q$ count all ordered assignments of messages to the slots with vanishing signed prefix sum, allowing repetitions. Write $D$ for the signed suffix sum.

Take independent uniform roots of unity of order $2s+1$ on the prefix coordinates. Let $\chi(x)$ be the product of the roots at coordinates where column $x$ has bit one, and put $F=\sum_x\chi(x)$. Orthogonality gives $Q=\mathbb E|F|^{2s}$. Flipping a common mask of prefix bits leaves all collisions unchanged. Averaging the phase sum over the masks makes each column uniform on the prefix cube, so Jensen gives

$$
Q\ge M^{2s} \left(\binom{2s}{s}/4^s\right)^a.
$$

Indeed the one-coordinate moment of $|1+z|$ is the central binomial coefficient by extracting the constant term of $(1+z)^{2s}z^{-s}$. See [SubsetSumFourier](../../Core/InformationTheory/SubsetSumFourier.lean).

### Mean square of the remaining differences

For a fixed suffix coordinate replace each bit by its sign $w(x)=2x_i-1$ and put $G=\sum_x w(x)\chi(x)$. Expand the square of the signed sum of the signs over prefix collisions. There are $2s$ diagonal terms equal to $Q$. For different slots of opposite signs the correlation before subtraction is

$$
\mathbb E |G|^2 |F|^{2s-2}.
$$

For different slots of the same sign it is at most that quantity by taking absolute values. Opposite-sign pairs outnumber same-sign pairs. Returning to bits divides the square by four, giving $\sum\|D\|^2\le bsQ/2$ over all collisions. See [SubsetSumFourier](../../Core/InformationTheory/SubsetSumFourier.lean), [Pairs](Pairs.lean) and [Variance](Variance.lean).

### Repetitions and multiplicity

A difference of two sums can lose information by cancellation. For example, $(x+y)-(x+z)$ is independent of $x$. We bound the number $B$ of assignments with any repeated entry before using the design hypothesis. Fixing equal entries in two slots costs at most $M\mathbb E|F|^{2s-2}$ by factoring out their two unit phases. Summing over slot pairs and applying $d u^{2s-2}\le u^{2s}+d^s$ for $d\ge0$ gives, for any $c\ge0$,

$$
cB\le Q+\big(c(2s)^2 M\big)^s.
$$

For assignments with distinct entries, give each message a color from the $2s$ slots. Among assignments with each message colored by its own slot, $D$ determines the entire assignment. To see this, cross the positive slots of one assignment with the negative slots of another and vice versa. Each resulting tuple is injective by the colors. Equal differences give equal full sums of the crossed tuples, so the two ranges coincide. Colors then force agreement in every slot. Averaging over all colorings bounds multiplicity by $L=(2s)^{2s}$. See [SubsetSumFourier](../../Core/InformationTheory/SubsetSumFourier.lean) and [SubsetSumPacking](../../Core/InformationTheory/SubsetSumPacking.lean).

### Packing and balancing

Sum $1+t(bs/2-\|D\|^2)$ over prefix collisions. The mean-square estimate makes the sum at least $Q$. On distinct entries, bound each term by the corresponding exponential and sum over all possible suffix vectors with multiplicity at most $L$. Repeated entries contribute at most $(1+tbs/2)B$. Taking $c=2(1+tbs/2)$ above yields

$$
M^{2s} e^{-aP}\le Q\le 2L e^{bS} + \big(2(1+tbs/2)(2s)^2 M\big)^s.
$$

Choose $a=\lfloor n S/(P+S)\rfloor$ to balance $aP$ and $bS$. Solving the quadratic inequality for $M^s$ gives the result up to a polynomial factor, absorbed by any positive rate slack. See [Gaussian](Gaussian.lean), [Finite](Finite.lean) and [Scale](Scale.lean).
