# Binary adder designs of odd order

Let $M$ binary columns of length $n$ have distinct coordinatewise integer sums for all distinct subsets of exactly $h=2s-1$ columns, with $s\ge2$. Equivalently, $n$ fixed counting tests must identify any $h$ defective items among $M$ items. For any $t\ge0$, let

$$
P=\ln\frac{4^s}{\binom{2s}{s}},\qquad S=\ln\sum_{d=0}^{2s-1}\exp\left(t\left(\frac{2s-1}{4}-\left(d-\frac{2s-1}{2}\right)^2\right)\right).
$$

Then the asymptotic rate in nats satisfies

$$
\limsup_{n\to\infty}\frac{\ln M}{n}\le\frac{PS}{sS+(s-1)P}.
$$

The [hypothesis](../../Core/InformationTheory/SubsetSumPacking.lean) (`Tests`) quantifies over finite subsets of the item type and requires equality of all integer test counts to imply equality of the subsets. [Solution](Solution.lean) proves `odd_design_rate` (specified in [Statement](Statement.lean)) uniformly over all matrices for sufficiently large $n$ with any positive slack, and `three_design_rate` verifies $M\le2^{0.50877991n}$ for three items using $t=\ln(3)/2$.

## External problem

[D’yachkov, Section 5.1.1](https://arxiv.org/pdf/1401.7505#page=45) asks about improving the entropy bound for designs. Equation (7) gives an upper bound for odd-order $B_h$ codes, which also require uniqueness for multisets. See also [Fan, Gu, Hachimori and Miao, Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8) for that bound and [D’yachkov, Polyanskii, Shchukin and Vorobyev, Section III.F](https://arxiv.org/pdf/1701.06085#page=5) for the corresponding binary compositional channel.

Here are numerical evaluations in bits rounded upwards. The new column uses $t=\ln(3)/2$ for three and $t=2/h$ for larger orders. The entropy bound uses $H(\mathrm{Bin}(h,1/2))/h$.

| $h$ | Entropy bound | Equation (7) for multisets | New bound for subsets |
| ---: | ---: | ---: | ---: |
| 3 | 0.603760 | 0.562602 | 0.508780 |
| 5 | 0.439639 | 0.419541 | 0.370805 |
| 7 | 0.349520 | 0.341208 | 0.297289 |
| 9 | 0.292215 | 0.290296 | 0.250488 |

The formula applies with the weaker subset hypothesis in every row. The even-order result for $2s$ requires uniqueness of sums of one more item. Applying a bound for $2s-2$ after fixing an item also loses rate. For example, at order five that argument with [the order-four bound](../EvenSums/README.md) would give 0.41698915. The displayed table is for comparison. Lean establishes the general formula and the more precise three-item number.

## One additional slot

A Fourier absolute moment uses equal numbers of positive and negative slots. An odd number of items has no such split. Use an extra slot for the prefix collision count, then record its identity explicitly when decoding.

Take a prefix of $a$ coordinates and a suffix of $b=n-a$ coordinates. Let $Q$ count tuples with $s$ positive and $s$ negative slots and zero signed sum on the prefix. Include all tuples with repetitions. The [even-moment estimates](../EvenSums/README.md) give $Q\ge M^{2s}e^{-aP}$, and for any $c\ge0$ the number $B$ of tuples with repetitions satisfies $cB\le Q+(c(2s)^2 M)^s$. These two estimates use no design hypothesis.

For each suffix coordinate, complement the bits in negative slots. If $v_i$ is twice the transformed bit minus one and $V=\sum_i v_i$, then $\sum V^2\le2sQ$ over prefix collisions. For each tuple,

$$
\sum_j (V-v_j)^2=(2s-2)V^2+2s.
$$

Averaging over the omitted slot $j$ therefore gives a single choice of slot for which the centered sum of the remaining bits has total squared norm at most $b(2s-1)Q/4$. The same slot works for the whole suffix. See [Deletion](Deletion.lean) and [Average](Average.lean).

To decode an injective tuple, record the message in the omitted slot and the suffix vector $d$ of counts among the remaining transformed bits. Fix a coloring of the messages with one color per slot, and only consider tuples whose messages have the prescribed colors. Equal records give equal full signed sums. Cross the positive slots of one tuple with the negative slots of the other, and vice versa. The colors ensure that each crossed tuple has distinct entries. The omitted item is common to both and can be canceled. The design property forces the remaining sets to agree, and colors force agreement at every slot. Averaging the coloring gives multiplicity at most $L=(2s)^{2s}$ per record. See [SubsetSumPacking](../../Core/InformationTheory/SubsetSumPacking.lean).

Summing the affine lower bound on the Gaussian over collisions and bounding the repeated tuples separately now yields

$$
M^{2s}e^{-aP}\le Q\le 2LM e^{bS}+\big(2(1+tbs/2)(2s)^2 M\big)^s.
$$

The extra factor $M$ in the first term pays for the omitted message. For candidate rate $R=PS/(sS+(s-1)P)$ choose $a$ near $nsR/P$ so that $bS$ is near $n(s-1)R$. If $M>e^{nR}$, then the first term is at most a constant times $M^s$, and dividing through gives the stated bound up to a polynomial factor in $n$. See [Gaussian](Gaussian.lean), [Balance](Balance.lean) and [Solution](Solution.lean).
