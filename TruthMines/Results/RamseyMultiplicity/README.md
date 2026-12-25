# Ramsey multiplicity of cliques

Let $c_t$ be the limit, as $N$ tends to infinity, of the minimum proportion
of monochromatic $t$-sets in a red/blue edge-colouring of $K_N$.
[Limit.lean](Limit.lean) proves that this limit equals `multiplicity t`.
The benchmark $p_t=2^{1-\binom t2}$ is the probability that a fixed
$t$-set is monochromatic under independent fair edge colours.

[`multiplicity_uniform_neighbourhood`](Solution.lean) (proved via [NeighbourhoodBound.lean](NeighbourhoodBound.lean)) proves

$$
c_t < 0.76962364\,p_t \qquad (t\ge 6).
$$

The proof takes the better of two explicit constructions for each $t$.
The largest of these combined factors occurs uniquely at $t=12$
(`combined_lt_peak` and `combined_peak`). This is a maximum for the
construction. The exact values of $c_t$ are a separate question.

## Comparison

The general factor $0.835$ of Jagger, Šťovíček and Thomason is reported
by [Parczyk, Pokutta, Spiegel and Szabó](https://doi.org/10.1007/s10208-024-09675-6)
for $t\ge 7$ and by [Even-Zohar and Feinstein, Section 2.1](https://arxiv.org/abs/2612.16697)
for $t\ge 6$. [The full-space construction](Main.lean)
in this repository gives a uniform factor of $0.776365$ for $t\ge 6$.
Stronger bounds for individual small cliques remain applicable.

The only full-space factors above $0.769$ occur at $t=11,12$ in this
range. The table compares factors relative to $p_t$. The lower bounds
in the middle column concern the expected densities of the full-space
construction. [NeighbourhoodBound.lean](NeighbourhoodBound.lean) checks
the comparisons by exact rational arithmetic.

| $t$ | Full-space factor | Punctured neighbourhood factor |
| ---: | ---: | ---: |
| 11 | $>0.77633798$ | $<0.762844554$ |
| 12 | $>0.77636462$ | $<0.769623640$ |

The improvement extends to infinitely many sizes.
[`neighbourhood_gain`](Solution.lean) (proved via [NeighbourhoodGain.lean](NeighbourhoodGain.lean)) proves that for every
$t\ge 10$ with $t\bmod 8\in\{2,3,4\}$ the punctured neighbourhood saves
more than $2^{-\lfloor t/2\rfloor}/3$ in the factor relative to the
full-space construction.

## Construction and counts

Use an elliptic quadratic sign $Q$ on $\mathbb F_2^{2k}$ with bias
$g=-2^{-k}$. Independently assign each graph vertex a uniform label from

$$
S=\{x\ne 0:Q(x)=+1\}.
$$

An edge with labels $x,y$ is red if $Q(x+y)=+1$ and blue otherwise.
Repeated labels give red edges. The full-space comparison samples all
labels in dimension $2(t-1)$. The new bound uses $k=t$.
[WeightedSampling.lean](WeightedSampling.lean) justifies the first
moment bound for any rational label distribution.

Give each label of $S$ twice its ambient mass, initially $2u$ with
$u=4^{-k}$. The total mass is $M=1+g-2u$. Each prescribed edge
contributes twice its indicator. [Punctured.lean](Punctured.lean)
computes the resulting red count by $R_0(g,u)=1$ and

$$
R_{n+1}(g,u)=2^{n+1}(g^2-u)R_n(g,u)
             +(1+g-2g^2)R_n(2g,2u).
$$

A radical pivot is red-adjacent to every remaining label. Its available
ambient mass is $g^2-u$ because only the origin is removed. A nonradical
pivot restricts to an orthogonal hyperplane, doubling the bias and the
ambient mass of zero. On the blue side, the origin has no blue neighbours
in the positive set, so deletion preserves the unnormalized blue count
$B_t(1,g)$ for $t\ge 2$. The new factor is
$(R_t(g,u)+B_t(1,g))/(2M^t)$.

At $k=t$, the first red pivot must be nonradical. The first blue pair
contributes precisely $M$. After cancellation, the blue recursion has
one fewer step than in the full-space comparison.
[BlueCycle.lean](BlueCycle.lean) groups four successive pair removals
to determine the saving on the three residue classes above.
[NeighbourhoodGain.lean](NeighbourhoodGain.lean) bounds the remaining
normalization cost and proves the quantitative comparison.

## How far can uniform quadratic labels go?

Give each vertex an independent uniform label from **all** of a finite
elementary abelian 2-group $V$. Colour the edge between labels $x,y$ by a
binary quadratic sign $q(x+y)$, with $q(0)=+1$. The polar form may be
degenerate. This includes Thomason's products of $K_4$ and $M_4$ as
described by [Even-Zohar and Linial, Section 4](https://arxiv.org/abs/1312.1205).
The factor is the monochromatic probability divided by $p_t$, including
assignments with repeated labels.

Write $n=t-1$ and let $m=5$ for $4\le t\le 7$ and $m=n$ for $t\ge8$.
[QuadraticOptimum.lean](QuadraticOptimum.lean) proves that the least
factor over **every** space and form at order $t$ is

$$
\operatorname{optimum}(n)
= \frac{\operatorname{red}(n,-2^{-m})+
         \operatorname{blue}(n,-1,-2^{-m})}{2}.
$$

Equality holds exactly when the mean sign is $-2^{-m}$. The optimum
over $t\ge6$ peaks at $t=12$ with the exact factor given by
[`ratio_peak`](BlueBound.lean), approximately $0.776364629$.
[QuadraticBlowup.lean](QuadraticBlowup.lean) proves the same minimum for
limits of balanced blow-ups. For fixed $t$, each label gets equally many
vertices and the total order tends to infinity. The group, form and
replication number can all vary along the sequence.

[QuadraticLimit.lean](QuadraticLimit.lean) proves that as $t$ grows the
minima converge to a number strictly between $0.760438370746$ and
$0.760438370747$. For $t\ge64$, [QuadraticRigidity.lean](QuadraticRigidity.lean)
shows that a factor at most $0.823589$ already forces the exact optimum.
The least number of labels achieving this threshold is $4^{t-1}$.

[QuadraticSeparation.lean](QuadraticSeparation.lean) settles the comparison
for the punctured positive set in dimension $2t$ at every $t\ge4$.
Its factor is strictly smaller than the whole-space minimum exactly when
$t\ge10$ and $t\bmod 8\in\{2,3,4\}$. At these sizes the unrestricted
constant $c_t$ is more than $p_t 2^{-\lfloor t/2\rfloor}/3$ below the
best whole-space limiting density. At all other sizes this particular
punctured construction is strictly worse than the whole-space optimum.

The positive limit rules out obtaining the decay conjectured by Rödl
through uniform whole-space quadratic signs. The unrestricted ratio
$c_t/p_t$ could still decay to zero. See the introduction of
[Even-Zohar and Feinstein](https://arxiv.org/abs/2612.16697).

## Verification

Formal claim specifications (`Claim.*`) live in [Statement.lean](Statement.lean) and their machine-checked proofs in [Solution.lean](Solution.lean).

```sh
lake build TruthMines.Results.RamseyMultiplicity.Solution
python3 -B tools/verify_lean.py --compiled --timeout 900 \
  TruthMines/Results/RamseyMultiplicity/*.lean
```
