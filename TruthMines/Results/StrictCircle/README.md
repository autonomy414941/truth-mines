# A left jump in the asymptotic spectrum at the pentagon

**[De Boer, Buys and Zuiddam, Problem 7.1](https://arxiv.org/pdf/2404.16763#page=41)
has a negative answer.** There is a single point $F$ of the finite graph
spectrum and an $ε>0$ such that

$$
F(E_{p/q})+ε\le F(E_{5/2}) \qquad(2\le p/q<5/2).
$$

See `common_point` and `problem_7_1` in [Solution.lean](Solution.lean)
(specified as `Claim.common_point` and `Claim.problem_7_1` in
[Statement.lean](Statement.lean)). The theorem `problem_7_1` gives an
explicit sequence $(5n+2)/(2n+1)$, strictly increasing to $5/2$, and
proves a uniform positive lower bound on the asymptotic spectrum
distance to the pentagon. This leaves left continuity of Shannon capacity
open. The point obtained by separation need not minimize either evaluation.

## Model and earlier results

In the paper $E_{p/q}$ has residues modulo $p$ as vertices and distinct
residues at circular distance less than $q$ are confusable. As in
[GraphSpectrum](../../Core/Combinatorics/GraphSpectrum/Definitions.lean), we store the complement.
In [Statement.lean](Statement.lean) (with helpers in [Fractions.lean](Fractions.lean))
adjacency means both arcs have length at least $q$. A comparison is a homomorphism in this convention.
The two operations are join and OR product. A spectral point is a
nonnegative, monotone, additive and multiplicative real function taking
the distinguishability clique of size $a$ to $a$.
The [distance](../GraphCompleteness/Statement.lean) allows the whole
infinite graph spectrum. Every finite point extends by
[the finite-target formula](../../Core/Combinatorics/GraphSpectrum/Extension.lean).

The paper proves right continuity, relates left continuity to asymptotic
equivalence of open and closed circle graphs in Theorem 4.12, and rules
out ordinary equivalence in Theorem 5.7.
[Oli Research](https://github.com/skishore23/Oli-Research/blob/main/conjectures/graph-spectrum-accumulation/LEFT-CONTINUITY.md)
gives the sharp $4^n$ bound on the retained domain in the pentagon
when each output stays in its original site bin, and discusses extensions
with limited changes of bins. We allow all coordinates of the output
to depend on the entire input, including the choice of bins.
The [fractional spectrum separation](../FractionalSpectrum/README.md)
supplies pentagon matrices and a method of balancing two distances.
Its source and target both use extra labels inside each site.

## The comparison bound

Write $aG^n$ for the join of $a$ copies of the OR power.
[Barrier.lean](Barrier.lean) proves that a fixed $0<ρ<1$ works for
all $2p<5q$ and all $n,a,b$ in

$$
aE_{5/2}^n\longrightarrow bE_{p/q}^n
\quad\Longrightarrow\quad a\le bρ^n.
$$

Split the domain by output copy. A [block](Block.lean) landing
in one copy has $N$ inputs, identified by input copy and pentagon
word. Write $5x=pi+u$, $0\le u<p$, for each output letter $x$.
This gives a site $i$ modulo five and an offset $u$. A pair is **close**
if the sites are equal or consecutive. Each of the following forces
confusability of the output letters.

* The pair is close.
* The sites differ by two, oriented as $i\to i+2$, and the offset
  fails to increase in that direction.

Indeed, separation would require both arcs in the scaled coordinates
to be at least $5q>2p$. If every coordinate satisfies one of the
two conditions, the inputs share a copy and are close in every position.

Let $M$ be the number of distinct output site words.
We first show $M\le 5^n\exp(-dn)$ for some $d>0$, then show
that repetitions cannot restore the lost rate.

## Counting extra pairs

Choose one representative at each occupied site word. The number of
ordered pairs satisfying the two conditions coordinatewise is at most
$15^n$. For each of at most $5^n$ representatives, the other input
has a fixed copy and at most $3^n$ possible words.

Here is the lower bound, allowing arbitrary offsets on the two sides.
For sets $A,B$ of site words let $P_z$ be the ordered pair count divided
by $15^n$, with weight one at a close coordinate, $z$ at a failed
two-step comparison, and zero otherwise. Put $p=P_0$ and let $w$ be
the average of the two uniform densities. For some fixed $r>1$,
integer $k>0$ and $c>0$, [Expansion.lean](Expansion.lean) proves

$$
P_z\ge (1+cz)^n (p/w^r)^k \qquad (0\le z\le 1,\ w>0).
$$

For $A=B$, [Lower.lean](Lower.lean) gives $p\ge w^4$. It mixes over
products of binary edges. On each edge the two endpoints differ
with probability $2/3$, and a two-point polynomial inequality
iterates. Taking $z=1$ now gives $(1+c)^n(M/5^n)^{4k}\le 1$.

The proof of expansion uses three estimates.

1. **Entropy loss.** Generate each uniform close pair by revealing
   one random endpoint and choosing the other uniformly from its
   three neighbors including itself. For any nonnegative function
   on the 15 pairs, at least $1/194400$ of its entropy remains on
   average after the reveal. Here entropy means
   $\mathbb E[h\log h]-\mathbb E[h]\log\mathbb E[h]$.
   [Gap.lean](Gap.lean) links any two entries by three row or column
   moves and controls square-root differences on each.
   Testing the marginal laws against the sizes of the slices gives
   $199999\log p\le200000\log w$ when $p>0$
   ([SmallSet.lean](SmallSet.lean)). With $r=1+10^{-6}$ and $k=10^6$,
   the initial potential $(p/w^r)^k$ is at most $p^2$.
2. **Finding failures.** Condition on the visible endpoints at all
   other positions. The completions from the two sides are independent.
   The table at position $i$ has entries $h_{ab}=f_a g_b$, the product
   of two conditional slice densities. Charge $i$ the expected residual
   entropy of this table after revealing one endpoint at $i$ too.
   [Entropy.lean](Entropy.lean) tests with the product of the hidden
   marginals. [Charge.lean](Charge.lean) bounds the sum of charges by
   $-p\log p$. On a fiber where the residual entropy is at most
   $10^{-6}$ times the table mean on close pairs, each close entry
   is at least half the mean. Every two-step entry is at least
   $1/60$ of the mean by the product form and a common neighbor.
   Compare the ten conditional median offsets around the alternating
   cycle of two-step shifts. Some median fails to increase, yielding
   a rectangle of failures of at least a quarter of that entry
   ([Cycle.lean](Cycle.lean)). Averaging gives, whenever the charge
   is at most $p/(2\cdot10^6)$, a two-step pair with failure mass
   at least $p/12000$ under the remaining close coordinates.
3. **A common rectangle.** The medians above can depend on the
   exposed endpoints. To apply induction we need a rectangle
   independent of them. Split the two slices at a pooled median
   of the scores, reversing signs if needed. Failures with scores
   straddling the cut form a rectangle. Recurse on the two strict
   sides of the cut. Each has pooled mass at most half the parent
   mass, so the sum of $r$-th powers contracts by $2^{1-r}$.
   [Rectangle.lean](Rectangle.lean) and [Witness.lean](Witness.lean)
   extract a rectangle retaining a fixed fraction of $p/w^r$.

If $-\log p\ge n/(4\cdot10^6)$ the initial saving pays for the
whole growth factor. Otherwise at least half the coordinates have
low charge. In [Derivative.lean](Derivative.lean), differentiating
$P_z$ marks one failed coordinate and preserves the weights on the
rest. Apply induction to the extracted rectangle at each low-charge
coordinate. With $c$ small enough, the derivative dominates that of
the asserted bound.

## Controlling repetitions

Put $β=(\sqrt5-1)/2$ and $R(t)=1+2t$. Pull back the tensor power of
the matrix with diagonal one, value $β$ on consecutive sites and zero
elsewhere. Write $T$ for its sum of entries. On its support let $i,j$
count differences in input and output words respectively, so the
entry is $β^j$. For $1\le u\le 2β$ the following are bounds on sums.

| Sum | Entry on this support | Bound |
| --- | --- | --- |
| $T$ | $β^j$ | $\ge N^2(R(β)/5)^n$ |
| $X$ | $β^j u^i$ | $\le NR(βu)^n$ |
| $Y$ | $(β/u)^j$ | $\le NR(β/u)^n$ |
| $Z$ | $β^i$ | $Z^4\le N^3 M R(β)^{4n}$ |

[Pull.lean](Pull.lean) uses the constant component and the signed
pentagon matrix. [Boxes.lean](Boxes.lean) reduces $Y$ to parameter
$1/2$, where a row averages over binary boxes with at most $2^n$
preimages. For $Z$, fix a row and let $L$ be the size of its output
fiber. Every neighbor must be close to the inputs of **all** members
of this fiber. At a coordinate where they use two letters, at most
two options remain, of total weight at most $1+β$. The saving pays
for both input letters since $2(1+β)^4\le R(β)^4$. Thus the fourth
power of the row sum times $L$ is at most $R(β)^{4n}$.
Sum over fibers and apply Cauchy–Schwarz twice ([Fiber.lean](Fiber.lean)).

Choose $u^m=1/β$. The entries satisfy the identity underlying
$T^{2m+1}\le (XY)^m Z$ by Hölder ([Balance.lean](Balance.lean)).
The two tilted log rates have combined excess at most $(u-1)^2$.
Taking $m$ large makes $4m(u-1)^2<d/2$. [Rates.lean](Rates.lean)
then gives $N\le(5ρ)^n$.

Finally [Separation.lean](Separation.lean) uses the existing
[amplification and separation](../../Core/Combinatorics/GraphSpectrum/Catalyst.lean)
to obtain witnesses with uniform slack. To get one point, take an
ultrafilter limit along the targets with parameters $5j!/(2j!+1)$.
For fixed $2p<5q$ an equally spaced embedding works whenever $p$
divides $j!$.
