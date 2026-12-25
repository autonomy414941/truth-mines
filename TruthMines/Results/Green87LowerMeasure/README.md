# Positive Fourier coefficients of the Green–Sawhney lower measure

[Green, Problem 87](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=41)
asks whether the limiting probability that a random permutation fixes some
$k$-set has a constant leading coefficient. In
[Green and Sawhney, *The proportion of permutations fixing a k-set*](https://arxiv.org/abs/2604.28116),
Theorem 1.1 gives a smooth periodic coefficient $f$ that is a positive
constant times $g * \mu * \mu'$ on $\mathbb R/\mathbb Z$. They show that
$\widehat g$ never vanishes. Their Remark 1 asks whether $\mu*\mu'$ is uniform.

The result here concerns the **lower factor** $\mu'$. Among the first $N$
positive integer frequencies, at least $\gg N^{25/37}$ have
$\operatorname{Re}\widehat{\mu'}(k)>0$. Thus a constant $f$ would force
$\gg N^{25/37}$ exact Fourier zeros of the upper factor $\mu$ in that range.
Finding a shared nonzero frequency remains open. The separate monotonicity
question in Problem 87 also remains open.

## Precise result and verification boundary

Write $c=-\log(\log 2)/\log 2$, and use
$C(k)=\operatorname{Re}\widehat{\mu'}(k)/h'(0)$, where $h'(0)>0$ is
the survival constant for the lower walk. For $n\ge1$ put

$$
D_n=2^{370n},\qquad p_n=3^{-1060}2^{-120n}.
$$

[Statement.lean](Statement.lean) (`Claim.lowerMeasure_modes`, proved in [Solution.lean](Solution.lean) as `TruthMines.Results.Green87LowerMeasure.lowerMeasure_modes` via [Main.lean](Main.lean)) establishes that
for every nonempty finite $S\subset\mathbb Z$ of diameter at most $D_n/32$,

$$
C(0)\,\#\{k\in S-S:C(k)>0\} \ \ge\ \tfrac12 |S|p_n.
$$

The theorem takes two explicit coefficient limits as hypotheses. They
are the partial sum limit in (15.24) and the horizon limit in Proposition
15.6 of Green–Sawhney, each tested on individual cosines. The published
existence and identification of these limits are external inputs. Lean
checks the bound before either limit, the passage through both limits and
the count of distinct differences. In particular
[`Claim.coeff_lower`](Statement.lean) (proved in [Solution.lean](Solution.lean) as `coeff_lower` via [Kernel.lean](Kernel.lean)) is unconditional for all finite cutoffs and
all $L\ge1060+1000n$.

To read off the exponent, take $S=\{0,\ldots,N\}$ and the smallest $n\ge1$
with $32N\le D_n$. Then $D_n=O(N)$ and $p_n=3^{-1060}D_n^{-12/37}$.
Discard zero and use $C(-k)=C(k)$. The same difference-set estimate
works on a prescribed sublattice by taking $S$ in that sublattice.
The implication for $\mu$ uses the Fourier product formula and the
nonvanishing of $\widehat g$ from the paper.

## Correspondence with the lower walk

The following explains the finite formula in [Process.lean](Process.lean)
and [Layers.lean](Layers.lean). Equation and section numbers refer to
[Green–Sawhney v1](https://arxiv.org/pdf/2604.28116v1).

* In §§5.1 and 5.3, the block $(i,i+1]$ contributes $j$ independent
  locations with probability weight $e^{-1}/j!$ for the count. The walk
  increment is $1-j$. Rounding a uniform location $u$ gives the least
  $k\ge1$ with $H_k\ge u\log 2$. The CDF is
  $\min(1,\max(0,H_k/\log 2-i))$. The difference of two successive
  values gives `atom i k`, the probability of the integer $k+1$.
  [Atoms.lean](Atoms.lean) checks that the finite range suffices and
  that each mass is at most $8/2^i$.
* For a list $a$ of marks, `sums` adjoins each translate of the
  previous subset sums. This gives one binary choice per occurrence,
  irrespective of order, including for repeated marks. After $i$ blocks
  the walk height is $i-|a|$. Hence `tau` is exactly the distinct count
  divided by $2^{|a|}$ in (6.1).
* The normalized weight $R(d)=h'(d)/h'(0)$ is determined by the lower
  version of (8.5). Solving for the unique upward step gives

$$
R(0)=1,\qquad R(d+1)=e R(d)-\sum_{j=0}^d R(d-j)/(j+1)!.
$$

  This is `renew`. [Poisson.lean](Poisson.lean) proves
  $R(d)\ge (d+2)/2$ by showing that $R(d)/(d+2)$ is nondecreasing.
* In the term indexed by $m$ in (15.24), the prefix must stay at
  or above $-m$ and attain $-m$ by time $L$, including time zero.
  The support condition on the infinite path under $\omega'_m$
  makes this equivalent to the minimum and first-attainment conditions
  there. The function `killed` drops steps crossing the boundary, records
  a visit by a Boolean flag and uses the terminal weight $R(m+L-|a|)$.
  This is the cylinder mass in (8.6) divided by $h'(0)$.
  `walk` specializes to $m=0$.
* `coeff c L M k` sums those terms through $m=M$, testing against
  $\tau^c\cos(2\pi k\log_2\tau)$. Summability at fixed $L$ follows
  from the finite mass in (15.24) by comparison with the constant
  test. Cosines are Lipschitz on the circle, so Proposition 15.6 gives
  the second limit. `exponent_le` checks $c\le1$.

## How concentration persists

Green–Sawhney §15.5, especially (15.30)–(15.33), proves positive total
mass by a second moment bound. The new estimate locates mass on shrinking
arcs. [Concentration.lean](Concentration.lean) proves for every
$L\ge1060+1000n$ and $c\le1$ that the normalized $m=0$ contribution
with $\tau\ge1-1/D_n$ is at least $p_n$.

1. Start with 1060 empty blocks. In each of the next $n$ groups of
   1000 blocks retain exactly 630 marks, requiring all subset sums to
   stay distinct. With $r$ marks there are at most $3^r$ forbidden
   differences. Since $3^{630}<2^{1000}$, the conditional failure
   probability per draw is at most $1/10000$, even if the group places
   all marks in its first block. [Distinct.lean](Distinct.lean) and
   [Blocks.lean](Blocks.lean) sum over their locations and counts,
   checking the lower bound
   $(9999/10000)^{630}e^{-1000}1000^{630}/630!\ge2^{-120}$.
   This leaves a walk at height $1060+370n$ with $\tau=1$.
2. For all remaining blocks use excess height
   $t=i-|a|-370n-1040$, margin $F=1-D_n(1-\tau)$ and the value
   $V(t,F)=tF-3(1-(3/4)^t)$ for $t\ge0$.
   [Tail.lean](Tail.lean) proves that the remaining expected payoff is
   at least $V/4$. The terminal comparison uses the lower bound on $R$.
   At the end of the prefix $V(20,1)/4>1$.
3. For the induction, suppose $V>0$. The supporting line of slope
   $F-(3/4)^t$ has nonpositive intercept, so dropping transitions below
   excess height zero can only help the linear bound. The zero-mark
   transition gains an additional $(3/4)^t/4$ before Poisson weighting.
   [Collisions.lean](Collisions.lean) bounds the expected drop in
   $\tau$ after $j$ draws by $(2^j-1)2^{|a|}8/2^i$ by counting overlaps
   with the new translates. Its cost in $V$ is at most
   $(3/4)^t2^j/64$. Since $\sum_j2^j/j!=e^2<16$, the gain covers the cost.
   [Barrier.lean](Barrier.lean) checks this comparison with the truncated
   exponential sums at the boundary.

Finally [Kernel.lean](Kernel.lean) tests on
$|\sum_{j\in S}e^{2\pi i j x}|^2$. The test is nonnegative on the
circle and at least $|S|^2/2$ on the arc from $\log_2(1-1/D_n)$ to
zero. Thus all layers can be included while retaining the contribution
from the prefix construction. Each fixed difference occurs at most
$|S|$ times, and every cosine coefficient is bounded above by $C(0)$.

The concentration estimate also transfers directly to that closed arc
by the upper bound on the limsup for closed sets under weak convergence.
The limiting mass there is at least $h'(0)p_n$. Its length is $O(D_n^{-1})$,
so in particular $\mu'$ cannot have an $L^2$ density. This last observation
is a consequence of the estimate by Cauchy–Schwarz. The formal Fourier
argument uses the continuous test above throughout.
