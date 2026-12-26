# Subcubic synchronization for a bounded number of letter cycles

Let a complete deterministic automaton on $N\ge1$ states have a
letter $c$ with at most $R$ directed cycles, counting fixed points.
The trees entering the cycles, all cycle lengths, and all other
letters are unrestricted. If the automaton is synchronizing, then

$$
\mathrm{rt}(A) = O_R\bigl(N^{3-1/q_R}\bigr), \qquad
a_0=1,\quad a_{i+1}=(R+1)(a_i+10),\quad q_R=a_R .
$$

Here $\mathrm{rt}$ is the shortest length of a word mapping all
states to one state. For $R\ge1$ the Lean theorem
`TruthMines.Results.BoundedCycleReset.bounded_cycles_subcubic` in
[Reset.lean](Reset.lean) gives the finite inequality

$$
 N\,\mathrm{rt}(A)^{q_R} \le (C_R N^3)^{q_R}, \qquad
 C_R=8+R^2+q_R(2\cdot4^R+6)+2(2R+8).
$$

[Cycles.lean](Cycles.lean) expresses the hypothesis by bounding the
number of disjoint nonempty sets closed under $c$. Every such set
contains a directed cycle, and the vertex sets of the cycles
themselves are disjoint closed sets. This also proves the condition
passes to the sink component. No strong connectivity is assumed.

The explicit dependence allows the cycle limit to tend to infinity.
For instance if $R\log(R+1)\le(1-\varepsilon)\log\log N$ for a fixed
$\varepsilon>0$ and all large $N$, the bound is $o(N^3)$.
Indeed $q_R\le 21(R+1)^R$ by summing the recurrence, so
$(\log N)/q_R$ grows at least as fast as $(\log N)^\varepsilon/21$,
while $\log C_R=O(1+R\log(R+1))$. This asymptotic interpretation
uses only the displayed finite inequality.

## Comparison

[Černý's conjecture, Conjecture 1 in Szykuła](https://arxiv.org/abs/2608.24245)
asks for $(N-1)^2$. [Gu](https://doi.org/10.5281/zenodo.25217464)
gives an unconditional cubic bound and a conditional subcubic one.
The result here gives a power saving for every fixed $R$. It leaves
both the general subcubic problem and the quadratic bound for these
classes unresolved.

For a single cycle there are much stronger quadratic estimates, as
surveyed in [Volkov, item D1](https://arxiv.org/abs/2508.15655).
[Berlinkov and Szykuła, Theorem 5](https://arxiv.org/abs/1412.8363)
bound the reset threshold by $2^d(2N-d)(N-d+1)$ for $d>0$ cyclic
states outside the largest cycle. Even a fixed number of cycles
allows $d$ proportional to $N$. The [two-cycle result](../TwoCycleReset/README.md)
gives a better exponent for $R=2$. Its proof has just one other
count to control at a ceiling on the specified count. With arbitrarily
many cycles, mass can pass among several rarely visited cycles. A
second system of weights controls that transfer simultaneously.

For a concrete family, rotate $R$ disjoint cycles of equal size
$s\ge3$ by one letter. Order the $Rs$ points by running through
the cycle indices in sequence and advancing the position once per
round. Add one letter for each edge of this cyclic order sending
the source to its successor and fixing every other state. Successive
edge contractions synchronize. For $R\ge3$ every letter has at
least $R$ cycles, and at least $(R-1)s$ cyclic points outside a
largest cycle.

## Proof

Work on the strongly connected sink component of size $n\le N$.
Write $X_i$ for the cycles, $b_i=|X_i|$, and $r\le R$ for their
number. A fiber $F$ of a word has profile $x_i=|F\cap X_i|$
and scaled densities $d_i=nx_i/b_i$. Thus $x_i\le d_i\le n$.

### A mean and a strict improvement

A block consists of a word $u$ of length at most $n$, followed by
$n$ copies of $c$ to reach the cycles, followed by a rotation.
Rotate by the sum of independent uniform residues modulo the $b_i$.
Every point is uniform on the cycle it reached, including when
the periods have common factors. Every block costs at most $(r+2)n$
letters. See [Rotations.lean](Rotations.lean).

Take the $r$ by $r$ matrices counting transitions between cycles
before the rotation. Choose $m\le r^2$ of the words whose matrices
span all of them. Every entry of their sum $D$ is positive, since
some short word can realize each transition by strong connectivity.
[Spanning.lean](Spanning.lean) works even for an infinite alphabet.
When prepending one block chosen uniformly from these words and
their rotations, the new $d$ has mean $Pd$ where

$$
 P_{ij}=D_{ij}/(mb_i)\ge 1/B,\qquad B=R^2N.
$$

[Balance.lean](Balance.lean) constructs positive integer weights
$z_i\le B^{4^r}$ satisfying $\sum_i z_iD_{ij}=z_j mb_j$ by
eliminating one state at a time. Set $Z=\sum_i z_i b_i$ and
$p_i=z_i b_i/Z$. The probability row $p$ satisfies $pP=p$, hence
$S=pd=(n/Z)\sum_i z_i x_i$ is preserved in mean.

For $0<S<n$, some block strictly increases $S$, by at least $1/Z$.
Otherwise all basis words have zero average change. The change is
linear in the transition matrix, so it vanishes in mean for all
short words, hence at every rotation, in particular at zero.
Absorb the $n$ copies of $c$ into the test. The affine span of the
short translates of the weighted row propagates equality to a
reset, where the value is zero or $n$. This uses the extension
principle in Berlinkov and Szykuła, Theorem 1.
See [Averages.lean](Averages.lean), [Strict.lean](Strict.lean) and
[Fibers.lean](Fibers.lean).

### Forcing growth on one specified cycle

Let $k=\lfloor N^{1/q_R}\rfloor$, $T=\lfloor N/k\rfloor$.
Assume $k$ exceeds or equals the cutoff in [Reset.lean](Reset.lean)
and $k^2<n$. Suppose one prescribed $d_j$ never exceeds $k^2$
through $2T$ blocks. On every profile attained through the first
$T$ blocks,

$$
 S\le 2Bk^2/T\le k^6.
$$

Indeed $2B e_j P^t\ge tp$ entrywise for $0\le t\le T$. At each
step the remaining nonnegative mass $2B-t\ge B$ contributes at
least one to every coordinate. Apply this at $t=T$ to the present
profile. [Process.lean](Process.lean) uses just propagation of
linear inequalities through one block.

Choose consecutive levels $a,a'$ of the recurrence so that every
cycle is frequent ($Ap_i\ge1$, $A=k^a$) or rare ($Jp_i\le1$,
$J=k^{a'}$). Some cycle is frequent from the start, so at least
one of the $R$ levels adds no new frequent cycle. Each frequent
$d_i$ is bounded by $H=A k^6$. See [Gap.lean](Gap.lean).

### Controlling the rare cycles

Construct nonnegative weights $w$, zero on frequent cycles, with
$1\le w_i-(wP)_i\le2$ on the rare ones. Start at zero and add one
unit whenever the lower inequality fails. The upper inequality
persists. Throughout, $w_i\le2ABp_i$. Indeed the nonnegative row
$2ABp-w$ has mass at least $2B$ on a frequent coordinate. Thus
$2ABp_i-(wP)_i\ge2$ everywhere, leaving room for the increment.
This proves termination as well as $w_i\le E=\lfloor2AB/J\rfloor+1$.

Write $L=wd$ and $L'=wPd$. Let
$v_i=(w_i-(wP)_i)(d_i-H)+2H$. On frequent cycles $v_i\ge0$,
and on rare ones $v_i\ge d_i$. If any count exceeds $D_0=k^{a+8}$
then some rare density exceeds $4rH$. Consequently

$$
 \sum_i v_i=L-L'+2rH>4rH,\qquad
 L\le E\sum_i v_i\le 2E(L-L').
$$

In particular $(1+1/(2E))L'\le L$. See [Barrier.lean](Barrier.lean).

Suppose all profiles with counts bounded by $D_0$ have score at
most $s\ge0$ through a time at most $T$. With $h$ steps remaining
before this time, [Extension.lean](Extension.lean) proves

$$
 (1+1/(2E))^h(S-s)\le nL .
$$

At $h=0$ a positive excess implies a count outside the box and
$L\ge1$. At a positive excess the induction step takes the mean of
the preceding linear inequality and applies contraction. At
nonpositive excess the inequality is automatic. Since $L\le rEn$
and $Z n^2 r E<2^{k^2}$, a strict score improvement from the best
bounded profile forces a better bounded profile within $2Ek^2+1$
steps including the first improvement.

[Counting.lean](Counting.lean) counts these bounded profiles only.
[Scale.lean](Scale.lean) checks

$$
 (D_0+1)^r(2Ek^2+1)\le T
$$

using $EJ\le k^{a+3}N$ and $a'=(R+1)(a+10)$. Starting with a
singleton on a cycle would give too many distinct bounded profiles.
Thus [Rendezvous.lean](Rendezvous.lean) supplies a fiber with
$d_j>k^2$ in $2T$ blocks for any specified $j$.

### Summing rank decreases

Apply $c^n$ to a set of size greater than $T$. Unless it compresses
the set, some cycle contains $t>T/r$ of its points. Then
$k^2t\ge n$ and $n>k^2$. The fiber supplied on this cycle receives
more than one of those points on average over rotations. A collision
therefore costs at most $(2R+6)NT$ letters. For ranks at most $T$
use the ordinary pair bound $N^2$. There are at most $N$ large-rank
and $T$ small-rank steps. Entering the sink component costs at most
$N^2$ more letters. Hence $k\,\mathrm{rt}(A)\le(2R+8)N^3$.
For roots below the cutoff the ordinary cubic estimate suffices.
See [Compression.lean](Compression.lean) and [Reset.lean](Reset.lean).
