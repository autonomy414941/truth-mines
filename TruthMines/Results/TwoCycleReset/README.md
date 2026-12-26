# A subcubic reset bound for a letter with at most two cycles

In a complete deterministic automaton, fix one letter and draw an
arrow from each state to its image. Suppose this graph has at most
two directed cycles, counting fixed points. Both cycle lengths and
all the trees feeding them are unrestricted. For every synchronizing
automaton with such a letter, [Reset.lean](Reset.lean) proves

$$
\mathrm{rt}(A)^4 \le 1031^4\cdot 6400\, n^{11}
                    (1+\lfloor\log_2 n\rfloor).
$$

Here $n\ge1$ is the number of states and $\mathrm{rt}$ is the length
of a shortest word mapping all states to one state. Thus the bound is
$O(n^{11/4}(1+\log n)^{1/4})$. The statement
`TruthMines.Results.TwoCycleReset.two_cycle_reset_bound` allows arbitrary
other letters and does not assume strong connectivity.

## Scope and comparison

[Černý's conjecture](https://arxiv.org/abs/2608.24245) asks for
$(n-1)^2$ for all synchronizing automata. [Gu](https://doi.org/10.5281/zenodo.25217464)
gives an unconditional cubic bound and a conditional subcubic one.
The result here gives an unconditional power saving for the class above.
The quadratic question is open in this argument.

For **one** cycle, stronger quadratic bounds are known.
[Volkov, item D1](https://arxiv.org/abs/2508.15655) surveys these
and the quasi-one-cluster result. For a letter with $d$ cyclic states
outside its largest cycle,
[Berlinkov and Szykuła, Theorem 5](https://arxiv.org/abs/1412.8363)
give $2^d(2n-d)(n-d+1)$ for $d>0$. With two cycles, $d$ is
the length of the shorter cycle. It may be a positive fraction of $n$.
The new bound is uniform in that length. The
[two cycle lengths problem](https://arxiv.org/abs/1403.3992)
concerns cycles of the full underlying digraph, a different condition.

For example, rotate two disjoint $r$-cycles $X_i,Y_i$ by one common
letter. Add a letter mapping $X_0$ to $Y_0$ and another mapping $Y_0$
to $X_1$, each fixing the other states. Conjugating by rotations gives
all individual edge contractions along a directed $2r$-cycle, so the
automaton synchronizes. For $r\ge3$ every letter has at least $r$
cyclic states outside its largest cycle.

[Cycles.lean](Cycles.lean) formulates the condition as the absence of
three disjoint nonempty sets closed under the letter. Each cycle gives
such a set, and every such set contains a cycle by finiteness. The
condition passes to the sink component. Iterating the letter $n$ times
puts all points on the cycles.

## Proof

Work first in a strongly connected automaton. We need some states
from a **specified** cycle to reach a common target, even if a large
number of states from the other cycle already do so. This restriction
is important for compressing a given subset.

### Two counts and two words

Let the cycles be $X,Y$ of sizes $a,b$. For a fiber $F$ of a word,
write $i=|X\cap F|$, $j=|Y\cap F|$. Call $(i,j)$ its profile.
A block starts with a word $u$ of length at most $n$, followed by $n$
copies of the distinguished letter. At this point let $m_u$ count
points of $X$ that have gone to $Y$, and $n_u$ points of $Y$ that
have gone to $X$. Finish the block by rotating through the sum of
independent uniform residues modulo $a$ and $b$. Each point is then
uniform on the cycle it reached. All blocks have length at most $4n$.

Prepending the block changes the counts to $i',j'$ with means

$$
\mathbb E i'=i+m_u(j/b-i/a),\qquad
\mathbb E j'=j-n_u(j/b-i/a).
$$

See [Rotations.lean](Rotations.lean). Choose $u,v$ with independent
flow vectors $(m_u,n_u),(m_v,n_v)$ if possible. In the dependent
case just make the sums $M=m_u+m_v$ and $N=n_u+n_v$ positive,
using strong connectivity. [Flows.lean](Flows.lean) verifies this
choice. Select one of these two words uniformly. Then

$$
P=Ni+Mj,\qquad
\mathbb E P'=P,\qquad
\mathbb E i'=i+\tfrac M2(j/b-i/a).
$$

If $i+j>0$ and $i<a$, **some** block strictly increases $P$.
Otherwise both chosen words give equality in the mean. Thus
$(Nm_u-Mn_u)(j/b-i/a)=0$. Independence forces $j/b=i/a$ or
the flow vectors all lie on one line. Either way every short word
gives equality in the mean and hence at every rotation. In particular
the zero rotation gives equality for all $|u|\le n$. Absorb the $n$
fixed copies of the letter into the test. The affine span of translates
of the row with weights $N,M$ on the two cycles is generated through
length $n$, so equality persists up to a reset. At a reset the score
is either zero or $Na+Mb$, a contradiction.
[Variation.lean](Variation.lean) and [Averages.lean](Averages.lean)
implement this weighted extension argument, following the principle
in Berlinkov and Szykuła's Theorem 1.

### Controlling the count on the other cycle

Suppose $i$ cannot exceed $s<a$. Take $K\ge\max(s,sb/a)$,
$D\ge2K$, with $D$ of order $\sqrt{n(1+\log n)}$.
Start at $(1,0)$. Merely increasing $P$ may visit too many profiles.
We show that $8(K+1)^2D$ blocks suffice to exceed $s$.

**Moderate ratio.** If the first count stays at most $s$ for
another $h$ steps, [Profile.lean](Profile.lean) shows

$$
h(P-Ns-MK)\le 2b(s-i).
$$

Indeed $2b\,\mathbb E(i'-i)\ge P-Ns-MK$ and the mean score stays
fixed. Sum by induction. If $N\le DM$, take $h=D$ and use
$b\le D^2$. This gives $j\le 4KD$ for every profile with that much
time remaining. The resulting box bounds the number of possible
strict increases of $P$.

**Large ratio.** If the largest first count is $s$, a profile $(s,l)$
with at least one more step available has $l\le sb/a\le K$ by the
mean formula. Suppose that no lexicographic improvement of $(s,l)$
is possible. Write $g=P-Ns-Ml$ and $d=s-i$. At $g>0$ we have $d\ge1$
and $Mj>Nd$. Since $N>DM\ge 2KM$,

$$
2b\,\mathbb E(i'-i)\ge Mj-MK\ge Nd/2.
$$

Choose an integer $E>0$ with $EN\ge4b$. Thus $\mathbb E d'\le
(1-1/E)d$ at a positive excess. [Contraction.lean](Contraction.lean)
proves, with $h$ more steps free of improvement,

$$
(1+1/E)^h g \le 2n^2 d.
$$

The base case follows from $M\le2n$ and $j\le b$. In the induction
the case $g\le0$ is immediate. Otherwise take the mean of the previous
linear inequality and use the deficit contraction. With
$L=1+\lfloor\log_2 n\rfloor$, we can arrange $E(3L+2)\le D$ and
$(1+1/E)^D>2n^3$. This excludes even one unit of excess. A strict score
increase from $(s,l)$ therefore forces a lexicographic improvement
within $D+1$ steps. Apply this at each current first count, truncating
the second count at $K+1$.

[Growth.lean](Growth.lean) gives the common bound in both cases.
[Rendezvous.lean](Rendezvous.lean) applies it to fibers and treats
the single-cycle case by ordinary extension.

### Compression and summation

For a set of $r\ge3$ states, apply the distinguished letter $n$ times.
Unless it already compresses the set, some cycle $X$ now contains
$t\ge r/2$ of the points. Take $s=\lfloor a/t\rfloor$ and
$K=1+\lfloor 2n/r\rfloor$. A fiber containing more than $s$ points
of $X$ receives more than one of those $t$ points on average over
rotations. One rotation gives a collision.

For $2K>D$ use the ordinary pair bound.
[Compression.lean](Compression.lean) yields a compressing word of
length $u$ from every set of size $r\ge2$ satisfying both

$$
u\le n^2,\qquad r^2 u\le514 n^3 D .
$$

Set $R=1+\lfloor\sqrt{nD}\rfloor$. The potential
$1030n^2 Rr/(r+R)$ drops by at least $u$ when the rank decreases.
Indeed $(r+R)^2u\le 2(r^2+R^2)u\le1030 n^2 R^2$.
[Reset.lean](Reset.lean) sums this estimate and allows another $n^2$
letters to enter the sink component. Finally $D=10(1+\lfloor\sqrt{nL}\rfloor)$
and $E=1+\lfloor4n/D\rfloor$ suffice.
