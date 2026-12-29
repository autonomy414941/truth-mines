# Synchronization with transitive permutation letters and subpolynomial defect

Let $A$ be a synchronizing complete deterministic automaton on $n>0$
states. Assume its permutation letters generate a transitive group and
each letter has defect at most $d$. The defect of a transformation is
$n$ minus its image size. There is no diameter, primitivity, cycle
structure or alphabet size restriction.

`TruthMines.Results.TransitiveReset.transitive_reset_bound` in [Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [Reset.lean](Reset.lean))
gives the following finite estimate. For every integer $m\ge 1$,

$$
n\ge \operatorname{threshold}(2m,m),
\qquad m(d+3)^{2m}\le n
\quad\Longrightarrow\quad
m\,\operatorname{rt}(A)\le 3n^3 .
$$

The first cutoff is an explicit integer depending only on $m$, defined
in [Statement.lean](Statement.lean) (originally [Placement.lean](Placement.lean)). It is very large. **This gives
$\operatorname{rt}(A)=o(n^3)$ for $d+1=n^{o(1)}$**, including every
fixed defect bound. Indeed, fix $m$ as large as desired. Eventually
$d+3\le n^{1/(4m)}$ and $m\le\sqrt n$, so both hypotheses hold.
The Lean statement is the displayed finite estimate.

## External problem and comparison

[Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184)
ask for Černý's bound $(n-1)^2$ when a subset of the letters generates a
transitive group. This is equivalent to transitivity of all permutation
letters. We prove a subcubic bound in the defect range above. The
quadratic conjecture and the subcubic question for arbitrary defects
remain open here.

* [Zhu, FSTTCS 2024, Theorem 4](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34)
  proves $2n^2-7n+7$ when all defects are at most **one**, the class
  recorded as D6 in [Volkov's survey](https://arxiv.org/abs/2508.15655).
  A [subsequent online report](https://mathematics.distributed.systems/problems/open-cerny-synchronizing-automata.html)
  also assumes defect at most one for its transitive result. The advance
  here concerns the range beyond that hypothesis.
* The Rystsov and Araújo–Cameron–Steinberg estimates recalled in
  [Zhu, Theorems 1.2–1.3](https://arxiv.org/abs/2407.08135)
  involve the directed diameter of a transitive subgroup on chosen
  generators. Zhu's Theorem 2.7 replaces this by a cone stabilization
  length. A uniform subquadratic bound for that length in the present
  generality is unnecessary for our proof.
* For example, take all adjacent swaps on a path of $n\ge4$ points
  together with the letter sending the first two points to the third
  and fixing the rest. The swaps generate the symmetric group, so any
  pair can be sent into this collision and the automaton synchronizes.
  Each swap is necessary for transitivity and reversing the path takes
  $\binom n2$ swaps by inversion count. The singular letter has defect
  two. Every individual letter has at least $n-2$ cycles, counting fixed
  points, so the [bounded-cycle theorem](../BoundedCycleReset/README.md)
  does not supply a uniform fixed cycle bound either. This example
  separates hypotheses, with no claim about large reset thresholds.

## Proof

Write $P$ for the permutation alphabet. Transitivity supplies words
over $P$ of length at most $n-1$ taking any one point to any other.
We need two different ways of handling several points simultaneously.

### Building one large fiber

[LetterCosts.lean](LetterCosts.lean), [Neighbors.lean](Neighbors.lean) and
[Fiber.lean](Fiber.lean) count singular letters separately from total
length. For $s\ge0$, let $N_s(x)$ consist of all $y$ which can be merged
with $x$ using at most $s$ singular letters. Include $x$ itself. A
permutation word taking $z$ to $x$ gives an injection of $N_s(x)$ into
$N_s(z)$ by pulling back. Thus every row has the same size. Equality
of consecutive sizes forces the relation to be closed under taking
preimages by **every** letter, so synchronization makes the graph
complete. In particular $|N_s(x)|\ge s+1$ for $s+1\le n$.

At least one such row still has size at least $s+1$ with the additional
length bound $ns$. Otherwise there are at most $ns$ short ordered pairs.
For each pair in the unrestricted relation take a shortest merger
respecting its singular-letter budget. If its length exceeds $ns$, its
last $ns+1$ cuts give distinct short ordered pairs. A repeated pair
would permit deletion of the intervening segment. This proves the claim.

Inductively suppose a word of length at most $nt$ with at most $t$
singular letters has a fiber of size at least $r+1$, starting with
$t=1$ and the empty word for $r=0$. Take $s=dt+1$ and move the output
of this fiber by a permutation word to a point with a large short row.
At most $dt$ states are missing from the image, so some other member
of that row is present. Merging this pair strictly enlarges the fiber
and the two budgets hold with $t$ replaced by $(d+3)t$. Thus a fiber
of size at least $r+1$ is available by length $n(d+3)^r$ whenever
$(d+3)^r\le n$.

### Placing two members of a fixed set in a dense target

For positive integers $r,q$ let $F$ have size $r$ and suppose
$r|S|\ge 2n$. We show that when $n\ge\operatorname{threshold}(r,q)$
some permutation word of length at most $n^2/q$ sends at least two
members of $F$ into $S$. Only the average intersection over the full
group is immediate from transitivity. The issue is the length budget.

Use the constants $K=2^r$, $C=K^2+1$, $B=Cr$, $D=3Kq$.
If no word works, $C|Fw\setminus S|\ge C(r-1)$ throughout the
budget, while its group mean is $Cr(n-|S|)/n\le C(r-2)$.
We show that the lower bound on short words can exceed this mean
by at most $K^2$.

1. **Group the labels.** Write $\Omega_I$ for the orbit of $I\subseteq F$.
   For intersecting $I,J$, transitivity gives
   $n|\Omega_{I\cup J}|\le|\Omega_I||I||J||\Omega_J|$ by counting
   incidences at a common point. Pick a gap between cutoffs $an$ and
   $a'n$ containing no orbit size in $(an,a'n]$. We can prescribe
   $a'$ as a function of $a$ and take $K+1$ successive intervals.
   With $a'\ge (ar)^2$, the union of overlapping small sets (orbit
   size at most $an$) stays small. Thus the maximal small sets partition
   $F$. See [Orbits](../../Core/Automata/PermutationWords/Orbits.lean), [Gap](../../Core/Automata/PermutationWords/Placement/Gap.lean) and [Partition](../../Core/Automata/PermutationWords/Placement/Partition.lean).
2. **Maintain a table of costs.** Use as supports all subsets containing
   a part. Put $f_I(V)=C|V\setminus S|$ on a part $I$ at position
   $V\in\Omega_I$ and zero on larger supports. Each part is credited
   its mean $c_I=C|I|(n-|S|)/n$ and other supports get zero credit.
   Each cost is in $[0,B]$ with total mass at most $nU$ per support,
   initially $U=Ba$. Track a lower bound $b\le B$ for the sum on
   every word within a remaining time budget. See [Average](../../Core/Automata/PermutationWords/Placement/Average.lean).
3. **Smooth.** Average each cost with its translate by the same word
   of length at most $nU$ whenever the sum of squared changes over all
   supports and positions exceeds $P=4KBDU^2$. This uses up at most
   $nU$ letters of the budget and keeps the lower bound on the shorter
   ball. Each operation decreases the sum of squares by a quarter of
   that squared change. The initial sum of squares is at most $KBnU$.
   After fewer than $\lfloor n/(DU)\rfloor+1$ operations no such word
   exists. See [Costs](../../Core/Automata/PermutationWords/Placement/Costs.lean).
4. **Eliminate a smallest support $I$.** At most $nU$ positions have
   cost above $c_I+1$. They cannot fill the orbit by the mean bound for
   small supports and the orbit size for the others. From each such
   position choose a word of length at most $nU$ escaping the expensive
   set, by a shortest path. For each chosen word and each other $J$
   at most $P$ positions can rise by more than one, by smoothing.
   Record the corresponding unions of positions, at most $KnUP$ in all.
   On each remaining support strictly containing $I$, raise the cost
   to $B$ at recorded positions. These supports have large orbits, so
   the small-support means are unchanged. If a penalty applies, the
   sum already covers $b$. Otherwise append the chosen word if needed.
   The removed term now costs at most $c_I+1$ and each other rise is at
   most one, since $I\cup J$ is a remaining strict superset. This gives
   the new lower bound $b-c_I-K$ and mass allowance
   $n(U+KUPB)$. See [Exceptions](../../Core/Automata/PermutationWords/Placement/Exceptions.lean) and
   [Elimination](../../Core/Automata/PermutationWords/Placement/Elimination.lean).
5. **Account for the budgets.** Take $a'$ large enough to cover the
   multiplier $U$ after $K$ iterations, and $n$ at least $D$ times
   the largest cutoff multiplier. Each smoothing and elimination
   together cost at most $\lfloor 3n^2/D\rfloor$ letters, so the total
   fits. The empty table forces $b_{\rm initial}\le\sum c_I+K^2$,
   the desired contradiction. See [Iteration](../../Core/Automata/PermutationWords/Placement/Iteration.lean) and
   [Placement](Placement.lean).

### Resetting

Choose $r=2m$ and $q=m$. Building a fiber of size at least $2m$ costs
at most $n^2/m$. Apply placement to $2m$ of its inputs using **inverse**
permutation generators whenever $m|S|\ge n$. Reversing the word and
using the original letters now puts two members of $S$ into the fiber.
So each rank decrease costs at most $2n^2/m$ until the rank is below
$n/m$. At most $n/m$ ordinary pair mergers of cost at most $n^2$ each
finish the reset. [Reset.lean](Reset.lean) uses the single potential
$(2|S|+\min(m|S|,n))n^2$ to pay $m$ times the word length.
