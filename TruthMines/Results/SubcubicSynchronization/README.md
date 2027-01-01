# A subcubic reset bound for every transitive permutation group

For every integer $m>0$ there is $N_m$ such that, for every synchronizing
complete deterministic automaton $A$ on $n\ge N_m$ states whose
permutation letters generate a transitive group,

$$m\,\mathrm{rt}(A)\le n^3.$$

In particular the worst reset threshold in this class is $o(n^3)$.
There is **no restriction on the other letters** or on the group diameter,
cycle structure, primitivity or alphabet size.

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) state and prove this quantified statement as
`TruthMines.Results.SubcubicSynchronization.transitive_subcubic` (proved in [Transitive.lean](Transitive.lean)). The cutoff is
`onset (2*m)` from [Charge.lean](Charge.lean), an explicit and very large
integer. The automaton model is the one in
[AutomataAndCorank](../CernyCubicResetBound/AutomataAndCorank.lean).
`Transitive` in [PermutationWords.Basic](../../Core/Automata/PermutationWords/Basic.lean) is strong
connectivity using just the injective letters. On a finite state set
these are precisely the permutations, and positive words in them
realize their group. Equivalently some subset of the letters generates
a transitive permutation group.

## External problem and comparison

[Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184)
ask for Černý's $(n-1)^2$ bound under this hypothesis. The result here
breaks the cubic barrier for the full transitive class. It leaves the
quadratic conjecture and the general subcubic problem open.

* The Rystsov and Araújo–Cameron–Steinberg estimates recalled in
  [Zhu, Theorems 1.2–1.3](https://arxiv.org/abs/2407.08135)
  involve a directed group diameter, which can already be quadratic
  for adjacent transpositions on a path. Zhu's Theorem 2.7 uses the
  stabilization length of a cone. The present bound is uniform without
  any estimate on those parameters.
* [Zhu, FSTTCS 2024, Theorem 4](https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34)
  gives a quadratic bound when every letter has defect at most one,
  class D6 in [Volkov](https://arxiv.org/abs/2508.15655). A
  [later online improvement](https://mathematics.distributed.systems/problems/open-cerny-synchronizing-automata.html)
  likewise assumes defect at most one. The defect is the number of
  states missing from the image of the whole set.
* [The earlier placement argument](../TransitiveReset/README.md)
  gives a subcubic estimate for subpolynomial defect. Its construction
  of a large fiber uses a bound on the number of missing states per
  singular letter. Here we work with a **small** fiber and real masses.
  A short permutation word approximates an additive cost averaged over
  the group. This resolves the cardinality of a set whose mass is nearly
  constant, without having to reach a specified group element or build
  a large fiber.

## Proof

Write $Q$ for the state set. We use $Su$ for an image and $Fu^{-1}$
for a full preimage, even for singular inputs. A mass $p$ on $Q$ is
pushed forward as $(pu)(F)=p(Fu^{-1})$.

### What would force a cubic lower bound?

Fix $k>0$. Say that $S$ is slow if every word satisfies

$$n^2 (|S|-|Su|)\le k|u|.$$

We rule this out for $|S|\ge n/k$ at large $n$. Then while the rank
is at least $n/k$ we can pay less than $n^2/k$ per state lost, possibly
losing several states together. At smaller ranks we pay at most $n^2$
per lost state by ordinary pair merging. Thus $k\,\mathrm{rt}(A)\le
2n^3$. Take $k=2m$. In Lean the potential
$(|S|+\min(k|S|,n))n^2$ pays $k$ times the word length.

### A nearly constant mass on a small fiber

[Balanced.lean](../../Core/Automata/MassBalance/Balanced.lean) and its prerequisites develop the
variational estimate from [the general research draft](https://github.com/tomato414941/truth-mines/pull/481).
This part needs no permutation group. If $S$ is slow and $n\le k|S|$,
put $V=40000(1+1000k)^3 k^3$. For $50k\le n$ and $4V(L+1)\le n^2$
we obtain a nonnegative vector $p$ and a fiber $F$ of some word with

$$
|F|\le 10k,\qquad \tfrac12<z=p(F)\le 1000k+\tfrac12,\qquad
n^2\big(p(Fu^{-1})-z\big)^2\le V(|u|+1)\quad (|u|\le L).
$$

The main issue is uniformity in $u$ after the fiber has been chosen.

1. With $c=1200k^2/n^2$ and $\phi(x)=x/(1+x)$, approximately maximize
   over nonnegative $p$ the infimum over $w$ of
   $100\sum_j\phi((pw)_j)+c|w|-\sum_i p_i$. The empty word bounds the
   total mass. A competitor $q$ yields a response $w$ whose value for
   $q$ can be compared with the value at $p$ for every $uw$.
2. Before choosing $w$, use [Design](../../Core/LinearAlgebra/OptimalDesign.lean) and [Mass](../../Core/Automata/MassBalance/Mass.lean)
   to sample prefix words of length at most $L$ with expected length
   at most one and at least half the probability on the empty word.
   For every $v$ within the horizon and every fiber indicator $h$,
   the squared pairing of $pv-p$ with $h$ is at most
   $2n(|v|+1)$ times a small regularization plus twice the corresponding
   sampled second moment, with both terms inside the multiplier.
   This follows by maximizing a regularized determinant on the finite
   set of distinct word actions, with prices $|v|+1$.
3. Choose $q$ to be the mean sampled mass plus $2c$ spread uniformly on
   $S$. By [Potential](../../Core/Automata/MassBalance/Potential.lean), $c|w|\le200n+4c$, and the sum of
   the utility gain from the perturbation and the Jensen gaps from the
   mixture is at most $c/20$. Slowness retains at least $3|S|/4$ states
   in $Sw$. Small loads would make the perturbation too profitable.
   Counting also by total mass and fiber sizes, [Fibers](../../Core/Automata/MassBalance/Fibers.lean)
   leaves at least $|S|/4$ outputs with fiber size at most $10k$, mean
   load between $1$ and $1000k$, and Jensen gap at most $c/(3|S|)$.
4. The tangent gap at mean $y$ for a sample load $x$ is exactly
   $(x-y)^2/((1+x)(1+y)^2)$. In [Variation](../../Core/Automata/MassBalance/Variation.lean) the
   second-moment test bounds the largest deviation by the square root
   of a multiple of the second moment. Substitution in the tangent
   gap bound controls the factor $1+x$ and yields the displayed
   uniform estimate, including the comparison with the empty prefix.

### Why transitivity resolves cardinality

Take $r=10k+1$, $E=(2^r)^2+r+1$, $D=4(2r+1)E$.
Choose $q=4(D^2+4)V$ and $L=n+\lfloor n^2/q\rfloor$. For $n\ge q$
the estimate above gives $|D p(Fu^{-1})-Dz|\le1$ throughout $L$.
Each atom can be steered into $F$ within $n$ letters by transitivity,
so $p_x\le z+1\le 1000k+2$. Set $g_x=\lfloor Dp_x\rfloor$.

[Weights](Weights.lean) and [Means](Means.lean) apply the
[permutation cost elimination](../../Core/Automata/PermutationWords/Placement/Iteration.lean)
to $g$ and its complement in $D(1000k+2)$. The weighted table is the
sum of the original costs of missing the complements of singletons,
with coefficients $g_x$. It has a bound depending only on $k$ because
each position has at most $r$ points. For each set $X$ of at most
$r$ points and all sufficiently large $n$, there is a permutation word
of length at most $n^2/q$ on which the sum of $g$ over the translated
set is at most $|X|\bar g+(2^r)^2$, where $\bar g$ is its uniform
one-point mean. Another such word attains at least $|X|\bar g-(2^r)^2$.
We use inverse generators, converting each move into an actual prefix
by reversing the word.

Compare $F$ with $Fu^{-1}$ for any $|u|\le n$. Every inverse translate
in the remaining budget has scaled mass within one of $Dz$. If the
sets have different sizes, let $a$ be the smaller size and keep only
$a+1$ points of the larger one for the upper mass bound. Both tests
now have size at most $r$. Rounding down costs at most $r$ in each.
[Separation](Separation.lean) gives

$$Dz-E\le a\bar g,\qquad (a+1)\bar g\le Dz+E.$$

These imply $Dz\le(2a+1)E$, impossible by $z>1/2$ and the choice of
$D$. Thus [Rigidity](Rigidity.lean) gives $|Fu^{-1}|=|F|$ for every
$|u|\le n$.

Finally [Tests](Tests.lean) applies a linear span argument as in
[Gu's short-word method](https://doi.org/10.5281/zenodo.25217464).
The differences between an indicator and its pullbacks through length
$n$ span all such differences. Exact cardinality preservation would
therefore persist for all words. A reset word contradicts it for the
nonempty proper $F$. This finishes the proof.
