# A quotient can have arbitrarily larger Stanley depth than its ideal

For each integer $k\ge 0$ there is a nonzero proper squarefree monomial
ideal $I$ in a polynomial ring $S$ over any field such that

$$
\operatorname{sdepth}(I)+k < \operatorname{sdepth}(S/I).
$$

Already $k=0$ disproves Herzog's Conjecture 64 and the strict version of
Popescu and Qureshi. See the [introduction of Keller and Young](https://arxiv.org/pdf/1702.00781#page=1)
for both statements. The previous [ideal obstruction](../StanleyIdeal/README.md)
compares the Stanley depth of $I$ with its ordinary depth. Here the
lower bound needs an actual Stanley decomposition of $S/I$.

## What Lean checks

[herzog_counterexample](Counterexample.lean) gives a finite variable set $W$,
a nonempty upward family $D\subseteq 2^W$ excluding $\varnothing$, and
a threshold $r\le |W|$. Set $I=(x^s:s\in D)$, with $x^s=\prod_{i\in s}x_i$.
A monomial belongs to $I$ precisely when its support is in $D$.
The remaining monomials give a basis of $S/I$.

The proof uses the exponent description of the fine multigrading.
Every nonzero homogeneous vector is a scalar times a basis monomial.
A Stanley space $x^a K[Z]$ consists of linear combinations of the monomials
with exponents $b\ge a$ equal to $a$ outside $Z$. Freeness requires all
of them to survive, and then follows from their linear independence.
A direct sum giving the whole module is therefore exactly a finite
partition of its exponent vectors into such spaces.
[Decomposes](../StanleyIdeal/Spaces.lean) expresses both containment
and unique coverage for **all natural exponents**. This dictionary is
the external identification with polynomial rings.

Lean proves existence of a decomposition of $D$, finds a space with
$|Z|+k<r$ in **every** such decomposition, and gives a decomposition of
$D^c$ with $|Z|\ge r$ throughout. For the upper bound we
[restrict to squarefree exponents](../StanleyIdeal/Squarefree.lean),
where a space either vanishes or gives an interval with top containing
$Z$. For the lower bound we [lift each interval](../StanleyIdeal/Spaces.lean)
$[a,b]$ to $x^a K[b]$. Compare the
[Herzog–Vladoiu–Zheng characteristic poset method](https://arxiv.org/pdf/0712.2308#page=11).

## Two simplices and their copies

Let $n=2k+5$ and let $V=X\sqcup Y$ with $|X|=n$ and $|Y|=3^n$.
Put $K=2^X\cup 2^Y$. Replace each site by a block of variables,
write $W$ for all variables, and put $c=|W|-|V|$.
For $u\subseteq W$, let $F(u)$ consist of sites whose blocks are full
in $u$. Our ambient complex is $B=\{u:F(u)\in K\}$.

Use the [word construction](../StanleyIdeal/Words.lean). A word $w$
specifies one letter for each nonface of $K$, using one more letter
than there are nonfaces. Index the variables in each block by all
words and one spare symbol. At $v$ designate the variable indexed by
the word retaining $w_S$ for nonfaces $S\ni v$ and using a fixed
default elsewhere. Let $C_w$ contain all variables except those
designated. For $s\subseteq V$ let $\ell_w(s)$ add to $C_w$ the
designated variables for $s$.

Above $C_w$, the map $F$ has inverse $\ell_w$, which increases sizes
by $c$. The filters above distinct $C_w$ are disjoint inside $B$.
Indeed a differing letter at $S$ forces the union of the two sets to
fill every block in $S$. Define the [ideal supports](Ideal.lean) by

$$
D=(2^W\setminus B)\ \cup\
\bigcup_w\{\ell_w(s):\varnothing\ne s\subseteq X\}.
$$

## The ideal has a small interval

Take any interval partition of $D$. Suppose that for each word we can
choose an interval starting inside its copy in $B$ and ending outside
$B$. Its top is $\ell_w(S_w)$ for some nonface $S_w$. These tops
determine the words by disjointness of intervals and of copies in $B$.
Yet the top forgets the letter at $S_w$, since every block affected by
that letter is full. Overwrite this letter by an extra input letter
and record the position $S_w$. The result recovers the top, then the
original word, and also the input letter. This would inject words
times letters into words times nonfaces, an impossibility.

Thus [some copy](../StanleyIdeal/Trapped.lean) has no such interval.
Every interval meeting that copy in $D$ starts in it by downward closure
of $B$ and uniqueness of the copy, so it ends there too.
[Restriction](../StanleyIdeal/Restriction.lean) gives an interval partition
of the nonempty subsets of $X$. Every singleton starts an interval.
Each pair occurs in at most one such interval, so their top sizes sum
to at most $n+\binom n2$. Hence [some top](Singletons.lean) has size
at most $k+3$, giving an original top of size at most $c+k+3$.

## The quotient has a partition with large tops

First partition $K$ by taking $[\varnothing,X]$ together with a partition
of the nonempty subsets of $Y$ with top sizes at least $n$.
[Positive](Positive.lean) splits $Y$ into three equal blocks cyclically.
When one or two blocks are occupied there is a unique cyclic ordering
with the first occupied, the second unrestricted and the third empty.
Recurse on the first. When all are occupied, fix the last two and recurse
on the first. Each step gains at least one top element.

[Lift](Blowup.lean) each interval $[a,b]$ by $F$. Start with all supports
containing the blocks for $a$, then exclude the filter of each block
outside $b$. [Removing a filter](Removal.lean) from an interval costs at
most one top element by splitting according to the first required element
missed. This gives top sizes at least $|W|-|V\setminus b|=c+|b|$.

Finally remove all filters above the $C_w$. At most one can affect
any lifted interval, since its top lies in $B$. We lose at most one
more element. [Restore](Quotient.lean) the interval $[C_w,\ell_w(Y)]$
for each word. These disjoint intervals have top size $c+|Y|$ and
complete the partition of $D^c$. The resulting threshold is
$r=c+n-1=c+2k+4$, as required.
