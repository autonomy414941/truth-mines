# Stanovnik's conjecture for short overlaps

Let $1\le k<n$ and $q\ge2$. Forbid every overlap of length 1 through
$k$ between a prefix and a suffix of words in a length-$n$ code $C$
on $q$ letters. This includes overlaps of a word with itself.

[Stanovnik, Section 5.1, between Propositions 10 and 11](https://doi.org/10.1007/s12190-025-02441-z)
conjectures an upper bound generalizing the classical case $k=n-1$.
[Main](Main.lean) proves it, with the denominator cleared.

$$
|C|(k+1)^{k+1}\le q^n k^k.
$$

## Counting the admissible words

At each length $i=1,\ldots,k$, split the words with no earlier
excluded end into $L_i$ and $R_i$. Put a word on the left if it is
a prefix of some member of $C$. Every word of $C$ avoids right
prefixes and left suffixes by construction and the overlap condition.
See [System](System.lean).

A word has at most one excluded prefix and one excluded suffix.
If they share positions, their shared part is a nonempty suffix of
an $R_i$ and a prefix of an $L_j$. It must have survived until its
own length, at which either classification gives a contradiction.
[Events](Events.lean) checks this including containment of one end
in the other. Thus the intersections in [Counting](Counting.lean)
contribute $r_i l_j q^{n-i-j}$ if $i+j\le n$, and zero otherwise.

No length-$k$ word survives. Subtract the corresponding
inclusion–exclusion formula multiplied by $q^{n-k}$ from the
length-$n$ formula. The exact count of survivors is

$$
\sum_{1\le i,j\le k,\ k<i+j\le n} l_i r_j q^{n-i-j}.
$$

Applying the formula at each earlier cutoff gives
$l_m+r_m=\sum_{i=1}^{m-1}l_i r_{m-i}$ for $2\le m\le k$.
See [Layers](Layers.lean) and [Profile](Profile.lean).

## Optimizing the bound

Use the positive scale $t$ at which one of the two truncated
polynomials $L(t),R(t)$ first reaches one. The recurrence implies
that $(1-L(t))(1-R(t))$ consists of $1-qt$ and the products of
degree above $k$. Thus these products sum to $qt-1$ and $x=qt\ge1$.
Every pair counted above acquires a factor $x^{i+j}\ge x^{k+1}$,
so $|C|x^{k+1}\le q^n(x-1)$. Bernoulli's inequality at
$kx/(k+1)$ gives the desired bound. See [Scale](Scale.lean).
