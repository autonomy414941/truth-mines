# Optimal unlabeled compression after joining with a full cube

Pálvölgyi and Tardos ask in the [last question on page 8](https://arxiv.org/pdf/1811.12471#page=8)
of [*Unlabeled Compression Schemes Exceeding the VC-dimension*](https://doi.org/10.1016/j.dam.2019.09.022)
whether for every binary class $F$ some $k$ satisfies
$\mathrm{UCS}(F * P(k)) = \mathrm{VC}(F)+k$. Here $P(k)$ contains all
binary functions on $k$ new sites, and the join allows the two functions
to be chosen independently.

**Yes.** For a nonempty class on $m$ sites, every $k \ge 5m$ works.
The empty class admits $k=0$ under the convention that its VC dimension is zero.

In [Solution.lean](Solution.lean), `TruthMines.Results.CubeJoin.ucs_cubeJoin` gives the
uniform bound and `exists_cube_exact` the existential form.
[Statement.lean](Statement.lean) and [Compression.lean](Compression.lean) model Definitions 5 and 8 of the
paper. A row is its set of ones. The encoder receives the sample domain
and the positives in it. The decoder receives just an unordered subset
of the sample domain and must agree on every observed site. Its output
may be outside the class.

## Construction

Write $d=\mathrm{VC}(F)$. Let $P$ and $W$ be the observed positives on
the original and new sites, respectively. Let $E$ be the complement of
$W$ among the new sites, including unobserved sites.

[Matching.lean](Matching.lean) assigns each pair $(P,E)$ with $|E|<m$ a
distinct superset $D$ of $E$ with $|D|=|E|+m$. Every pair has at least
$\binom{4m}{m}$ choices. Every candidate $D$ has at most
$2^m\binom{2m}{m}$ incident pairs, since one can specify $P$ and the
$m$ newly omitted sites. The first number dominates the second by
comparing the factors $(3m+i)/(m+i)\ge 2$ for $1\le i\le m$.
Double counting gives Hall's condition.

[Messages.lean](Messages.lean) defines the decoder. A message consists of
original sites $T$ and new sites $D^c$. Set the default prediction $g_D$
on the original sites to zero, with the following exception. When $D$
codes a pair $(R,E')$ with $|R|>d$, choose a trace $B\subseteq R$ absent
from $F$ on $R$ and put $g_D=R\setminus B$. In this case reserve the
message $(R,D^c)$ to predict $(R,(E')^c)$. All other messages predict
$(g_D\triangle T,D^c)$.

* Ordinarily send $W$ and the original observed sites of disagreement
  with $g_E$. This cannot hit a reserved message. Sending precisely $R$
  as the disagreements would mean that all of $R$ was observed and its
  positive trace was $B$, a contradiction. When $|E|\ge m$ the cost is
  at most $m+k-|E|\le k$. When $|E|<m$ the default is zero, so the cost
  is at most $d+k$ if $|P|\le d$.
* When $|E|<m$ and $|P|>d$, use the reserved message $(P,D^c)$ for the
  pair $(P,E)$. All its sites are observed because $D^c\subseteq W$.
  It costs at most $m+k-|D|\le k$ and predicts exactly $(P,W)$.

For the reverse inequality the join shatters the union of a shattered
$d$-set with the new sites. The $2^{d+k}$ labelings on that set require
distinct messages, so some message uses the whole set.
