# Effective closedness and maximal almost disjointness

Status: closed

**Target.** Answer [Nies, Problem 2.3](https://arxiv.org/pdf/2608.26628#page=4).
Does a binary effectively closed class have as its computable
members an infinite maximal almost disjoint family among the
recursive subsets of the natural numbers?

**Independent preliminary argument only.** Partition the naturals into private columns.
Index e gets a complementary pair covering column e and also tries
to hit the recursive set computed by program e. Each total program
chooses the first hit in each column. Retain the hit for the least
total index choosing it, ignoring columns ≤ the index. This meets
every infinite computable set in infinitely many points, either in
one covered column or by pigeonholing the least indices.

To present the family by an effective tree, use finite tags guessing
the totality pattern through e, including first undefined inputs.
Validate the guesses by a uniform sequence of tests, each requiring
eventual success. Each test has a row in column e, coding diagonal
avoidance up to its first success time. Failure forces a nonrecursive
row. For valid tags both complementary sets are computable. Force
tagless limits to avoid the diagonal as well. Tags change only
finitely many bits of any one member.

**Settled externally.** Prior-art search located
[Zirun Nie, v3.1](https://github.com/GhoulRabbit/computable-mad-tree/tree/v3.1).
I inspected the Lean statements and concluding code of
[TreeMAD.McDonaldNies and strong_tree](https://github.com/GhoulRabbit/computable-mad-tree/blob/v3.1/lean/MadTree.lean).
They explicitly include computability of the tree, infinite trace
of infinite sets, finite pairwise intersections and infinite meeting
against every infinite computable set, even every infinite c.e. set
in the stronger result. This already covers the precise external
target. Statement and argument comparison only, no local compilation
of the external project. No independent submission warranted.
