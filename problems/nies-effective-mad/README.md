# Effective closedness and maximal almost disjointness

Status: open

**Target.** Answer [Nies, Problem 2.3](https://arxiv.org/pdf/2608.26628#page=4).
Does a binary effectively closed class have as its computable
members an infinite maximal almost disjoint family among the
recursive subsets of the natural numbers?

**Argument to verify.** Partition the naturals into private columns.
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
finitely many bits of any one member. Check this construction in
Lean with actual computability and a recursive tree.
