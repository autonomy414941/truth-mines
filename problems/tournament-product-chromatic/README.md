# Chromatic number of products of tournaments

Status: open

## Target

Determine the least asymptotic ratio of the chromatic number
of the directed product of two n-vertex tournaments to n.
[Tardif, 2004](https://narchives.dimacs.rutgers.edu/archive/Volumes/Vol63.html)
established existence and the interval [1/2,2/3]. See
[Zhu, Question 6.6](https://arxiv.org/abs/2502.16078).

## Central gap

Colors partition an n by n array. If two cells in a color
differ in both row and column, the two tournaments have to order
their rows and columns oppositely. The bipartite incidence graph
of each color is a forest. Near the lower bound, most of the
colors must cover almost all rows and columns with few components.

## Ruled out

None yet.

## Next

I found a construction targeting the first strict improvement from
2/3 to 2−√2. Use a binary sequence to switch the order of integers
in each tournament. One sequence has short runs of lengths p,q with
q/p just below √2−1. The other has alternating long runs of length
L. This is inspired by the span argument of [Bukh, Guruswami and
Håstad](https://arxiv.org/abs/1507.01719) for deletion codes.
Lift each cell to a pair of positions with matching bits by shifting
the second by n if necessary. Adjacent pairs can be lifted in the
same order with both separations less than n. Design an increasing
integer function with gain at least 3p+q between such lifts and a
matching period increment. Use quotient and remainder for colors.
Formalize the argument, including the wraparound, in Lean.

## Branch / PR

None.
