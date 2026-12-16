# Odd cycles of cliques and Hedetniemi's conjecture

Status: open

## Target

Tardif's question in Zhu, [Question 6.5](https://arxiv.org/abs/2502.16078).
For each d ≥ 2, can J = C_{2d+1}[K_m] have both χ(J) > n and χ(K_n^J) > n?

## Central gap

Write n = 2m+k. Only 0 < dk < m is at issue, by the clique bound and χ(J)=2m+⌈m/d⌉.
A vertex of K_n^J assigns a word of length m to each row of the cycle.
Two vertices are adjacent exactly if equal entries across them never occur at adjacent positions in J.

## Ruled out

- By argument, two adjacent assignments with every row injective must have an overlap between the first two rows of either assignment. The other assignment's intermediate row avoids both sets two steps apart, so a two-step move loses at most k entries. The d moves from the first to the second row lose at most dk < m.

## Next

Analyze assignments with noninjective rows and how they constrain the choice of a color at a fixed row.

## Branch / PR

None.
