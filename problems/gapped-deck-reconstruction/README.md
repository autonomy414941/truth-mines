# Recovering words from the gapped deck

Status: open

## External question

[Golm, Nahvi, Gabrys and Milenkovic](https://arxiv.org/abs/2201.12671), Sections I–II, ask about collisions of binary words under the deck of all subsequences up to length k with no adjacent positions. Their constructions give upper bounds on collision lengths. Seek a quadratic lower bound for nondegenerate collisions. Length two is exceptional since 01 and 10 cannot be told apart by any such deck.

## Strategy

Argument to test. Counting a specified coordinate with j predecessors and t successors gives truncated binomial weights. The cases with up to two predecessors or successors force the endpoint differences to vanish by integrality. Combining counts with one successor and many predecessors should then recover all ordinary positional moments up to degree k−1. Use a fourth power of a Chebyshev polynomial of the second kind to isolate the first differing position at degree O(√n).
