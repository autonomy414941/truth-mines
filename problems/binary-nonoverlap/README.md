# Exact maximum binary non-overlapping codes beyond length 29

Status: open

## Target

Determine S_n(2) beyond length 35 and push the exact binary non-overlapping code frontier. Each proper nonempty prefix of a word is forbidden as a suffix of every word, including itself. Stanovnik, Moškon and Mraz (arXiv:2307.12593) tabulated the exact values through 29. MathLab reports exact values through 34 (Zenodo 24841553 and Govindest/nonoverlap-30 release v1.3.0). Leaps in Bounds reports an exhaustive traversal establishing 201,599,427 at 35 in its research notes.

## Central gap

The nested partition profile reduction is exact. The convolutions of early left and right counts still have far too many possible integer profiles for a naive enumeration through half the word length. Blackburn (arXiv:2611.21913v2) settles the asymptotic leading constant, leaving these finite maxima open.

## Ruled out

- Computation: a new record at lengths 30–35 would duplicate recent public computations. Checked the MathLab archive metadata, latest release and the Leaps in Bounds non-overlapping code research note against the older frontier on main.

## Next

Seek a strong dual upper bound for completions of a short prefix. Test the Leaps in Bounds weighted generating function argument, then develop interval certificates that capture the tradeoff between both sides of each split.

## Branch / PR

None.
