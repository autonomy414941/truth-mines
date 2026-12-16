# Exact maximum binary non-overlapping codes beyond length 35

Status: open

## Target

Determine S_n(2) beyond length 35 and push the exact binary non-overlapping code frontier. Each proper nonempty prefix of a word is forbidden as a suffix of every word, including itself. Stanovnik, Moškon and Mraz (arXiv:2307.12593) tabulated the exact values through 29. MathLab reports exact values through 34 (Zenodo 24841553 and Govindest/nonoverlap-30 release v1.3.0). Leaps in Bounds reports an exhaustive traversal establishing 201,599,427 at 35 in its research notes.

## Central gap

The nested partition profile reduction is exact. The convolutions of early left and right counts still have far too many possible integer profiles for a naive enumeration through half the word length. Blackburn (arXiv:2611.21913v3) settles the asymptotic leading constant, leaving these finite maxima open.

## Ruled out

- Computation: a new record at lengths 30–35 would duplicate recent public computations. Checked the MathLab archive metadata, latest release and the Leaps in Bounds non-overlapping code research note against the older frontier on main.

## Next

The Leaps in Bounds one-sided weight tests are valid but expensive. For lower bounds A,B on the two count series and residual P=AB-A-B+2z, the unknown tails satisfy U+V=P+AV+BU+UV. Split the charge for UV in proportions a:b between U and V. Choosing W to dominate 1+BW+a P W²/(a+b) and 1+AW+b P W²/(a+b) coefficientwise implies U+V ≤ P W by induction. Lean checks the bound, the split rule at arbitrary degrees, and the reduction to binary codes. At length 36 the adaptive fractional search checked 26,043 nodes versus about 17 million for one-sided bounds (computation).

The stronger bound retains the same-side quadratic products discarded in fractional charging. A rank-one minorant for W on degrees n-i-j converts these into a scalar inequality in weighted masses. Lean checks the quadratic bound as well. A separate exact verifier just replayed a single tree of 21,027,662 nodes for lengths 36 through 51. The sparse profiles attain all 16 upper bounds. Finish the full checks for Ready review.

## Branch / PR

binary-nonoverlap-frontier, in progress.
