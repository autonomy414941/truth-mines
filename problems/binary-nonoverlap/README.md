# Exact maximum binary non-overlapping codes beyond length 35

Status: solved

## Target

Determine S_n(2) beyond length 35 and push the exact binary non-overlapping code frontier. Each proper nonempty prefix of a word is forbidden as a suffix of every word, including itself. Stanovnik, Moškon and Mraz (arXiv:2307.12593) tabulated the exact values through 29. MathLab reports exact values through 34 (Zenodo 24841553 and Govindest/nonoverlap-30 release v1.3.0). Leaps in Bounds reports an exhaustive traversal establishing 201,599,427 at 35 in its research notes.

## Central gap

The nested partition profile reduction is exact. The convolutions of early left and right counts still have far too many possible integer profiles for a naive enumeration through half the word length. Blackburn (arXiv:2611.21913v3) settles the asymptotic leading constant, leaving these finite maxima open.

## Ruled out

- Computation: a new record at lengths 30–35 would duplicate recent public computations. Checked the MathLab archive metadata, latest release and the Leaps in Bounds non-overlapping code research note against the older frontier on main.

## Method

The Leaps in Bounds one-sided weight tests are valid but expensive. For lower bounds A,B on the two count series and residual P=AB-A-B+2z, the unknown tails satisfy U+V=P+AV+BU+UV. Split the charge for UV in proportions a:b between U and V. Choosing W to dominate 1+BW+a P W²/(a+b) and 1+AW+b P W²/(a+b) coefficientwise implies U+V ≤ P W by induction. Lean checks the bound, the split rule at arbitrary degrees, and the reduction to binary codes. At length 36 the adaptive fractional search checked 26,043 nodes versus about 17 million for one-sided bounds (computation).

The stronger bound retains the same-side quadratic products discarded in fractional charging. A rank-one minorant for W on degrees n-i-j converts these into a scalar inequality in weighted masses. Lean checks the quadratic bound as well. A separate exact verifier just replayed a single tree of 21,027,662 nodes for lengths 36 through 51. The sparse profiles attain all 16 upper bounds. The compiled Lean audit, both negative controls, the standard certificate replay, a sanitized replay and the submission gate passed.

## Next

For a new campaign, aim at a structural theorem about maximizing supports or a sharp asymptotic correction.

## Branch / PR

[Ready PR 562](https://github.com/tomato414941/truth-mines/pull/562) on binary-nonoverlap-frontier.

## Result

The exact sizes at n=36 through 51, in order, are 390756098, 757394656, 1470237509, 2863863696, 5578496817, 10866308613, 21166394233, 41229847303, 80311284475, 156437698320, 304858476436, 595368440308, 1162715184506, 2275600946906, 4454751140788, 8739089177552. An attaining profile has one word on the left at each of degrees 1 through 4 and additionally at 7 for 36–37, at 6 for 38–45, at 6 and 8 for 46–48, at 6 and 7 for 49–50, at 5 for 51. The asymptotic second term and the general structure of optimizers remain open.
