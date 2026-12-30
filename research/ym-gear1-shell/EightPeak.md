# The square-root test XCVI. Eight shells force the plaquette cosine above .77

Let a full unit-lattice SU(2) field be Wilson stationary and put \(s_p=1-\Re P_p\) using half trace, \(D_e=\sum_{p\ni e}s_p\), \(C_p=\sum_{e\subset p}D_e\). Then
\[
       \sum_p s_p\le 12\pi^2/11
       \quad\Longrightarrow\quad
       s_p<.23,\qquad D_e<.85 .
\]
These are estimates using neighboring stationary equations. An isolated cube with prescribed data is outside the hypotheses.

## Two certificates in order

Use the exact cone construction of XCIII with the updated inputs of XCV. In particular \(s<.25,\ D<.90,\ C<3.18\). A positive supremum of either field is attained, by summability. Mark its maximizer in the corresponding test. Each patch action is bounded by the total, which is less than \(10.76685\).

| mark | shells | interval at maximum | additional upper inputs | exact patch lower times \(10^{16}\) |
|---|---:|---|---|---:|
| plaquette | 8 | [.23,.25] | \(D\le.90,\ C\le3.18\) | 108710415025913343 |
| link | 7 | [.85,.90] | \(s\le.23,\ C\le3.18\) | 108903536222690194 |

The first row uses the three-face lifts and eight layers of the plaquette-centered construction. As in XCIII it is the maximum squared-chord defect which is localized. The coordinate cache only interns equal cell tuples. The second row uses the maximal-link construction with independent link symmetry and the bound proved by the first row. Both integer lower bounds exceed the budget. Neither inference uses an optimizer status or an artificial zero boundary condition.

## Implication for the stationary test

For each stationary link, parallel-transport the six incident faces to the same end, reversing as necessary. Their sum is the real scalar \(6-D_e>5.15\). Thus left multiplication of that link by a unit quaternion \(g\) costs exactly \((6-D_e)(1-\Re g)\) in action. The plaquette sine obeys \(|\Im P|^2=(2-s)s>1.77s\) when \(s>0\).

Keep the independent lower bound of XCV on the original four-cube statistic, \(\mathfrak D_\eta>.10550(2cR)\) for a putative nonflat solution. The present checks restrict the fields for which one needs the opposite bound. They do not establish this opposite inequality or exclude small nonflat stationary fields.

## Verification

On `fork/ym-gear1-shell-7d21` with `EightPeak.md` in `research/ym-gear1-shell`, run

    python3 -E -B -O -W error eightpeak.py tail

Omit tail for the prior chain. Each marker runs in a fresh process. The files eight23.xz and link085.xz contain the integer witnesses. The two printed fractions are lower bounds by the same linear and positive semidefinite dual checks as XCIII.
