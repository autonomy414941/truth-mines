# The square-root test LXXXVII. The six-shell bound on a maximal square

Assume Wilson stationarity at every link on the full \(\mathbb Z^4\), SU(2), half trace, \(s_p=1-\Re P_p,\ S=\sum_p s_p\le12\pi^2/11\). Write \(D_e=\sum_{p\supset e}s_p\) and \(C_p=\sum_{e\in\partial p}D_e\), counting p itself four times in \(C_p\). Then
\[
      \boxed{\qquad D_e<1.34,\qquad C_p<4.75,\qquad s_p<.35.\qquad}           \tag{1}
\]
In particular \(\Re P_p>13/20,\ |1-P_p|<\sqrt{.7},\ |\Im P_p|<\sqrt{231}/20\). This replaces the respective 1.50, 5.24 and .40 bounds of LXXIX and LXXXI. It uses both conclusions without a converse assumption.

## 1. Order of the certificates

All witnesses use the integer sum of squares and independent residual intervals of LXX. The objectives, signs and prior bounds differ.

* If some \(D_e\ge1.34\), mark a **maximizer**. It exists since \(\sum D_e=4S\). Apply LXXIX's central link comparison on \([1.34,1.50]\) with \(s_p\le.40\) and \(C_p\le5.24\). Use four link-centered shells, diagonal and six-step depth three, weighted cells through two, mixed central columns and the scalar and straight-edge comparisons of LXXVIII. In particular require all the compared link totals to be at most the marked total. The resulting lower bound on S is
\[
                6751583470808947/625000000000000 > 10.76685 .
\]
* At an **arbitrary** marked square use four shells, \(s_p\le.40,\ D_e\le1.50\), the same two depths three and weighted depth two, no cap on C in the new objective. This is the LXXIX face comparison, including the bound on the total action within the patch. The objective is the negative sum of the four link totals, with no extra multiple of the central face. Negating the lower bound gives
\[
               C_p\le 23746723438119291/5000000000000000 < 4.75 .
\]
These first two computations can be made independently.

Now suppose some \(s_p\ge.35\). Take a **maximal** face, using \(\sum s_p<\infty\), in the interval \([.35,.40]\). Apply LXXXI with six shells, \(D_e\le1.34\) and the central mask \(4.75-C_p\) with both upper and lower scalar multipliers and comparisons at its four links. Use the same oriented three-vector moments, their eight stationarity rows, the 32 short and 504 longer reduced products, lifted quaternion matrix and the remaining depths exactly as in LXXXI. The three-vector comparison is at the central corners. Increasing the shell count enlarges the exterior comparison. It does not introduce three-vector estimates at every exterior corner. The system has 21,007 nonconstant columns, 2,643 equalities, 34,875 scalar inequalities and 11,231 positive matrices. The bound is
\[
            S\ \ge\ \frac{54165709100779273}{5000000000000000}
                    >10.83314>10.76685 .
\]
This proves (1). The sine estimate uses \(s_p(2-s_p)\) on the northern branch. The interval left by the .086 chord exclusion of LXIX is now \((.086,\sqrt{.7})\).

## 2. Reproduction

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `SixShells.md` run

    python3 -E -B -O -W error firstsix.py

Use the argument `tail` to start from LXXXI. The required files for this part are star134.xz, star475.xz and chord35.xz. The checker changes interpreters at the change of symmetry. It does not use solver status or a rounded estimate of the optimum.
