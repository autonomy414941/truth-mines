# The square-root test XCI. Strict positivity of every two-face product

Use the setting and notation of XC. For Wilson stationary SU(2) on the full unit lattice with \(S\le 12\pi^2/11\) one has
\[
             D_e<1.02,\qquad C_p<3.94,\qquad s_p<.28.
\]
In particular, **any two oriented squares**, transported to a common base by arbitrary paths, satisfy
\[
 \Re(PQ) > 23/625,\qquad
      \tfrac12\operatorname{Tr}_{\mathbb R^3}(I-\operatorname{Ad}P)< 602/625 .
\]
In the second formula P is a single square. Indeed \(1-s>18/25>1/\sqrt 2\), so a single principal angle is below \(\pi/4\), and both inequalities follow from \(2(18/25)^2-1=23/625\). Thus every single adjoint plaquette has strictly positive symmetric part. Distinctness and commutativity are unnecessary.

## 1. Certificate

Write \(s_p=1-\Re P_p\), with half trace in the defining representation. Take D to be the sum over the six squares incident to a link and C to be the sum of the four D's along a square. For a nonflat field the maximum of each is attained by summability. Use XC and the systems of LXXXVII. The four-shell and five-shell link tests use the same signed incidence, weighted paths, local masks and comparison equations with their exterior sets generated afresh. The square test uses the three-vector lift of LXXXI.

| mark | shells | hypotheses | objective | integer lower bound divided by \(10^{16}\) |
|---|---:|---|---|---:|
| arbitrary square |4| \(s\le.30,\ D\le1.17\) | \(-C_p\) | −39318825331517181 |
| maximal link |4| \(s\le.30,\ C\le4.11,\ 1.12\le D_e\le1.17\) | patch action | 107875415472705429 |
| maximal link |5| \(s\le.30,\ C\le3.94,\ 1.02\le D_e\le1.12\) | patch action | 107837427126223316 |
| maximal square |6| \(D\le1.12,\ C\le3.94,\ .28\le s_p\le.30\) | patch action | 108181717995207092 |

The first row uses the global action ceiling \(10.76685\). The second row contradicts that ceiling and implies \(D<1.12\). Together these rows permit either of the last two tests, independently. Both again exceed the ceiling. Hence \( |1-P_p|<\sqrt{.56}<3/4\). Combining with LXIX, a nonflat field would need
\[
                .086<\max_p |1-P_p|<\sqrt{.56}.
\]
The local inequalities do not close this interval or give a finite-volume step.

## 2. Replay

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `AcuteProducts.md` run

    python3 -E -B -O -W error rowsix.py

Append tail for just the four rows. The corresponding certificate names in order are star394, star112, star102 and chord28 with extension .xz. Each displayed lower bound comes from integer Gram factors and the signed residual evaluated on every variable interval. Only the search uses floating point.
