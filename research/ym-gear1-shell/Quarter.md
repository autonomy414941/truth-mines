# The square-root test XCIII. Seven shells give a three-quarters cosine floor

Let the SU(2) links be Wilson stationary on the full unit lattice with
\(S=\sum_p s_p\le 12\pi^2/11,\ s_p=1-\Re P_p\), with half trace as real part. Write
\(D_e=\sum_{p\ni e}s_p,\ C_p=\sum_{e\subset p}D_e\). Then
\[
                 s_p<1/4,\qquad C_p<3.32,\qquad D_e<.90.
\]

## 1. Ordered feedback

Start with XCII, so \(s<.28,\ D<.96,\ C<3.60\). In a nonflat field each maximum is attained by summability. Use the same lifted moment inequalities and neighboring link equations as in XCI, with the actual exterior sets at each depth. The table gives exact **lower** certificates. The objective in the middle row has the indicated minus sign.

| mark | shells | input | objective | lower bound times \(10^{16}\) |
|---|---:|---|---|---:|
| maximal square |7| \(.25\le s_p\le.28,\ D\le.96,\ C\le3.60\) | patch action | 108674638849374036 |
| arbitrary square |5| \(s\le.25,\ D\le.96,\ S\le10.76685\) | \(-C_p\) | −33103208223756566 |
| maximal link |6| \(s\le.25,\ C\le3.32,\ .90\le D_e\le.96\) | patch action | 108899870908916687 |

The seven-shell system uses the three-vector lift with 35,204 scalar slots, 4,280 equalities, 58,750 scalar inequalities and 19,423 PSD blocks. The first bound exceeds \(10.76685>12\pi^2/11\), so one may use the new cap even at an arbitrary square in the middle row. This feeds both caps into the last row, which again exceeds the ceiling. The three rows are applied to the same whole-lattice field, without assuming independence between different marked patches.

## 2. Geometric consequences

Let \(\vartheta=\arccos(3/4)<\pi/4\). Every oriented square has principal angle below \(\vartheta\), chord below \(1/\sqrt2\), sine below \(\sqrt7/4\). After arbitrary parallel transports to a common point, the bi-invariant triangle inequality gives
\[
    \Re(PQ)>1/8,\quad
    \Re(P_1P_2P_3P_4)>\cos(4\vartheta)=-31/32.
\]
In particular the single adjoint face has symmetric part above \(I/8\). Four squares cannot carry a product equal to the negative central element. This does not exclude a six-face defect by the same angle count. The issue is still to rule out a nonflat stationary field between the small-chord theorem and the new upper bound.

## 3. Replay

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `Quarter.md` run

    python3 -E -B -O -W error seventh.py

Append tail to replay just the table using chord25, star332 and star090 with suffix .xz. The checker reconstructs the systems and charges the signed residual on each variable interval after accumulating all integer Gram squares. The rounded optimization output itself is not used as a lower bound.
