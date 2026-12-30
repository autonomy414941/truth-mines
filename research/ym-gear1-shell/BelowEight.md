# The square-root test LXXXVIII. Every chord is below four fifths

Assume Wilson stationarity on the full \(\mathbb Z^4\), SU(2), half trace. Keep \(s_p=1-\Re P_p,\ D_e=\sum_{p\supset e}s_p,\ C_p=\sum_{e\in\partial p}D_e\). The action bound \(S=\sum s_p\le12\pi^2/11\) implies
\[
       C_p<4.36,\qquad D_e<1.24,\qquad s_p<.32 .
\]
In particular \(\Re P_p>17/25,\ |1-P_p|<4/5,\ |\Im P_p|<4\sqrt{21}/25\). The last implication uses \(s(2-s)\) on \(0\le s<.32\). The remaining interval for a putative nonflat solution, by LXIX, is \(.086<\max|1-P_p|<.8\).

## 1. Checking the second round in order

Use LXXXVII as input. Use its exact three systems with the same depths, paths, mixed moments, masks and symmetry groups, changing the numerical bounds as follows. This time the first two systems must be used in the indicated order.

1. Use the **arbitrary** square system with \(s_p\le.35,\ D_e\le1.34\), four shells. The upper certificate from the negative objective gives
\[
               C_p\le43596327341339003/10^{16}<4.36 .
\]
2. At a maximal link in the range \(1.24\le D_e\le1.34\) use the new bound \(C_p\le4.36\) and \(s_p\le.35\), four shells. The lower certificate gives
\[
                S\ge2163513471804301/(2\cdot10^{14})>10.81756 .
\]
3. At a maximal square in the range \(.32\le s_p\le.35\) use \(C_p\le4.36,\ D_e\le1.24\), six shells. The lift at the central corners includes the products of the stationarity equations with two other imaginary parts by the oriented triple product. As in LXXXI, identities are imposed before the symmetry average. The resulting certificate on the 21007 nonconstant columns gives
\[
                S\ge54497953484544299/(5\cdot10^{15})>10.89959 .
\]

The last two rows contradict \(S<10.76685\). If either large value exists, the maximum exists by summability, so these three comparisons give the claim. All statements are at unit lattice spacing. No absence of saddles in the residual interval is assumed.

## 2. Reproduction

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `BelowEight.md` run

    python3 -E -B -O -W error nextsix.py

Use tail to take LXXXVII as input and check just star436.xz, star124.xz and chord32.xz. The routine reads only integral dual data and recomputes all residual prices.
